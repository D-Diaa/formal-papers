/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleAffineAcyclicity
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
/-! # Tate-Twisted Root-of-Unity Sheaves and Affine Curve `𝔾_m` Acyclicity
On `Scheme.smallEtaleTopology` with `Sheaf.H` (standard Lean axioms): Tate-twisted sheaves
`μ_n^{⊗ i}` with modulus reduction `m ∣ m'`, and `H^{q+1}_ét(Spec k[X][1/f], 𝔾_m) = 0`. -/
public noncomputable section
universe u
open scoped Polynomial TensorProduct
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
private lemma abExt {A B : AddCommGrpCat.{u}} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)

private abbrev specHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)

private lemma specCompRingHom {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (H : specHom g ≫ specHom f = specHom h) :
    g.comp f = h := congrArg CommRingCat.Hom.hom <| Spec.map_injective ((Spec.map_comp _ _).trans H)

private abbrev gIsoHom (R : Type u) [CommRing R] := (Scheme.ΓSpecIso (.of R)).hom.hom

private abbrev gIsoInv (R : Type u) [CommRing R] := (Scheme.ΓSpecIso (.of R)).inv.hom

private abbrev uMap {A B : Type u} [Monoid A] [Monoid B] (f : A →* B) := Units.map f

/-- If `m ∣ m'` and `m'` is a unit in `k`, then `m` is a unit in `k`. -/
lemma isUnit_of_dvd {k : Type u} [CommRing k] {m m' : ℕ} (hdvd : m ∣ m') (hm' : IsUnit (m' : k)) :
    IsUnit (m : k) := let ⟨_, h⟩ := hdvd; isUnit_of_mul_isUnit_left (by simpa [h] using hm')

private abbrev baseRingHom {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (U : X.Etale) : k →+* Γ(U.left, ⊤) := ((U.hom ≫ π).appTop.hom).comp (gIsoInv k)

private lemma baseRingHom_comp {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    {U V : X.Etale} (f : V ⟶ U) (a : k) :
    f.left.appTop.hom (baseRingHom π U a) = baseRingHom π V a := by
  change f.left.appTop ((U.hom ≫ π).appTop _) = (V.hom ≫ π).appTop _
  rw [← MorphismProperty.Over.w f, Category.assoc, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  rfl
/-! ### 1. Tate-Twisted Root-of-Unity Sheaves `μ_n^{⊗ i}` and Modulus Reduction -/
section MuTensorPower
private abbrev UZ (n : ℕ) := ULift.{u} (ZMod n)

private abbrev μA (n : ℕ) (M : Type u) [CommMonoid M] := Additive (rootsOfUnity n M)

/-- Iterated `R`-tensor power `L^{⊗ m}` as a bundled `R`-module. -/
abbrev iterTensorMod (R L : Type u) [CommRing R] [AddCommGroup L] [Module R L] : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | m + 1 => ModuleCat.of R (TensorProduct R L (iterTensorMod R L m))

/-- Dual `μ_n(k)^∨ = Hom_{ℤ/n}(μ_n(k), ℤ/n)` in universe `u`. -/
abbrev muTensorPowerDual (k : Type u) [CommMonoid k] (n : ℕ) : Type u :=
  Module.Dual (ULift.{u} (ZMod n)) (Additive (rootsOfUnity n k))

/-- Nonnegative integer tensor powers `μ_n(k)^{⊗ m}` as bundled `ULift.{u} (ZMod n)`-modules. -/
abbrev muTensorPowerNatMod (k : Type u) [CommMonoid k] (n : ℕ) :
    ℕ → ModuleCat.{u} (ULift.{u} (ZMod n)) := iterTensorMod _ (Additive (rootsOfUnity n k))

/-- Nonnegative tensor powers `(μ_n(k)^∨)^{⊗ m}` of the dual root-of-unity module. -/
abbrev muTensorPowerNegMod (k : Type u) [CommMonoid k] (n : ℕ) :
    ℕ → ModuleCat.{u} (ULift.{u} (ZMod n)) := iterTensorMod _ (muTensorPowerDual k n)

/-- Integer tensor powers `μ_n(k)^{⊗ i}` as bundled `ULift.{u} (ZMod n)`-modules. -/
@[expose] def muTensorPowerMod (k : Type u) [CommMonoid k] (n : ℕ) :
    ℤ → ModuleCat.{u} (ULift.{u} (ZMod n))
  | Int.ofNat m => muTensorPowerNatMod k n m
  | Int.negSucc m => muTensorPowerNegMod k n (m + 1)

/-- Underlying type of the `i`-th tensor power `μ_n(k)^{⊗ i}` in universe `u`. -/
abbrev muTensorPower (k : Type u) [CommMonoid k] (n : ℕ) (i : ℤ) : Type u :=
  (muTensorPowerMod k n i : Type u)

/-- Canonical `ZMod n`-module structure on `muTensorPower k n i`. -/
instance instModuleZModMuTensorPower (k : Type u) [CommMonoid k] (n : ℕ) (i : ℤ) :
    Module (ZMod n) (muTensorPower k n i) :=
  Module.compHom (muTensorPower k n i) (ULift.ringEquiv (R := ZMod n)).symm.toRingHom

/-- Transport of `muTensorPower k n` along an equality `i = j` of integer twists. -/
@[expose] def muTensorPowerCongr (k : Type u) [CommMonoid k] (n : ℕ) {i j : ℤ} (h : i = j) :
    muTensorPower k n i ≃ₗ[ULift.{u} (ZMod n)] muTensorPower k n j := h ▸ .refl _ _

/-- Transport of `muTensorPower` along `rfl` is the identity equivalence. -/
@[simp] lemma muTensorPowerCongr_refl (k : Type u) [CommMonoid k] (n : ℕ) (i : ℤ) :
    muTensorPowerCongr k n (rfl : i = i) = .refl _ _ := rfl

/-- Canonical additive equivalence `muTensorPower k n 0 ≃+ ZMod n`. -/
@[expose] def muTensorPowerZeroEquiv (k : Type u) [CommMonoid k] (n : ℕ) :
    muTensorPower k n 0 ≃+ ZMod n := ULift.ringEquiv.toAddEquiv

/-- Canonical `ULift.{u} (ZMod n)`-linear equivalence `muTensorPower k n 1 ≃ₗ Additive (μ_n(k))`. -/
@[expose] def muTensorPowerOneEquiv (k : Type u) [CommMonoid k] (n : ℕ) :
    muTensorPower k n 1 ≃ₗ[ULift.{u} (ZMod n)] Additive (rootsOfUnity n k) :=
  TensorProduct.rid (ULift.{u} (ZMod n)) (Additive (rootsOfUnity n k))

/-- Canonical `ULift.{u} (ZMod n)`-linear equivalence `muTensorPower k n (-1) ≃ₗ μ_n(k)^∨`. -/
@[expose] def muTensorPowerNegOneEquiv (k : Type u) [CommMonoid k] (n : ℕ) :
    muTensorPower k n (-1) ≃ₗ[ULift.{u} (ZMod n)] muTensorPowerDual k n :=
  TensorProduct.rid (ULift.{u} (ZMod n)) (muTensorPowerDual k n)

/-- Canonical tensor splitting `μ_n^{⊗ (-(r + 2))} ≃ₗ μ_n^{⊗ (-1)} ⊗ μ_n^{⊗ (-(r + 1))}`. -/
@[expose] def muTensorPowerNegSuccEquiv (k : Type u) [CommMonoid k] (n r : ℕ) :
    muTensorPower k n (Int.negSucc (r + 1)) ≃ₗ[ULift.{u} (ZMod n)]
      TensorProduct (ULift.{u} (ZMod n)) (muTensorPower k n (-1))
        (muTensorPower k n (Int.negSucc r)) :=
  TensorProduct.congr (muTensorPowerNegOneEquiv k n).symm (.refl _ _)

/-- Ring homomorphism `ULift.{u} (ZMod m') →+* ULift.{u} (ZMod m)` induced by `m ∣ m'`. -/
@[expose] def zmodULiftCastHom {m m' : ℕ} (hdvd : m ∣ m') :
    ULift.{u} (ZMod m') →+* ULift.{u} (ZMod m) :=
  (ULift.ringEquiv (R := ZMod m)).symm.toRingHom.comp
    ((ZMod.castHom hdvd (ZMod m)).comp (ULift.ringEquiv (R := ZMod m')).toRingHom)

/-- Every additive hom between `ULift (ZMod m')` and `ULift (ZMod m)` modules is semilinear. -/
lemma map_smul_zmodULift {m m' : ℕ} (hdvd : m ∣ m') {M N : Type u} [AddCommGroup M]
    [AddCommGroup N] [Module (ULift.{u} (ZMod m')) M] [Module (ULift.{u} (ZMod m)) N] (f : M →+ N)
    (r : ULift.{u} (ZMod m')) (x : M) : f (r • x) = zmodULiftCastHom.{u} hdvd r • f x :=
  let ⟨a, ha⟩ := ZMod.intCast_surjective r.down; by
    rw [show r = (a : UZ m') from ULift.ext (by simp [ha]), map_intCast, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]

private lemma map_smul_zmodULift_self {m : ℕ} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (UZ m) M] [Module (UZ m) N] (f : M →+ N) (r : UZ m) (x : M) : f (r • x) = r • f x :=
  let ⟨a, ha⟩ := ZMod.intCast_surjective r.down; by
    rw [show r = (a : UZ m) from ULift.ext (by simp [ha]), Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]

/-- Over separably closed `k` with `IsUnit (n : k)`, `Additive (μ_n(k))` is free of rank `1`. -/
theorem exists_linearEquiv_rootsOfUnity (k : Type u) [Field k] (n : ℕ) [NeZero n]
    [IsSepClosed k] (hn : IsUnit (n : k)) :
    Nonempty (ULift.{u} (ZMod n) ≃ₗ[ULift.{u} (ZMod n)] Additive (rootsOfUnity n k)) := by
  have : NeZero (n : k) := ⟨hn.ne_zero⟩; have := IsSepClosed.hasEnoughRootsOfUnity k n
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  let e := ULift.ringEquiv.toAddEquiv.trans (IsPrimitiveRoot.coe_units_iff.mp hζ :
    IsPrimitiveRoot (Units.mk0 ζ (hζ.ne_zero (NeZero.ne n))) n).zmodEquivRootsOfUnity
  exact ⟨{ toAddEquiv := e, map_smul' := map_smul_zmodULift_self e.toAddMonoidHom }⟩

private lemma exists_linearEquiv_iterTensorMod {R L : Type u} [CommRing R] [AddCommGroup L]
    [Module R L] (hL : Nonempty (R ≃ₗ[R] L)) : ∀ m : ℕ, Nonempty (R ≃ₗ[R] iterTensorMod R L m)
  | 0 => ⟨.refl R R⟩
  | m + 1 => let ⟨e₁⟩ := hL; let ⟨e₂⟩ := exists_linearEquiv_iterTensorMod hL m
      ⟨(TensorProduct.lid R R).symm.trans (TensorProduct.congr e₁ e₂)⟩

/-- Every integer tensor power `muTensorPower k n i` is free of rank `1` over `ULift (ZMod n)`. -/
theorem exists_linearEquiv_muTensorPower (k : Type u) [Field k] (n : ℕ) [NeZero n]
    [IsSepClosed k] (hn : IsUnit (n : k)) :
    ∀ i : ℤ, Nonempty (ULift.{u} (ZMod n) ≃ₗ[ULift.{u} (ZMod n)] muTensorPower k n i)
  | Int.ofNat m => exists_linearEquiv_iterTensorMod (exists_linearEquiv_rootsOfUnity k n hn) m
  | Int.negSucc m => let ⟨e₁⟩ := exists_linearEquiv_rootsOfUnity k n hn
      exists_linearEquiv_iterTensorMod
        ⟨(LinearMap.ringLmapEquivSelf _ _ _).symm.trans (LinearEquiv.dualMap e₁.symm)⟩ (m + 1)

/-- Identification `muTensorPowerNegMod k n m ≃ₗ muTensorPower k n (-m : ℤ)`. -/
@[expose] def muTensorPowerNegToInt (k : Type u) [CommMonoid k] (n : ℕ) :
    ∀ m : ℕ, muTensorPowerNegMod k n m ≃ₗ[ULift.{u} (ZMod n)] muTensorPower k n (-m : ℤ)
  | 0 => .refl _ _
  | m + 1 => muTensorPowerCongr k n (i := Int.negSucc m) (j := -((m + 1 : ℕ) : ℤ))
      (by rw [Int.negSucc_eq]; omega)

/-- Choice-free shift contraction `μ_n(k)^{⊗ i} ⊗ μ_n(k) →ₗ μ_n(k)^{⊗ (i + 1)}`. -/
@[expose] def muTensorPowerShiftSuccHom (k : Type u) [CommMonoid k] (n : ℕ) :
    ∀ i : ℤ, TensorProduct (ULift.{u} (ZMod n)) (muTensorPower k n i) (Additive (rootsOfUnity n k))
      →ₗ[ULift.{u} (ZMod n)] muTensorPower k n (i + 1)
  | Int.ofNat m =>
    (muTensorPowerCongr k n (i := Int.ofNat (m + 1)) (j := Int.ofNat m + 1) rfl).toLinearMap ∘ₗ
      (TensorProduct.comm (ULift.{u} (ZMod n)) _ _).toLinearMap
  | Int.negSucc m => (muTensorPowerCongr k n (i := -(m : ℤ)) (j := Int.negSucc m + 1)
      (by rw [Int.negSucc_eq]; omega)).toLinearMap ∘ₗ (muTensorPowerNegToInt k n m).toLinearMap ∘ₗ
      (TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ (ULift.{u} (ZMod n))
        (fun (φ : muTensorPowerDual k n) y ↦
          { toFun := fun ζ ↦ φ ζ • y
            map_add' := fun _ _ ↦ by rw [map_add, add_smul]
            map_smul' := fun _ _ ↦ by rw [map_smul, smul_assoc]; rfl })
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_add _ _ _)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_comm _ _ _))

/-- Choice-free basis element `x₀ : μ_n^{⊗ i}` whose contraction `ζ ↦ x₀ ⊗ ζ` is bijective. -/
theorem exists_bijective_muTensorPowerShiftSuccHom_tmul (k : Type u) [Field k] (n : ℕ) [NeZero n]
    [IsSepClosed k] (hn : IsUnit (n : k)) (i : ℤ) :
    ∃ x₀ : muTensorPower k n i, (∀ y : muTensorPower k n i, ∃! r : ZMod n, r • x₀ = y) ∧
      Function.Bijective (fun ζ : Additive (rootsOfUnity n k) ↦
        muTensorPowerShiftSuccHom k n i (x₀ ⊗ₜ[ULift.{u} (ZMod n)] ζ)) := by
  let R := UZ n; have hgen {M : Type u} [AddCommGroup M] [Module R M] (e : R ≃ₗ[R] M) (y : M) :
      ∃! r : ZMod n, (ULift.up r) • e 1 = y :=
    ⟨(e.symm y).down, by dsimp only; rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply],
      fun r h ↦ congrArg ULift.down <| e.injective <| by
        dsimp only at h; rw [← map_smul, smul_eq_mul, mul_one] at h; rw [h, e.apply_symm_apply]⟩
  rcases i with m | m
  · obtain ⟨e⟩ := exists_linearEquiv_iterTensorMod (exists_linearEquiv_rootsOfUnity k n hn) m
    refine ⟨e 1, hgen e, ?_⟩
    rw [show (fun ζ : μA n k ↦ muTensorPowerShiftSuccHom k n (Int.ofNat m) (e 1 ⊗ₜ[R] ζ)) =
        (((TensorProduct.rid R _).symm.trans (TensorProduct.congr (.refl R _) e)).trans
          (muTensorPowerCongr k n (i := Int.ofNat (m + 1)) (j := Int.ofNat m + 1) rfl)) from
      funext fun ζ ↦ by
        change TensorProduct.comm R _ _ (e 1 ⊗ₜ[R] ζ) =
          TensorProduct.congr (.refl R _) e ((TensorProduct.rid R _).symm ζ)
        rw [TensorProduct.comm_tmul, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply]]
    exact LinearEquiv.bijective _
  · obtain ⟨e₁⟩ := exists_linearEquiv_rootsOfUnity k n hn
    let eD := (LinearMap.ringLmapEquivSelf R R R).symm.trans (LinearEquiv.dualMap e₁.symm)
    obtain ⟨e₂⟩ := exists_linearEquiv_iterTensorMod ⟨eD⟩ m
    let eM : R ≃ₗ[R] muTensorPower k n (Int.negSucc m) :=
      (TensorProduct.lid R R).symm.trans (TensorProduct.congr eD e₂)
    let eC := (muTensorPowerNegToInt k n m).trans (muTensorPowerCongr k n
      (i := -(m : ℤ)) (j := Int.negSucc m + 1) (by rw [Int.negSucc_eq]; omega))
    refine ⟨eM 1, hgen eM, ?_⟩
    have heM : eM 1 = eD 1 ⊗ₜ[R] e₂ 1 :=
      (congrArg (TensorProduct.congr eD e₂) (TensorProduct.lid_symm_apply (R := R) (1 : R))).trans
        (TensorProduct.congr_tmul eD e₂ 1 1)
    rw [show (fun ζ ↦ muTensorPowerShiftSuccHom k n (Int.negSucc m) (eM 1 ⊗ₜ[R] ζ)) =
        eC ∘ e₂ ∘ e₁.symm from funext fun ζ ↦ by
      rw [heM]; have heD : eD 1 ζ = e₁.symm ζ := by simp [eD]
      change eC (eD 1 ζ • e₂ 1) = eC (e₂ (e₁.symm ζ)); rw [heD, ← map_smul, smul_eq_mul, mul_one]]
    exact (eC.bijective.comp e₂.bijective).comp e₁.symm.bijective

/-- Canonical `m ∣ m'` reduction homomorphism `μ_{m'}(M) →+ μ_m(M)` sending `ζ ↦ ζ ^ (m' / m)`. -/
@[expose] def rootsOfUnityReduceHom (M : Type u) [CommMonoid M] {m m' : ℕ} (hdvd : m ∣ m') :
    Additive (rootsOfUnity m' M) →+ Additive (rootsOfUnity m M) where
  toFun ζ := Additive.ofMul ⟨(ζ.toMul : Mˣ) ^ (m' / m), by
    rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hdvd]
    exact (mem_rootsOfUnity m' _).mp ζ.toMul.2⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (by simp))
  map_add' _ _ := Additive.toMul.injective (Subtype.ext (by simp [mul_pow]))

/-- Self-reduction `m ∣ m` on `rootsOfUnity m M` is the identity for `NeZero m`. -/
@[simp] lemma rootsOfUnityReduceHom_self (M : Type u) [CommMonoid M] (m : ℕ) [NeZero m]
    (ζ : Additive (rootsOfUnity m M)) : rootsOfUnityReduceHom M dvd_rfl ζ = ζ :=
  Additive.toMul.injective <| Subtype.ext <| by
    simp [rootsOfUnityReduceHom, Nat.div_self (NeZero.pos m)]

/-- Canonical inclusion `μ_m(M) →+ μ_{m'}(M)` for `m ∣ m'`. -/
@[expose] def rootsOfUnityIncl (M : Type u) [CommMonoid M] {m m' : ℕ} (hdvd : m ∣ m') :
    Additive (rootsOfUnity m M) →+ Additive (rootsOfUnity m' M) where
  toFun y := Additive.ofMul ⟨y.toMul.1, by
    rw [mem_rootsOfUnity, ← Nat.mul_div_cancel' hdvd, pow_mul, (mem_rootsOfUnity m _).mp y.toMul.2,
      one_pow]⟩
  map_zero' := Additive.toMul.injective (Subtype.ext rfl)
  map_add' _ _ := Additive.toMul.injective (Subtype.ext rfl)

private lemma dvd_dual_incl_val {k : Type u} [CommMonoid k] {m m' : ℕ} [NeZero m] [NeZero m']
    (hdvd : m ∣ m') (φ : muTensorPowerDual k m') (y : μA m k) :
    m' / m ∣ (φ (rootsOfUnityIncl k hdvd y)).down.val := by
  have hmy : (m : UZ m') • rootsOfUnityIncl k hdvd y = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Additive.toMul.injective (Subtype.ext ((mem_rootsOfUnity m _).mp y.toMul.2))
  exact (Nat.mul_dvd_mul_iff_left (NeZero.pos m)).mp <| by
    rw [Nat.mul_div_cancel' hdvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    simpa using congrArg ULift.down (show (m : UZ m') • φ _ = 0 by rw [← map_smul, hmy, map_zero])

private lemma zmod_div_add {m m' : ℕ} [NeZero m] [NeZero m'] (hdvd : m ∣ m') (x y : ZMod m')
    (hx : m' / m ∣ x.val) (hy : m' / m ∣ y.val) : (((x + y).val / (m' / m) : ℕ) : ZMod m) =
      ((x.val / (m' / m) : ℕ) : ZMod m) + ((y.val / (m' / m) : ℕ) : ZMod m) := by
  let q := m' / m; have hq := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m') hdvd) (NeZero.pos m)
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; have hmod : q * (a + b) % m' = q * ((a + b) % m) :=
    (congrArg (q * (a + b) % ·) (Nat.div_mul_cancel hdvd).symm).trans (Nat.mul_mod_mul_left q _ m)
  rw [ZMod.val_add, ha, hb, ← mul_add, hmod, Nat.mul_div_right _ hq, Nat.mul_div_right _ hq,
    Nat.mul_div_right _ hq, ZMod.natCast_mod, Nat.cast_add]

private def rootsOfUnityDualReduce (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m] [NeZero m']
    (hdvd : m ∣ m') : muTensorPowerDual k m' →ₛₗ[zmodULiftCastHom.{u} hdvd] muTensorPowerDual k m :=
  let f : muTensorPowerDual k m' →+ muTensorPowerDual k m := AddMonoidHom.mk' (fun φ ↦
    let g : μA m k →+ UZ m := AddMonoidHom.mk'
      (fun y ↦ ULift.up (((φ (rootsOfUnityIncl k hdvd y)).down.val / (m' / m) : ℕ) : ZMod m))
      fun y₁ y₂ ↦ ULift.ext (by
        rw [map_add, map_add]
        exact zmod_div_add hdvd _ _ (dvd_dual_incl_val hdvd φ y₁) (dvd_dual_incl_val hdvd φ y₂))
    { toAddHom := g.toAddHom, map_smul' := map_smul_zmodULift_self g })
    fun φ₁ φ₂ ↦ LinearMap.ext fun y ↦ ULift.ext
      (zmod_div_add hdvd _ _ (dvd_dual_incl_val hdvd φ₁ y) (dvd_dual_incl_val hdvd φ₂ y))
  { toAddHom := f.toAddHom, map_smul' := map_smul_zmodULift hdvd f }

private lemma rootsOfUnityDualReduce_apply (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (φ : muTensorPowerDual k m') (ζ : μA m' k) :
    rootsOfUnityDualReduce k hdvd φ (rootsOfUnityReduceHom k hdvd ζ) =
      zmodULiftCastHom.{u} hdvd (φ ζ) := by
  let q := m' / m; have hq := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m') hdvd) (NeZero.pos m)
  have hι : rootsOfUnityIncl k hdvd (rootsOfUnityReduceHom k hdvd ζ) = (q : UZ m') • ζ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Additive.toMul.injective (Subtype.ext (by
      simp [rootsOfUnityIncl, rootsOfUnityReduceHom]; rfl))
  refine ULift.ext ?_; change (((φ _).down.val / q : ℕ) : ZMod m) = ZMod.castHom hdvd (ZMod m) _
  have hmod : q * (φ ζ).down.val % m' = q * ((φ ζ).down.val % m) :=
    (congrArg (q * (φ ζ).down.val % ·) (Nat.div_mul_cancel hdvd).symm).trans
      (Nat.mul_mod_mul_left q _ m)
  rw [hι, map_smul, show ((q : UZ m') • φ ζ).down = (q : ZMod m') * (φ ζ).down from rfl,
    ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, hmod, Nat.mul_div_right _ hq,
    ZMod.natCast_mod]
  exact (map_natCast (ZMod.castHom hdvd (ZMod m)) (φ ζ).down.val).symm.trans
    (congrArg (ZMod.castHom hdvd (ZMod m)) (ZMod.natCast_zmod_val (φ ζ).down))

private def iterTensorModMap {R₁ R₂ L₁ L₂ : Type u} [CommRing R₁] [CommRing R₂] [AddCommGroup L₁]
    [AddCommGroup L₂] [Module R₁ L₁] [Module R₂ L₂] {σ : R₁ →+* R₂} (f : L₁ →ₛₗ[σ] L₂) :
    ∀ r : ℕ, iterTensorMod R₁ L₁ r →ₛₗ[σ] iterTensorMod R₂ L₂ r
  | 0 => { toFun := σ, map_add' := map_add _, map_smul' := map_mul _ }
  | r + 1 => TensorProduct.map f (iterTensorModMap f r)

/-- Canonical semilinear modulus-reduction map `muTensorPower k m' i → muTensorPower k m i`. -/
def muTensorPowerReduce (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m] [NeZero m']
    (hdvd : m ∣ m') :
    ∀ i : ℤ, muTensorPower k m' i →ₛₗ[zmodULiftCastHom.{u} hdvd] muTensorPower k m i
  | Int.ofNat r => iterTensorModMap
      { toAddHom := (rootsOfUnityReduceHom k hdvd).toAddHom
        map_smul' := map_smul_zmodULift hdvd (rootsOfUnityReduceHom k hdvd) } r
  | Int.negSucc r => iterTensorModMap (rootsOfUnityDualReduce k hdvd) (r + 1)

/-- At twist `0`, `muTensorPowerReduce` is `zmodULiftCastHom`. -/
@[simp] lemma muTensorPowerReduce_zero (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (x : muTensorPower k m' 0) :
    muTensorPowerReduce k hdvd 0 x = zmodULiftCastHom.{u} hdvd x := by rfl

/-- At twist `1`, `muTensorPowerReduce` agrees with `rootsOfUnityReduceHom`. -/
@[simp] lemma muTensorPowerReduce_one (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (x : muTensorPower k m' 1) :
    muTensorPowerOneEquiv k m (muTensorPowerReduce k hdvd 1 x) =
      rootsOfUnityReduceHom k hdvd (muTensorPowerOneEquiv k m' x) := by
  let e : TensorProduct (UZ m') (μA m' k) (UZ m') ≃+ muTensorPower k m' 1 :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have h (y : TensorProduct (UZ m') (μA m' k) (UZ m')) :
      muTensorPowerOneEquiv k m (muTensorPowerReduce k hdvd 1 (e y)) =
        rootsOfUnityReduceHom k hdvd (muTensorPowerOneEquiv k m' (e y)) := by
    induction y using TensorProduct.inductionOn with
    | tmul ζ r =>
      change TensorProduct.rid (UZ m) (μA m k)
        (rootsOfUnityReduceHom k hdvd ζ ⊗ₜ[UZ m] zmodULiftCastHom.{u} hdvd r) =
        rootsOfUnityReduceHom k hdvd (TensorProduct.rid (UZ m') (μA m' k) (ζ ⊗ₜ[UZ m'] r))
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul_zmodULift hdvd]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact h (e.symm x)

private lemma muTensorPowerReduce_neg_one (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (x : muTensorPower k m' (-1)) :
    muTensorPowerNegOneEquiv k m (muTensorPowerReduce k hdvd (-1) x) =
      rootsOfUnityDualReduce k hdvd (muTensorPowerNegOneEquiv k m' x) := by
  let e : TensorProduct (UZ m') (muTensorPowerDual k m') (UZ m') ≃+ muTensorPower k m' (-1) :=
    ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h (y : TensorProduct (UZ m') (muTensorPowerDual k m') (UZ m')) :
      muTensorPowerNegOneEquiv k m (muTensorPowerReduce k hdvd (-1) (e y)) =
        rootsOfUnityDualReduce k hdvd (muTensorPowerNegOneEquiv k m' (e y)) := by
    induction y using TensorProduct.inductionOn with
    | tmul φ r =>
      change TensorProduct.rid (UZ m) _ (rootsOfUnityDualReduce k hdvd φ ⊗ₜ[UZ m]
        zmodULiftCastHom.{u} hdvd r) = rootsOfUnityDualReduce k hdvd (TensorProduct.rid (UZ m') _
          (φ ⊗ₜ[UZ m'] r))
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smulₛₗ]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact h (e.symm x)

/-- At twist `-1`, `muTensorPowerReduce` acts on `muTensorPowerDual` by exact quotient division
of `ZMod.val` by `m' / m` along `rootsOfUnityIncl`. -/
lemma muTensorPowerReduce_neg_one_eval (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (x : muTensorPower k m' (-1)) (y : Additive (rootsOfUnity m k)) :
    (muTensorPowerNegOneEquiv k m (muTensorPowerReduce k hdvd (-1) x) y).down =
      (((muTensorPowerNegOneEquiv k m' x (rootsOfUnityIncl k hdvd y)).down.val /
        (m' / m) : ℕ) : ZMod m) := by rw [muTensorPowerReduce_neg_one]; rfl

/-- Recursion of `muTensorPowerReduce` across all negative twists `Int.negSucc (r + 1)`. -/
lemma muTensorPowerReduce_negSucc_succ (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (r : ℕ) (a : muTensorPower k m' (-1))
    (b : muTensorPower k m' (Int.negSucc r)) :
    muTensorPowerNegSuccEquiv k m r (muTensorPowerReduce k hdvd (Int.negSucc (r + 1))
        ((muTensorPowerNegSuccEquiv k m' r).symm (a ⊗ₜ[ULift.{u} (ZMod m')] b))) =
      muTensorPowerReduce k hdvd (-1) a ⊗ₜ[ULift.{u} (ZMod m)]
        muTensorPowerReduce k hdvd (Int.negSucc r) b := by
  let a' : muTensorPowerDual k m' := muTensorPowerNegOneEquiv k m' a
  let b' : muTensorPowerNegMod k m' (r + 1) := b
  refine (congrArg (fun z ↦ muTensorPowerNegSuccEquiv k m r
      (muTensorPowerReduce k hdvd (Int.negSucc (r + 1)) z))
    (TensorProduct.congr_tmul (muTensorPowerNegOneEquiv k m') (.refl _ _) a b :
      (muTensorPowerNegSuccEquiv k m' r).symm (a ⊗ₜ[UZ m'] b) =
        (a' ⊗ₜ[UZ m'] b' : TensorProduct (UZ m') _ _))).trans ?_
  change TensorProduct.congr (muTensorPowerNegOneEquiv k m).symm (.refl _ _)
      (TensorProduct.map (rootsOfUnityDualReduce k hdvd)
        (iterTensorModMap (rootsOfUnityDualReduce k hdvd) (r + 1)) (a' ⊗ₜ[UZ m'] b')) = _
  rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  exact congrArg (· ⊗ₜ[UZ m] _) <| (muTensorPowerNegOneEquiv k m).injective <| by
    rw [LinearEquiv.apply_symm_apply, muTensorPowerReduce_neg_one]

private lemma rootsOfUnityDualReduce_self (k : Type u) [CommMonoid k] (m : ℕ) [NeZero m]
    (φ : muTensorPowerDual k m) : rootsOfUnityDualReduce k dvd_rfl φ = φ :=
  LinearMap.ext fun y ↦ ULift.ext <| by
    change (((φ y).down.val / (m / m) : ℕ) : ZMod m) = (φ y).down
    rw [Nat.div_self (NeZero.pos m), Nat.div_one, ZMod.natCast_zmod_val]

private lemma iterTensorModMap_id {R L : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    {σ : R →+* R} (hσ : ∀ a, σ a = a) {f : L →ₛₗ[σ] L} (hf : ∀ x, f x = x) :
    ∀ (r : ℕ) (x : iterTensorMod R L r), iterTensorModMap f r x = x
  | 0, x => hσ x
  | r + 1, x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change f a ⊗ₜ[R] iterTensorModMap f r b = a ⊗ₜ[R] b
      rw [hf a, iterTensorModMap_id hσ hf r b]
    | add _ _ hx hy => rw [map_add, hx, hy]

/-- Self-reduction `m ∣ m` on `muTensorPower k m i` is the identity. -/
@[simp] lemma muTensorPowerReduce_self (k : Type u) [CommMonoid k] {m : ℕ} [NeZero m]
    (i : ℤ) (x : muTensorPower k m i) : muTensorPowerReduce k dvd_rfl i x = x :=
  have hσ (a : UZ m) : zmodULiftCastHom.{u} (dvd_refl m) a = a :=
    ULift.ext (by simp [zmodULiftCastHom, ZMod.castHom_self])
  match i with
  | Int.ofNat r => iterTensorModMap_id hσ (rootsOfUnityReduceHom_self k m) r x
  | Int.negSucc r => iterTensorModMap_id hσ (rootsOfUnityDualReduce_self k m) (r + 1) x

private lemma nat_div_mul_div {m₁ m₂ m₃ : ℕ} [NeZero m₁]
    (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ m₃) : (m₃ / m₂) * (m₂ / m₁) = m₃ / m₁ :=
  Nat.eq_of_mul_eq_mul_right (NeZero.pos m₁) <| by
    rw [mul_assoc, Nat.div_mul_cancel h₁, Nat.div_mul_cancel h₂,
      Nat.div_mul_cancel (dvd_trans h₁ h₂)]

private lemma rootsOfUnityReduceHom_comp (k : Type u) [CommMonoid k] {m₁ m₂ m₃ : ℕ} [NeZero m₁]
    (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ m₃) (ζ : μA m₃ k) :
    rootsOfUnityReduceHom k h₁ (rootsOfUnityReduceHom k h₂ ζ) =
      rootsOfUnityReduceHom k (dvd_trans h₁ h₂) ζ :=
  Additive.toMul.injective <| Subtype.ext <| by
    change ((ζ.toMul : kˣ) ^ (m₃ / m₂)) ^ (m₂ / m₁) = (ζ.toMul : kˣ) ^ (m₃ / m₁)
    rw [← pow_mul, nat_div_mul_div h₁ h₂]

private lemma rootsOfUnityDualReduce_comp (k : Type u) [CommMonoid k] {m₁ m₂ m₃ : ℕ} [NeZero m₁]
    [NeZero m₂] [NeZero m₃] (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ m₃) (φ : muTensorPowerDual k m₃) :
    rootsOfUnityDualReduce k h₁ (rootsOfUnityDualReduce k h₂ φ) =
      rootsOfUnityDualReduce k (dvd_trans h₁ h₂) φ :=
  LinearMap.ext fun y ↦ ULift.ext <| by
    let v := (φ (rootsOfUnityIncl k (dvd_trans h₁ h₂) y)).down.val
    have hvlt : v / (m₃ / m₂) < m₂ := by
      have hq : 0 < m₃ / m₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m₃) h₂) (NeZero.pos m₂)
      exact (Nat.div_lt_iff_lt_mul hq).mpr <| by
        rw [mul_comm, Nat.div_mul_cancel h₂]; exact ZMod.val_lt _
    change (((((v / (m₃ / m₂) : ℕ) : ZMod m₂).val / (m₂ / m₁) : ℕ) : ZMod m₁)) =
      ((v / (m₃ / m₁) : ℕ) : ZMod m₁)
    rw [ZMod.val_natCast_of_lt hvlt, Nat.div_div_eq_div_mul, nat_div_mul_div h₁ h₂]

private lemma iterTensorModMap_comp {R₁ R₂ R₃ L₁ L₂ L₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃] [Module R₁ L₁]
    [Module R₂ L₂] [Module R₃ L₃] {σ₁ : R₂ →+* R₃} {σ₂ : R₁ →+* R₂} {σ₃ : R₁ →+* R₃}
    (hσ : ∀ a, σ₁ (σ₂ a) = σ₃ a) {f₁ : L₂ →ₛₗ[σ₁] L₃} {f₂ : L₁ →ₛₗ[σ₂] L₂} {f₃ : L₁ →ₛₗ[σ₃] L₃}
    (hf : ∀ x, f₁ (f₂ x) = f₃ x) :
    ∀ (r : ℕ) (x : iterTensorMod R₁ L₁ r),
      iterTensorModMap f₁ r (iterTensorModMap f₂ r x) = iterTensorModMap f₃ r x
  | 0, x => hσ x
  | r + 1, x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change f₁ (f₂ a) ⊗ₜ[R₃] iterTensorModMap f₁ r (iterTensorModMap f₂ r b) =
        f₃ a ⊗ₜ[R₃] iterTensorModMap f₃ r b
      rw [hf a, iterTensorModMap_comp hσ hf r b]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Functoriality of `muTensorPowerReduce` under divisibility `m₁ ∣ m₂ ∣ m₃`. -/
@[simp] lemma muTensorPowerReduce_comp (k : Type u) [CommMonoid k] {m₁ m₂ m₃ : ℕ} [NeZero m₁]
    [NeZero m₂] [NeZero m₃] (h₁ : m₁ ∣ m₂) (h₂ : m₂ ∣ m₃) (i : ℤ) (x : muTensorPower k m₃ i) :
    muTensorPowerReduce k h₁ i (muTensorPowerReduce k h₂ i x) =
      muTensorPowerReduce k (dvd_trans h₁ h₂) i x :=
  have hσ (a : UZ m₃) : zmodULiftCastHom.{u} h₁ (zmodULiftCastHom.{u} h₂ a) =
      zmodULiftCastHom.{u} (dvd_trans h₁ h₂) a :=
    ULift.ext (RingHom.congr_fun (ZMod.castHom_comp h₁ h₂) a.down)
  match i with
  | Int.ofNat r => iterTensorModMap_comp hσ (rootsOfUnityReduceHom_comp k h₁ h₂) r x
  | Int.negSucc r => iterTensorModMap_comp hσ (rootsOfUnityDualReduce_comp k h₁ h₂) (r + 1) x

/-- The shift homomorphism `muTensorPowerShiftSuccHom` commutes with modulus reduction. -/
theorem muTensorPowerReduce_shiftSuccHom (k : Type u) [CommMonoid k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (i : ℤ) (x : muTensorPower k m' i)
    (ζ : Additive (rootsOfUnity m' k)) :
    muTensorPowerReduce k hdvd (i + 1) (muTensorPowerShiftSuccHom k m' i (x ⊗ₜ ζ)) =
      muTensorPowerShiftSuccHom k m i
        (muTensorPowerReduce k hdvd i x ⊗ₜ rootsOfUnityReduceHom k hdvd ζ) := by
  have hcongr {a b : ℤ} (h : a = b) (y : muTensorPower k m' a) :
      muTensorPowerReduce k hdvd b (muTensorPowerCongr k m' h y) =
        muTensorPowerCongr k m h (muTensorPowerReduce k hdvd a y) := by subst h; rfl
  have hneg (r : ℕ) (y : muTensorPowerNegMod k m' r) :
      muTensorPowerReduce k hdvd (-r : ℤ) (muTensorPowerNegToInt k m' r y) =
        muTensorPowerNegToInt k m r (iterTensorModMap (rootsOfUnityDualReduce k hdvd) r y) := by
    cases r with | zero => rfl | succ r =>
      exact hcongr (a := Int.negSucc r) (b := -((r + 1 : ℕ) : ℤ)) (by rw [Int.negSucc_eq]; omega) y
  rcases i with r | r
  · let x' : iterTensorMod (UZ m') (μA m' k) r := x
    exact (hcongr (a := Int.ofNat (r + 1)) (b := Int.ofNat r + 1) rfl _).trans (by
      change TensorProduct.map _ (iterTensorModMap _ r) (ζ ⊗ₜ[UZ m'] x') = _
      rw [TensorProduct.map_tmul]; rfl)
  · let e : TensorProduct (UZ m') (muTensorPowerDual k m') (muTensorPowerNegMod k m' r) ≃+
        muTensorPower k m' (Int.negSucc r) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have h (y : TensorProduct (UZ m') (muTensorPowerDual k m') (muTensorPowerNegMod k m' r)) :
        muTensorPowerReduce k hdvd (Int.negSucc r + 1)
          (muTensorPowerShiftSuccHom k m' (Int.negSucc r) (e y ⊗ₜ ζ)) =
        muTensorPowerShiftSuccHom k m (Int.negSucc r)
          (muTensorPowerReduce k hdvd (Int.negSucc r) (e y) ⊗ₜ rootsOfUnityReduceHom k hdvd ζ) := by
      induction y using TensorProduct.inductionOn with
      | tmul φ z =>
        refine (hcongr (a := -(r : ℤ)) (b := Int.negSucc r + 1)
          (by rw [Int.negSucc_eq]; omega) _).trans
            (congrArg (muTensorPowerCongr k m _) ((hneg r _).trans
              (congrArg (muTensorPowerNegToInt k m r) ?_)))
        change iterTensorModMap (rootsOfUnityDualReduce k hdvd) r (φ ζ • z) =
          rootsOfUnityDualReduce k hdvd φ (rootsOfUnityReduceHom k hdvd ζ) • _
        rw [map_smulₛₗ, rootsOfUnityDualReduce_apply]
      | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    exact h (e.symm x)
end MuTensorPower
section SmallEtaleMuTwist
/-- The locally constant small-étale sheaf `underline(μ_n(k)^{⊗ i})_X` associated to
`muTensorPower k n i` on `X.smallEtaleTopology`. When `k` is separably closed and `IsUnit (n : k)`,
this agrees canonically with the étale Tate-twist sheaf `μ_{n,X}^{⊗ i}`; over non-separably-closed
fields `k` it is strictly the locally constant sheaf of `k`-rational twists. -/
@[expose] def smallEtaleMuTwist (k : Type u) [CommMonoid k] (X : Scheme.{u}) (n : ℕ) (i : ℤ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  X.smallEtaleLocallyConstantAb (muTensorPower k n i)

/-- Sectionwise modulus-reduction morphism `X.smallEtaleMu m' ⟶ X.smallEtaleMu m` for `m ∣ m'`. -/
@[expose] def smallEtaleMuReduce (X : Scheme.{u}) {m m' : ℕ} (hdvd : m ∣ m') :
    X.smallEtaleMu m' ⟶ X.smallEtaleMu m :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (rootsOfUnityReduceHom Γ(U.unop.left, ⊤) hdvd)
     naturality := fun {U _} f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
         (x : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤))) ↦ Additive.toMul.injective
           (Subtype.ext (map_pow (Units.map f.unop.left.appTop.hom.toMonoidHom)
             (x.toMul : Γ(U.unop.left, ⊤)ˣ) (m' / m)).symm) }⟩

private def glueRootOfUnity {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (U : X.Etale) (c : LocallyConstant U.left (μA n k)) :
    { z : μA n Γ(U.left, ⊤) // ∀ (y : U.left) (hy : y ∈ (⊤ : U.left.Opens)),
        U.left.presheaf.germ ⊤ y hy ((z.toMul : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤)) =
          U.left.presheaf.germ ⊤ y hy (baseRingHom π U ((c y).toMul : kˣ)) } := by
  classical
  let P := U.left.presheaf; have hg := U.left.sheaf.existsUnique_gluing' (⊤ : U.left.Opens)
    (U := fun w ↦ ⟨{y | c y = w}, c.isLocallyConstant.isOpen_fiber w⟩) (fun _ ↦ homOfLE le_top)
    (fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨c y, rfl⟩)
    (fun w ↦ U.left.presheaf.map (homOfLE le_top).op (baseRingHom π U ((w.toMul : kˣ) : k)))
    (fun w₁ w₂ ↦ if he : w₁ = w₂ then by subst he; rfl else TopCat.Presheaf.section_ext
      U.left.sheaf _ _ _ fun _ hy ↦ False.elim (he (hy.1.symm.trans hy.2)))
  let s := hg.choose; have hsg (y : U.left) (hy : y ∈ (⊤ : U.left.Opens)) :
      P.germ ⊤ y hy s = P.germ ⊤ y hy (baseRingHom π U ((c y).toMul : kˣ)) :=
    (TopCat.Presheaf.germ_res_apply P (homOfLE le_top) y rfl _).symm.trans <|
      (congrArg (P.germ _ y rfl) (hg.choose_spec.1 (c y))).trans
        (TopCat.Presheaf.germ_res_apply P (homOfLE le_top) y rfl _)
  have hspow : s ^ n = 1 := TopCat.Presheaf.section_ext U.left.sheaf ⊤ _ 1 fun y hy ↦ by
    have h1 : (((c y).toMul : kˣ) : k) ^ n = 1 :=
      (Units.val_pow_eq_pow_val (c y).toMul.1 n).symm.trans <|
        congrArg Units.val ((mem_rootsOfUnity n _).mp (c y).toMul.2)
    change P.germ ⊤ y hy (s ^ n) = P.germ ⊤ y hy 1
    rw [map_pow, hsg y hy, ← map_pow, ← map_pow, h1, map_one, map_one]
  have h1 : s * s ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, hspow]
  exact ⟨Additive.ofMul ⟨⟨s, s ^ (n - 1), h1, (mul_comm _ _).trans h1⟩,
    by rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val]; exact hspow⟩, hsg⟩

private def smallEtaleLocallyConstantToMu {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (n : ℕ) [NeZero n] :
    X.smallEtaleLocallyConstantAb (μA n k) ⟶ X.smallEtaleMu n :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun c ↦ (glueRootOfUnity π n U.unop c).1)
       fun c₁ c₂ ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
         TopCat.Presheaf.section_ext U.unop.left.sheaf ⊤ _ _ fun y hy ↦
           let g := (U.unop.left.presheaf.germ ⊤ y hy).hom
           ((glueRootOfUnity π n U.unop (c₁ + c₂)).2 y hy).trans <|
             (congrArg g (map_mul (baseRingHom π U.unop) _ _)).trans <| (map_mul g _ _).trans <|
             (congrArg₂ (· * ·) ((glueRootOfUnity π n U.unop c₁).2 y hy).symm
               ((glueRootOfUnity π n U.unop c₂).2 y hy).symm).trans (map_mul g _ _).symm)
     naturality := fun {U V} f ↦ abExt fun c ↦ Additive.toMul.injective <| Subtype.ext <|
       Units.ext <| TopCat.Presheaf.section_ext V.unop.left.sheaf ⊤ _ _ fun y hy ↦
         ((glueRootOfUnity π n V.unop _).2 y hy).trans <|
           (congrArg (V.unop.left.presheaf.germ ⊤ y hy) (baseRingHom_comp π f.unop _).symm).trans <|
           (Scheme.Hom.germ_stalkMap_apply f.unop.left ⊤ y hy _).symm.trans <|
           (congrArg (f.unop.left.stalkMap y)
             ((glueRootOfUnity π n U.unop c).2 _ trivial).symm).trans
             (Scheme.Hom.germ_stalkMap_apply f.unop.left ⊤ y hy _) }⟩

/-- Canonical isomorphism `X.smallEtaleMu n ≅ X.smallEtaleLocallyConstantAb (Additive (μ_n(k)))`. -/
def smallEtaleMuIsoLocallyConstant {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) :
    X.smallEtaleMu n ≅ X.smallEtaleLocallyConstantAb (Additive (rootsOfUnity n k)) := by
  let α := smallEtaleLocallyConstantToMu π n
  have : Mono α := ⟨fun {Z} m₁ m₂ h ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun z ↦
    LocallyConstant.ext fun (y : U.unop.left) ↦ Additive.toMul.injective <| Subtype.ext <|
      Units.ext <| Function.Injective.of_comp (f := IsLocalRing.residue (U.unop.left.presheaf.stalk
        y)) ((IsLocalRing.residue _).comp ((U.unop.left.presheaf.germ ⊤ y trivial).hom.comp
          (baseRingHom π U.unop))).injective <|
        ((glueRootOfUnity π n U.unop (m₁.hom.app U z)).2 y trivial).symm.trans <|
          (congrArg (fun (w : μA n Γ(U.unop.left, ⊤)) ↦ U.unop.left.presheaf.germ ⊤ y trivial
            (w.toMul : Γ(U.unop.left, ⊤)ˣ)) (ConcreteCategory.congr_hom
              (congrArg (fun m : Z ⟶ _ ↦ m.hom.app U) h) z)).trans
            ((glueRootOfUnity π n U.unop (m₂.hom.app U z)).2 y trivial)⟩
  have : NeZero (n : k) := ⟨hn.ne_zero⟩; have := IsSepClosed.hasEnoughRootsOfUnity k n
  have : Sheaf.IsLocallySurjective α := ⟨fun {U} z ↦ by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
    rw [Scheme.mem_smallEtaleTopology_iff]; intro y
    let z' : μA n Γ(U.left, ⊤) := z; let zV : Γ(U.left, ⊤) := (z'.toMul : Γ(U.left, ⊤)ˣ)
    let φ := baseRingHom π U; let ev := (IsLocalRing.residue (U.left.presheaf.stalk y)).comp
      (U.left.presheaf.germ ⊤ y trivial).hom
    have hz1 : zV ^ n = 1 := (Units.val_pow_eq_pow_val z'.toMul.1 n).symm.trans <|
      congrArg Units.val ((mem_rootsOfUnity n _).mp z'.toMul.2)
    have hzpow : ev zV ^ n = 1 := by rw [← map_pow, hz1, map_one]
    obtain ⟨m, hmlt, hm⟩ := (hζ.map_of_injective (ev.comp φ).injective).eq_pow_of_pow_eq_one hzpow
    let w : μA n k := Additive.ofMul ⟨(Units.mk0 ζ (hζ.ne_zero (NeZero.ne n))) ^ m, by
      rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, Units.ext_iff, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Units.val_mk0, hζ.pow_eq_one, one_pow]; rfl⟩
    let g : Γ(U.left, ⊤) := ∏ j ∈ (Finset.range n).erase m, (zV - φ (ζ ^ j))
    have hg_ne : ev g ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]; intro j hj
      rw [map_sub, show ev zV = ev (φ (ζ ^ m)) from hm.symm.trans (by simp [RingHom.comp_apply])]
      exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 <| hζ.pow_inj
        (Finset.mem_range.mp (Finset.mem_erase.mp hj).2) hmlt ((ev.comp φ).injective heq.symm)
    have hprod : (zV - φ (ζ ^ m)) * g = 0 := by
      have hev := congrArg (Polynomial.eval₂RingHom φ zV)
        (X_pow_sub_C_eq_prod hζ (NeZero.pos n) (one_pow n))
      simp only [map_sub, map_pow, map_one, map_prod, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C, mul_one] at hev
      have hev' : ∏ j ∈ Finset.range n, (zV - φ (ζ ^ j)) = zV ^ n - 1 :=
        (Finset.prod_congr rfl fun j _ ↦ congrArg (zV - ·) (map_pow φ ζ j)).trans hev.symm
      exact (Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr hmlt)).trans <|
        hev'.trans ((congrArg (· - 1) hz1).trans (sub_self 1))
    have hy : y ∈ U.left.basicOpen g :=
      (U.left.mem_basicOpen_top g y).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hg_ne)
    let V : X.Etale := have := U.prop; Scheme.Etale.mk ((U.left.basicOpen g).ι ≫ U.hom)
    let fV : V ⟶ U := (Scheme.Etale.forgetFullyFaithful X).preimage
      (Over.homMk (U.left.basicOpen g).ι rfl)
    have hfV : fV.left = (U.left.basicOpen g).ι :=
      congrArg CommaMorphism.left ((Scheme.Etale.forgetFullyFaithful X).map_preimage _)
    refine ⟨V, fV, ⟨y, hy⟩, ⟨LocallyConstant.const _ w, Additive.toMul.injective <| Subtype.ext <|
      Units.ext <| TopCat.Presheaf.section_ext V.left.sheaf ⊤ _ _ fun y' hy' ↦ ?_⟩,
      congrArg (fun m ↦ m ⟨y, hy⟩) hfV⟩
    have hgerm : U.left.presheaf.germ ⊤ (fV.left y') trivial zV =
        U.left.presheaf.germ ⊤ (fV.left y') trivial (φ ((w.toMul : kˣ) : k)) := sub_eq_zero.mp <| by
      rw [show ((w.toMul : kˣ) : k) = ζ ^ m by simp [w], ← map_sub]
      have hgm := congrArg (U.left.presheaf.germ ⊤ (fV.left y') trivial) hprod
      rw [map_mul, map_zero] at hgm
      exact ((U.left.mem_basicOpen_top g (fV.left y')).mp (hfV ▸ y'.2)).mul_left_eq_zero.mp hgm
    exact ((glueRootOfUnity π n V _).2 y' hy').trans <|
      (congrArg (V.left.presheaf.germ ⊤ y' hy') (baseRingHom_comp π fV _).symm).trans <|
      (Scheme.Hom.germ_stalkMap_apply fV.left ⊤ y' hy' _).symm.trans <|
      (congrArg (fV.left.stalkMap y') hgerm.symm).trans
        (Scheme.Hom.germ_stalkMap_apply fV.left ⊤ y' hy' zV)⟩
  have := Sheaf.epi_of_isLocallySurjective α; have := isIso_of_mono_of_epi α; exact (asIso α).symm

/-- On a constant section `ζ : μ_n(k)`, `(smallEtaleMuIsoLocallyConstant π n hn).inv` pulls
back `ζ` along `U.left ⟶ Spec k`. -/
@[simp] lemma smallEtaleMuIsoLocallyConstant_inv_const {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : IsUnit (n : k))
    (U : X.Etale) (ζ : Additive (rootsOfUnity n k)) :
    (smallEtaleMuIsoLocallyConstant π n hn).inv.hom.app (op U) (LocallyConstant.const U.left ζ) =
      Additive.ofMul (restrictRootsOfUnity
        (((U.hom ≫ π).appTop.hom).comp (Scheme.ΓSpecIso (.of k)).inv.hom) n ζ.toMul) :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    TopCat.Presheaf.section_ext U.left.sheaf ⊤ _ _ fun y hy ↦
      (glueRootOfUnity π n U (LocallyConstant.const U.left ζ)).2 y hy

/-- On the pullback of `ζ : μ_n(k)`, `(smallEtaleMuIsoLocallyConstant π n hn).hom` evaluates to
the constant section `ζ`. -/
lemma smallEtaleMuIsoLocallyConstant_hom_const {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : IsUnit (n : k))
    (U : X.Etale) (ζ : Additive (rootsOfUnity n k)) :
    (smallEtaleMuIsoLocallyConstant π n hn).hom.hom.app (op U)
        (Additive.ofMul (restrictRootsOfUnity
          (((U.hom ≫ π).appTop.hom).comp (Scheme.ΓSpecIso (.of k)).inv.hom) n ζ.toMul)) =
      LocallyConstant.const U.left ζ :=
  (congrArg ((smallEtaleMuIsoLocallyConstant π n hn).hom.hom.app (op U))
    (smallEtaleMuIsoLocallyConstant_inv_const π n hn U ζ).symm).trans <| by
      change ((smallEtaleMuIsoLocallyConstant π n hn).inv ≫
        (smallEtaleMuIsoLocallyConstant π n hn).hom).hom.app (op U) _ = _
      rw [(smallEtaleMuIsoLocallyConstant π n hn).inv_hom_id]
      rfl

/-- `smallEtaleMuIsoLocallyConstant` is compatible with modulus reduction `m ∣ m'`. -/
theorem smallEtaleMuIsoLocallyConstant_reduce_comm {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) {m m' : ℕ} [NeZero m] [NeZero m']
    (hdvd : m ∣ m') (hm' : IsUnit (m' : k)) :
    smallEtaleMuReduce X hdvd ≫ (smallEtaleMuIsoLocallyConstant π m (isUnit_of_dvd hdvd hm')).hom =
      (smallEtaleMuIsoLocallyConstant π m' hm').hom ≫
        X.smallEtaleLocallyConstantAbMap (rootsOfUnityReduceHom k hdvd) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun c ↦ Additive.toMul.injective <|
    Subtype.ext <| Units.ext <| TopCat.Presheaf.section_ext U.unop.left.sheaf ⊤ _ _ fun y hy ↦ by
      let c' := (X.smallEtaleLocallyConstantAbMap (rootsOfUnityReduceHom k hdvd)).hom.app U c
      change U.unop.left.presheaf.germ ⊤ y hy ((((glueRootOfUnity π m' U.unop c).1.toMul :
        Γ(U.unop.left, ⊤)ˣ) ^ (m' / m) : Γ(U.unop.left, ⊤)ˣ) : Γ(U.unop.left, ⊤)) = _
      rw [Units.val_pow_eq_pow_val, map_pow, (glueRootOfUnity π m' U.unop c).2 y hy, ← map_pow,
        ← map_pow, ← Units.val_pow_eq_pow_val]
      exact ((glueRootOfUnity π m U.unop c').2 y hy).symm
end SmallEtaleMuTwist
/-! ### 2. Affine Curve `𝔾_m` Acyclicity over Algebraically Closed Fields -/
section PureAlgAffineDivSES
variable {k : Type u} [Field k]
private abbrev LA (f : k[X]) := Localization.Away f

private abbrev AEt (f : k[X]) := (Spec (.of (LA f))).AffineEtale

private abbrev CurvePts (f : k[X]) : Type u := { a : k // f.eval a ≠ 0 }

private def curveEval (f : k[X]) (a : CurvePts f) : LA f →+* k :=
  IsLocalization.Away.lift f (IsUnit.mk0 (f.eval a.1) a.2) (g := Polynomial.evalRingHom a.1)

private lemma curveEval_algebraMap {f : k[X]} (a : CurvePts f) (p : k[X]) :
    curveEval f a (algebraMap k[X] (LA f) p) = p.eval a.1 :=
  IsLocalization.Away.lift_eq (S := LA f) f _ p

private lemma isDomain_away_poly {f : k[X]} (hf : f ≠ 0) : IsDomain (LA f) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))

private def awayToRatFunc {f : k[X]} (hf : f ≠ 0) : LA f →+* RatFunc k :=
  IsLocalization.Away.lift f (g := algebraMap k[X] (RatFunc k))
    (IsUnit.mk0 _ (RatFunc.algebraMap_ne_zero hf))

private lemma awayToRatFunc_algebraMap {f : k[X]} (hf : f ≠ 0) (p : k[X]) :
    awayToRatFunc hf (algebraMap k[X] (LA f) p) = algebraMap k[X] (RatFunc k) p :=
  IsLocalization.Away.lift_eq (S := LA f) f _ p

private lemma isFractionRing_awayToRatFunc {f : k[X]} (hf : f ≠ 0) :
    let _ := isDomain_away_poly hf; let _ := (awayToRatFunc hf).toAlgebra
    IsFractionRing (LA f) (RatFunc k) :=
  let _ := isDomain_away_poly hf; let _ := (awayToRatFunc hf).toAlgebra
  have : IsScalarTower k[X] (LA f) (RatFunc k) :=
    .of_algebraMap_eq fun p ↦ (awayToRatFunc_algebraMap hf p).symm
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) _ _

private def affCurvePt [IsAlgClosed k] (f : k[X]) (a : CurvePts f) :
    (Spec (.of (LA f))).smallEtaleTopology.Point.{u} :=
  Scheme.pointSmallEtale (specHom (curveEval f a))

private lemma affCurvePt_ext [IsAlgClosed k] {f : k[X]} {a : CurvePts f} {U : AEt f}
    {u v : affPtFib (affCurvePt f a) U} (h : u.left = v.left) : u = v := Over.OverMorphism.ext h

private abbrev affEtR {f : k[X]} (U : AEt f) : LA f →+* (U.left.unop : Type u) :=
  (Scheme.Spec.preimage U.hom).unop.hom

private lemma affEtR_et {f : k[X]} (U : AEt f) :
    let _ := (affEtR U).toAlgebra; Algebra.Etale (LA f) (U.left.unop : Type u) := by
  let _ := (affEtR U).toAlgebra
  have : Etale (specHom (affEtR U)) := by
    rw [show specHom (affEtR U) = U.hom from Scheme.Spec.map_preimage U.hom]; exact U.prop
  exact RingHom.etale_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance

private abbrev affPtHom [IsAlgClosed k] {f : k[X]} {a : CurvePts f} {U : AEt f}
    (u : affPtFib (affCurvePt f a) U) : (U.left.unop : Type u) →+* k :=
  (Scheme.Spec.preimage u.left).unop.hom

private lemma affPtHom_comp [IsAlgClosed k] {f : k[X]} {a : CurvePts f} {U : AEt f}
    (u : affPtFib (affCurvePt f a) U) : (affPtHom u).comp (affEtR U) = curveEval f a :=
  specCompRingHom <| (congrArg₂ (· ≫ ·) (Scheme.Spec.map_preimage u.left)
    (Scheme.Spec.map_preimage U.hom)).trans (Over.w u)

private lemma finite_affCurvePt [IsAlgClosed k] (f : k[X]) (a : CurvePts f) (U : AEt f) :
    Finite (affPtFib (affCurvePt f a) U) := by
  let R := LA f; let B := (U.left.unop : Type u); let _ := (affEtR U).toAlgebra
  let _ : Algebra R k := (curveEval f a).toAlgebra; have := affEtR_et U
  let T := TensorProduct R k B
  have : Module.Finite k T := Algebra.FormallyUnramified.finite_of_free k T
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  let toHom (u : affPtFib (affCurvePt f a) U) : T →ₐ[k] k := Algebra.TensorProduct.lift
    (AlgHom.id k k) { toRingHom := affPtHom u, commutes' := RingHom.congr_fun (affPtHom_comp u) }
    fun _ _ ↦ .all _ _
  have hval (u) (x : k) (y : B) : toHom u (x ⊗ₜ[R] y) = x * affPtHom u y :=
    (Algebra.TensorProduct.lift_tmul _ _ _ x y).trans rfl
  have hmin (u : affPtFib (affCurvePt f a) U) :
      RingHom.ker (toHom u).toRingHom ∈ minimalPrimes T := by
    let P := RingHom.ker (toHom u).toRingHom; have hPp : P.IsPrime := RingHom.ker_isPrime _
    refine ⟨⟨hPp, bot_le⟩, fun Q ⟨_, _⟩ hQP ↦ ?_⟩
    have := Ideal.Quotient.isDomain Q
    have := Module.Finite.of_surjective (Ideal.Quotient.mkₐ k Q).toLinearMap
      Ideal.Quotient.mk_surjective
    have := Algebra.IsIntegral.of_finite k (T ⧸ Q)
    exact ((Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr
      ((Algebra.IsIntegral.isField_iff_isField (algebraMap k (T ⧸ Q)).injective).mp
        (Field.toIsField k))).eq_of_le hPp.ne_top hQP |>.ge
  have : Finite (minimalPrimes T) := (minimalPrimes.finite_of_isNoetherianRing T).to_subtype
  refine Finite.of_injective (fun u ↦ (⟨RingHom.ker (toHom u).toRingHom, hmin u⟩ :
    minimalPrimes T)) fun u₁ u₂ h ↦ affCurvePt_ext <| (Scheme.Spec.map_preimage _).symm.trans <|
      (congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun b ↦ ?_).trans
        (Scheme.Spec.map_preimage _)
  have hker : RingHom.ker (toHom u₁).toRingHom = _ := congrArg Subtype.val h
  have h2 : toHom u₂ ((1 : k) ⊗ₜ[R] b - toHom u₁ ((1 : k) ⊗ₜ[R] b) ⊗ₜ[R] (1 : B)) = 0 :=
    RingHom.mem_ker.mp (hker ▸ RingHom.mem_ker.mpr <| (map_sub (toHom u₁) _ _).trans <|
      (congrArg₂ (· - ·) (hval u₁ 1 b) ((hval u₁ _ 1).trans
        (congrArg₂ (· * ·) (hval u₁ 1 b) (map_one _)))).trans (by ring))
  have h3 : (1 : k) * affPtHom u₂ b - (1 * affPtHom u₁ b) * 1 = 0 :=
    (congrArg₂ (· - ·) (hval u₂ 1 b).symm ((hval u₂ _ 1).trans
      (congrArg₂ (· * ·) (hval u₁ 1 b) (map_one _))).symm).trans
      ((map_sub (toHom u₂) _ _).symm.trans h2)
  rw [one_mul, one_mul, mul_one, sub_eq_zero] at h3; exact h3.symm

private lemma ker_curveEval {f : k[X]} (a : CurvePts f) :
    RingHom.ker (curveEval f a) =
      Ideal.span {algebraMap k[X] (LA f) (Polynomial.X - Polynomial.C a.1)} := by
  refine le_antisymm (fun z hz ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr <| by
    rw [RingHom.mem_ker, curveEval_algebraMap]; simp)
  obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
  let fm : Submonoid.powers f := ⟨f ^ m, ⟨m, rfl⟩⟩
  have hp0 : p.eval a.1 = 0 := by
    have := congrArg (curveEval f a) (IsLocalization.mk'_spec' (LA f) p fm)
    rw [map_mul, RingHom.mem_ker.mp hz, mul_zero, curveEval_algebraMap] at this; exact this.symm
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
  refine Ideal.mem_span_singleton'.mpr ⟨IsLocalization.mk' (LA f) r fm, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, mul_right_comm, mul_comm (IsLocalization.mk' ..),
    IsLocalization.mk'_spec' (LA f) r fm, ← map_mul, mul_comm r, ← hr]

private lemma dvr_ker_curveEval {f : k[X]} (hf : f ≠ 0) (a : CurvePts f) :
    let _ := isDomain_away_poly hf
    have : (RingHom.ker (curveEval f a)).IsPrime := RingHom.ker_isPrime _
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (curveEval f a))) := by
  let R := LA f; let _ := isDomain_away_poly hf
  have := isPrincipalIdealRing_of_isLocalization (S := R) (Submonoid.powers f)
  have : (RingHom.ker (curveEval f a)).IsPrime := RingHom.ker_isPrime _
  exact isDiscreteValuationRing_atPrime_of_pid (P := RingHom.ker (curveEval f a)) fun h0 ↦
    Polynomial.X_sub_C_ne_zero a.1 <| IsLocalization.injective R
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf)) <|
        (Ideal.span_singleton_eq_bot.mp (ker_curveEval a ▸ h0)).trans (map_zero _).symm

private lemma exists_mem_of_local_maximal {D F : Type u} [CommRing D] [CommRing F] (ι : D →+* F)
    (w : F) (hw : ∀ M : Ideal D, M.IsMaximal → ∃ c s : D, s ∉ M ∧ ι c = w * ι s) :
    ∃ d : D, ι d = w := by
  let I : Ideal D :=
    { carrier := { r : D | ∃ c : D, ι c = w * ι r }, zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [map_add, h₁, h₂, map_add, mul_add]⟩
      smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a * c, by rw [smul_eq_mul, map_mul, map_mul, hc]; ring⟩ }
  by_cases h1 : (1 : D) ∈ I
  · obtain ⟨d, hd⟩ := h1; exact ⟨d, by simpa using hd⟩
  · obtain ⟨M, hMm, hIM⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).mpr h1)
    obtain ⟨c, s, hsM, hcs⟩ := hw M hMm; exact False.elim (hsM (hIM ⟨c, hcs⟩))

private lemma affPtHom_under [IsAlgClosed k] {f : k[X]} {a : CurvePts f} {U : AEt f}
    (u : affPtFib (affCurvePt f a) U) :
    let _ := (affEtR U).toAlgebra
    (RingHom.ker (affPtHom u)).under (LA f) = RingHom.ker (curveEval f a) :=
  let _ := (affEtR U).toAlgebra
  Ideal.ext fun r ↦ by change affPtHom u (affEtR U r) = 0 ↔ _; rw [← affPtHom_comp u]; rfl

private lemma dvr_atPrime_of_eq {R : Type u} [CommRing R] [IsDomain R] {I₁ I₂ : Ideal R}
    [I₁.IsPrime] [I₂.IsPrime] (heq : I₁ = I₂)
    (hD : IsDiscreteValuationRing (Localization.AtPrime I₂)) :
    IsDiscreteValuationRing (Localization.AtPrime I₁) := by subst heq; exact hD

private lemma dvr_affPtHom_under [IsAlgClosed k] {f : k[X]} (hf : f ≠ 0) {a : CurvePts f}
    {U : AEt f} (u : affPtFib (affCurvePt f a) U) :
    let _ := isDomain_away_poly hf; let _ := (affEtR U).toAlgebra
    have : (RingHom.ker (affPtHom u)).IsPrime := RingHom.ker_isPrime _
    IsDiscreteValuationRing (Localization.AtPrime ((RingHom.ker (affPtHom u)).under (LA f))) :=
  let _ := isDomain_away_poly hf; let _ := (affEtR U).toAlgebra
  have : (RingHom.ker (affPtHom u)).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (curveEval f a)).IsPrime := RingHom.ker_isPrime _
  dvr_atPrime_of_eq (affPtHom_under u) (dvr_ker_curveEval hf a)

private def affCurveOrd [IsAlgClosed k] {f : k[X]} (hf : f ≠ 0) (U : AEt f) (a : CurvePts f)
    (u : affPtFib (affCurvePt f a) U)
    (g : let _ := (affEtR U).toAlgebra; let _ := (awayToRatFunc hf).toAlgebra
      (TensorProduct (LA f) (U.left.unop : Type u) (RatFunc k))ˣ) : ℤ :=
  let _ := isDomain_away_poly hf; let _ := (awayToRatFunc hf).toAlgebra
  have := isPrincipalIdealRing_of_isLocalization (S := LA f) (Submonoid.powers f)
  have := isFractionRing_awayToRatFunc hf; let _ := (affEtR U).toAlgebra; have := affEtR_et U
  have : (RingHom.ker (affPtHom u)).IsPrime := RingHom.ker_isPrime _
  have _ := dvr_affPtHom_under hf u
  etaleDvrOrder (R := LA f) (K := RatFunc k) (RingHom.ker (affPtHom u)) g

private lemma affCurveOrd_lin [IsAlgClosed k] [DecidableEq k] {f : k[X]} (hf : f ≠ 0) (W : AEt f)
    (a a' : CurvePts f) (w : affPtFib (affCurvePt f a') W) :
    let _ := (affEtR W).toAlgebra; let _ := (awayToRatFunc hf).toAlgebra
    affCurveOrd hf W a' w (uMap (Algebra.TensorProduct.includeRight (R := LA f)
        (A := (W.left.unop : Type u)) (B := RatFunc k)).toRingHom.toMonoidHom
      (Units.mk0 (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a.1))
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a.1)))) =
      if a' = a then 1 else 0 := by
  let R := LA f; let K := RatFunc k; let B := (W.left.unop : Type u)
  let _ := isDomain_away_poly hf; let _ := (affEtR W).toAlgebra; have := affEtR_et W
  have := isPrincipalIdealRing_of_isLocalization (S := R) (Submonoid.powers f)
  let _ := (awayToRatFunc hf).toAlgebra; have := isFractionRing_awayToRatFunc hf
  let P := RingHom.ker (affPtHom w); have : P.IsPrime := RingHom.ker_isPrime _
  have _ := dvr_affPtHom_under hf w; let hD := etale_localRing_dvr (R := R) P
  let _ := hD.choose; let _ := hD.choose_spec.choose
  let xa := algebraMap k[X] R (Polynomial.X - Polynomial.C a.1)
  have hev : etaleTensorToFrac (R := R) (K := K) P ((1 : B) ⊗ₜ[R] algebraMap k[X] K
      (Polynomial.X - Polynomial.C a.1)) =
      algebraMap (Localization.AtPrime P) _ (algebraMap R _ xa) :=
    (congrArg (etaleTensorToFrac (R := R) (K := K) P)
      (congrArg ((1 : B) ⊗ₜ[R] ·) (awayToRatFunc_algebraMap hf _).symm)).trans
      (etaleTensorToFrac_one_tmul_algebraMap (R := R) (K := K) _ _)
  by_cases ha' : a' = a
  · subst ha'; simp only [↓reduceIte]
    have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (P.under R)) =
        Ideal.span {algebraMap R _ xa} :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal (P.under R) _).symm.trans
        ((congrArg (Ideal.map _) ((affPtHom_under w).trans (ker_curveEval a'))).trans
          ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)))
    have hirr := hD.choose_spec.choose_spec.2 (algebraMap R _ xa)
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax)
    exact dvrOrder_eq_of_eq_mul_zpow _ hirr _ 1 1 (by
      rw [Units.val_one, map_one, one_mul, zpow_one, Localization.localRingHom_to_map,
        ← IsScalarTower.algebraMap_apply R B]; exact hev)
  · simp only [ha', ↓reduceIte]
    have hne : xa ∉ P.under R := by
      rw [affPtHom_under w, RingHom.mem_ker, curveEval_algebraMap]
      simpa [sub_eq_zero] using mt Subtype.ext ha'
    have huQ : IsUnit (algebraMap R (Localization.AtPrime P) xa) := by
      rw [IsScalarTower.algebraMap_apply R B]
      exact IsLocalization.map_units (Localization.AtPrime P) (⟨affEtR W _, hne⟩ : P.primeCompl)
    exact (congrArg (dvrOrder (Localization.AtPrime P))
      (Units.ext (hev.trans (congrArg _ huQ.unit_spec.symm)))).trans
      (dvrOrder_unit_eq_zero _ huQ.unit)

private lemma affCurveOrd_fin [IsAlgClosed k] {f : k[X]} (hf : f ≠ 0) (U : AEt f)
    (gx : let _ := (affEtR U).toAlgebra; let _ := (awayToRatFunc hf).toAlgebra
      (TensorProduct (LA f) (U.left.unop : Type u) (RatFunc k))ˣ) :
    ∃ T : Finset (CurvePts f), ∀ a ∉ T, ∀ u, affCurveOrd hf U a u gx = 0 := by
  classical
  let R := LA f; let K := RatFunc k; let B := (U.left.unop : Type u)
  let _ := isDomain_away_poly hf; let _ := (awayToRatFunc hf).toAlgebra
  have := isPrincipalIdealRing_of_isLocalization (S := R) (Submonoid.powers f)
  have := isFractionRing_awayToRatFunc hf; let _ := (affEtR U).toAlgebra; have := affEtR_et U
  have := IsLocalization.tensor (R := R) (S := B) K (nonZeroDivisors R)
  obtain ⟨⟨a₁, ⟨_, r₁, hr₁, hr₁E⟩⟩, ha₁⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) gx.1
  obtain ⟨⟨a₂, ⟨_, r₂, hr₂, hr₂E⟩⟩, ha₂⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) gx⁻¹.1
  obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hpm⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) (r₁ * r₂)
  dsimp only at ha₁ ha₂ hpm; have hp0 : p ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero (mul_mem hr₁ hr₂)
    (hpm ▸ h0 ▸ IsLocalization.mk'_zero _)
  refine ⟨p.roots.toFinset.attach.filterMap
    (fun c ↦ if h : f.eval c.1 ≠ 0 then some ⟨c.1, h⟩ else none)
    (fun _ _ _ h1 h2 ↦ by split_ifs at h1 h2 <;> simp_all [Subtype.ext_iff]), fun a ha u ↦ ?_⟩
  have hpa : p.eval a.1 ≠ 0 := fun h0 ↦ ha <| (Finset.mem_filterMap _).mpr
    ⟨⟨a.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr h0)⟩, Finset.mem_attach _ _,
      by simp [a.2]⟩
  let P := RingHom.ker (affPtHom u); have : P.IsPrime := RingHom.ker_isPrime _
  have _ := dvr_affPtHom_under hf u; let BP := Localization.AtPrime P
  let h := etale_localRing_dvr (R := R) P; let _ := h.choose; let _ := h.choose_spec.choose
  have hrs_not : r₁ * r₂ ∉ P.under R := by
    rw [affPtHom_under u, RingHom.mem_ker]; intro h0; have := congrArg (curveEval f a)
      (IsLocalization.mk'_spec' R p (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f))
    rw [map_mul, hpm, h0, mul_zero, curveEval_algebraMap] at this; exact hpa this.symm
  let φ := etaleTensorToFrac (R := R) (K := K) P
  have hL := etaleTensorToFrac_includeLeft (R := R) (K := K) P
  have hEqY (z : TensorProduct R B K) (c : B) (r : R) (hr : r ∈ nonZeroDivisors R)
      (hrq : r ∉ P.under R) (hz : IsLocalization.mk' (TensorProduct R B K) c
        (⟨affEtR U r, r, hr, rfl⟩ : Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) = z) :
      algebraMap BP (FractionRing BP) (IsLocalization.mk' BP c (⟨affEtR U r, hrq⟩ : P.primeCompl)) =
        φ z :=
    mul_right_cancel₀ (b := algebraMap BP (FractionRing BP) (algebraMap B BP (affEtR U r)))
      (fun h0 ↦ nonZeroDivisors.ne_zero hr (h.choose_spec.choose_spec.1 <|
        (IsScalarTower.algebraMap_apply R B BP r).trans <|
          (IsFractionRing.injective BP _ (h0.trans (map_zero _).symm)).trans (map_zero _).symm)) <|
      by rw [← map_mul, mul_comm, IsLocalization.mk'_spec' BP c (⟨affEtR U r, hrq⟩ : P.primeCompl)]
         have hmk := (map_mul φ _ _).symm.trans (congrArg φ
           (IsLocalization.mk'_spec' (TensorProduct R B K) c
             (⟨affEtR U r, r, hr, rfl⟩ : Algebra.algebraMapSubmonoid B (nonZeroDivisors R))))
         exact (hL c).symm.trans <| hmk.symm.trans <|
           (congrArg₂ (· * ·) (hL (affEtR U r)) (congrArg φ hz)).trans (mul_comm _ _)
  have hr1 : r₁ ∉ P.under R := fun h' ↦ hrs_not (Ideal.mul_mem_right r₂ _ h')
  have hr2 : r₂ ∉ P.under R := fun h' ↦ hrs_not (Ideal.mul_mem_left (P.under R) r₁ h')
  have hy1 := hEqY gx.1 a₁ r₁ hr₁ hr1 (hr₁E ▸ ha₁)
  have hy2 := hEqY gx⁻¹.1 a₂ r₂ hr₂ hr2 (hr₂E ▸ ha₂)
  let uLoc : BPˣ := ⟨IsLocalization.mk' BP a₁ (⟨affEtR U r₁, hr1⟩ : P.primeCompl),
    IsLocalization.mk' BP a₂ (⟨affEtR U r₂, hr2⟩ : P.primeCompl),
    IsFractionRing.injective BP (FractionRing BP) <| by
      rw [map_mul, hy1, hy2, ← map_mul, Units.mul_inv, map_one, map_one],
    IsFractionRing.injective BP (FractionRing BP) <| by
      rw [map_mul, hy2, hy1, ← map_mul, Units.inv_mul, map_one, map_one]⟩
  exact (congrArg (dvrOrder BP) (Units.ext hy1.symm)).trans (dvrOrder_unit_eq_zero _ uLoc)

private lemma affCurve_domain_unit_of_ord_zero [IsAlgClosed k] {f : k[X]} (hf : f ≠ 0) (V : AEt f)
    [IsDomain (V.left.unop : Type u)]
    (gV : let _ := (affEtR V).toAlgebra; let _ := (awayToRatFunc hf).toAlgebra
      (TensorProduct (LA f) (V.left.unop : Type u) (RatFunc k))ˣ)
    (hgV : ∀ (a : CurvePts f) (u : affPtFib (affCurvePt f a) V), affCurveOrd hf V a u gV = 0) :
    let _ := (affEtR V).toAlgebra; let _ := (awayToRatFunc hf).toAlgebra
    ∃ uV : (V.left.unop : Type u)ˣ,
      uMap Algebra.TensorProduct.includeLeftRingHom.toMonoidHom uV = gV := by
  let R := LA f; let K := RatFunc k; let D₀ := (V.left.unop : Type u)
  let _ := isDomain_away_poly hf; let _ := (awayToRatFunc hf).toAlgebra
  have := isPrincipalIdealRing_of_isLocalization (S := R) (Submonoid.powers f)
  have := isFractionRing_awayToRatFunc hf; let _ := (affEtR V).toAlgebra; have := affEtR_et V
  have hdet := etale_domain_tensor_fractionRing_isField (R := R) (D := D₀) (K := K)
  let _ : Field (TensorProduct R D₀ K) := hdet.2.1.toField
  let _ : Algebra k D₀ := ((affEtR V).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R D₀ := ⟨fun _ _ _ ↦ by
    simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl⟩
  have := Algebra.FiniteType.trans (R := k) (S := R) (A := D₀) inferInstance inferInstance
  have hfinQ (M : Ideal D₀) [M.IsMaximal] :
      let _ := Ideal.Quotient.field M; Module.Finite k (D₀ ⧸ M) :=
    have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) Ideal.Quotient.mk_surjective
    let _ := Ideal.Quotient.field M; finite_of_finite_type_of_isJacobsonRing k (D₀ ⧸ M)
  have hM_dvr (M : Ideal D₀) [M.IsMaximal] :
      IsDiscreteValuationRing (Localization.AtPrime (M.under R)) := by
    let _ := Ideal.Quotient.field M; have := hfinQ M
    refine isDiscreteValuationRing_atPrime_of_pid (M.under R) fun hbot ↦ ?_
    let φM : k[X] →ₐ[k] D₀ ⧸ M := (Ideal.Quotient.mkₐ k M).comp
      { toRingHom := (affEtR V).comp (algebraMap k[X] R), commutes' := fun _ ↦ rfl }
    obtain ⟨q, hqM, hq0⟩ := (Algebra.IsIntegral.of_finite k (D₀ ⧸ M)).isIntegral (φM Polynomial.X)
    have hq_in : algebraMap k[X] R q ∈ M.under R := (Ideal.mem_under R M).mpr <|
      Ideal.Quotient.eq_zero_iff_mem.mp <| Polynomial.aeval_X_left_apply q ▸
        (Polynomial.aeval_algHom_apply φM Polynomial.X q).symm.trans hq0
    exact hqM.ne_zero <| IsLocalization.injective R (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero hf)) <|
        (Ideal.mem_bot.mp (hbot ▸ hq_in)).trans (map_zero _).symm
  have hord (M : Ideal D₀) [M.IsMaximal] :
      let _ := hM_dvr M; etaleDvrOrder (R := R) (K := K) M gV = 0 := by
    let _ := hM_dvr M; let _ := Ideal.Quotient.field M; have := hfinQ M
    have : Algebra.IsAlgebraic k (D₀ ⧸ M) := .of_finite k (D₀ ⧸ M)
    let liftK : (D₀ ⧸ M) →ₐ[k] k := IsAlgClosed.lift
    let ψ : D₀ →ₐ[k] k := liftK.comp (Ideal.Quotient.mkₐ k M)
    let a₀ := ψ (affEtR V (algebraMap k[X] R Polynomial.X))
    have hψP : (ψ.toRingHom.comp (affEtR V)).comp (algebraMap k[X] R) = Polynomial.evalRingHom a₀ :=
      Polynomial.ringHom_ext' (RingHom.ext fun c ↦
        (congrArg ψ (congrArg (affEtR V) (IsScalarTower.algebraMap_apply k k[X] R c).symm)).trans <|
          (ψ.commutes c).trans (Polynomial.eval_C (a := _)).symm) Polynomial.eval_X.symm
    let aPt : CurvePts f := ⟨a₀, fun h0 ↦
      ((IsLocalization.Away.algebraMap_isUnit f).map (ψ.toRingHom.comp (affEtR V))).ne_zero
        ((RingHom.congr_fun hψP f).trans h0)⟩
    have hψR : ψ.toRingHom.comp (affEtR V) = curveEval f aPt :=
      IsLocalization.ringHom_ext (Submonoid.powers f) (hψP.trans <|
        RingHom.ext fun p ↦ (curveEval_algebraMap aPt p).symm)
    let uPt : affPtFib (affCurvePt f aPt) V := Over.homMk (specHom ψ.toRingHom) <|
      (congrArg (specHom ψ.toRingHom ≫ ·) (Scheme.Spec.map_preimage V.hom).symm).trans <|
        (Spec.map_comp (CommRingCat.ofHom (affEtR V)) (CommRingCat.ofHom ψ.toRingHom)).symm.trans
          (congrArg Spec.map (CommRingCat.hom_ext hψR))
    have hker_u : RingHom.ker (affPtHom uPt) = M := Ideal.ext fun d ↦ by
      have hψ_u : affPtHom uPt = ψ.toRingHom := congrArg CommRingCat.Hom.hom <|
        Spec.map_injective (Scheme.Spec.map_preimage (specHom ψ.toRingHom))
      rw [RingHom.mem_ker, hψ_u]
      exact (map_eq_zero_iff liftK liftK.injective).trans Ideal.Quotient.eq_zero_iff_mem
    simpa [affCurveOrd, hker_u] using hgV _ uPt
  have hmem (w : (TensorProduct R D₀ K)ˣ) (hw : ∀ (M : Ideal D₀) [M.IsMaximal],
      let _ := hM_dvr M; etaleDvrOrder (R := R) (K := K) M w = 0) :
      ∃ d : D₀, Algebra.TensorProduct.includeLeftRingHom d = w.1 :=
    exists_mem_of_local_maximal Algebra.TensorProduct.includeLeftRingHom w.1 fun M _ ↦ by
      let _ := hM_dvr M; let hBP := etale_localRing_dvr (R := R) M; let BP := Localization.AtPrime M
      let _ := hBP.choose; let _ := hBP.choose_spec.choose
      let φ := etaleTensorToFrac (R := R) (K := K) M
      obtain ⟨y, hy⟩ := dvrOrder_nonneg_imp_mem BP (uMap φ.toRingHom.toMonoidHom w)
        (le_of_eq (hw M).symm)
      obtain ⟨⟨c, ⟨s, hs⟩⟩, hyEq⟩ := IsLocalization.mk'_surjective M.primeCompl y
      refine ⟨c, s, hs, φ.toRingHom.injective <| (etaleTensorToFrac_includeLeft M c).trans <|
        (congrArg (algebraMap BP _) <| ((mul_comm _ _).trans (IsLocalization.mk'_spec' BP c
          ⟨s, hs⟩)).symm.trans <| congrArg (· * algebraMap D₀ _ s) hyEq).trans <|
          (map_mul (algebraMap BP _) _ _).trans <| (congrArg₂ (· * ·) hy
            (etaleTensorToFrac_includeLeft M s).symm).trans (map_mul φ w.1 _).symm⟩
  obtain ⟨d₁, hd₁⟩ := hmem gV fun M _ ↦ hord M
  obtain ⟨d₂, hd₂⟩ := hmem gV⁻¹ fun M _ ↦ let _ := hM_dvr M
    by have h0 := (congrArg (etaleDvrOrder (R := R) (K := K) M) (inv_mul_cancel gV)).trans
         (etaleDvrOrder_unit M 1); rw [etaleDvrOrder_mul, hord M, add_zero] at h0; exact h0
  have h12 : d₁ * d₂ = 1 := hdet.2.2 <| by rw [map_mul, hd₁, hd₂, Units.mul_inv, map_one]
  exact ⟨⟨d₁, d₂, h12, mul_comm d₁ d₂ ▸ h12⟩, Units.ext hd₁⟩

private lemma sheaf_kernel_lift_eq {S : Scheme.{u}}
    {A B D : Sheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ D}
    {h : f ≫ g = 0} {U V W : S.AffineEtale} (fV : V ⟶ U) (φ : W ⟶ V)
    (z : (kernel g).obj.obj (op U)) (uV : A.obj.obj (op V))
    (huV : f.hom.app (op V) uV = B.obj.map fV.op ((kernel.ι g).hom.app (op U) z)) :
    (kernel.lift g f h).hom.app (op W) (A.obj.map φ.op uV) = (kernel g).obj.map (φ ≫ fV).op z := by
  apply (AddCommGrpCat.mono_iff_injective ((kernel.ι g).hom.app (op W))).mp
    ((NatTrans.mono_iff_mono_app _).mp ((sheafToPresheaf _ _).map_mono _) _)
  change ((kernel.lift g f h ≫ kernel.ι g).hom.app (op W)) (A.obj.map φ.op uV) = _
  rw [kernel.lift_ι, ← ConcreteCategory.comp_apply, f.hom.naturality φ.op,
    ConcreteCategory.comp_apply, huV, ← ConcreteCategory.comp_apply, ← B.obj.map_comp, ← op_comp,
    ← ConcreteCategory.comp_apply, ← (kernel.ι g).hom.naturality (φ ≫ fV).op,
    ConcreteCategory.comp_apply]

/-- **Étale cohomology vanishing of `𝔾_m` on affine open subsets of `𝔸¹_k`** over an algebraically
closed field `k`: `H^{q+1}_ét(Spec k[X][1/f], 𝔾_m) = 0` for every `f ≠ 0` and `q : ℕ`. -/
theorem subsingleton_H_succ_smallEtaleGm_localization_away_polynomial [IsAlgClosed k] {f : k[X]}
    (hf : f ≠ 0) (q : ℕ) :
    Subsingleton ((Spec (.of (Localization.Away f))).smallEtaleGm.H.{u} (q + 1)) := by
  classical
  let R := Localization.Away f; let S := Spec (.of R); let _ := isDomain_away_poly hf
  have := isPrincipalIdealRing_of_isLocalization (S := R) (Submonoid.powers f)
  let K := RatFunc k; let _ := (awayToRatFunc hf).toAlgebra; have := isFractionRing_awayToRatFunc hf
  let j : Spec (.of K) ⟶ S := specHom (awayToRatFunc hf); let J := Scheme.AffineEtale.topology S
  let FSpec := Scheme.AffineEtale.Spec S; let e := Scheme.AffineEtale.sheafEquiv S AddCommGrpCat.{u}
  let affGm := e.inverse.obj S.smallEtaleGm
  let F_K := (j.smallEtalePushforward AddCommGrpCat.{u}).obj (Spec (.of K)).smallEtaleGm
  let affGmK := e.inverse.obj F_K; let affGmToK := e.inverse.map (smallEtaleGmPushforwardHom j)
  let cPt := affCurvePt f; let affDiv := directSumSkyscraper cPt (finite_affCurvePt f)
  let incR {B : Type u} [CommRing B] [Algebra R B] :=
    (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := K)).toRingHom
  let gEquiv (U : S.AffineEtale) : let _ := (affEtR U).toAlgebra
      affGmK.obj.obj (op U) ≃+ Additive (TensorProduct R (U.left.unop : Type u) K)ˣ :=
    let _ := (affEtR U).toAlgebra; have := U.prop
    specPullbackGmEquiv (K := K) U.hom (Scheme.Spec.map_preimage _).symm
  let valAt (U : S.AffineEtale) (g : affGmK.obj.obj (op U)) (p : Σ a, affPtFib (cPt a) U) : ℤ :=
    let _ := (affEtR U).toAlgebra; affCurveOrd hf U p.1 p.2 (gEquiv U g).toMul
  let uLin (a : CurvePts f) : Kˣ := Units.mk0 (algebraMap k[X] K (Polynomial.X - Polynomial.C a.1))
    (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a.1))
  let divSec (U : S.AffineEtaleᵒᵖ) (g : affGmK.obj.obj U) : DirectSumSkyscraperSec cPt U.unop :=
    let _ := (affEtR U.unop).toAlgebra
    let hfU := affCurveOrd_fin hf U.unop (gEquiv U.unop g).toMul
    Finsupp.onFinset (hfU.choose.sigma fun a ↦
      @Finset.univ _ (@Fintype.ofFinite _ (finite_affCurvePt f a U.unop))) (valAt U.unop g)
      fun p hp ↦ Finset.mem_sigma.mpr ⟨by_contra fun hn ↦ hp (hfU.choose_spec p.1 hn p.2),
        @Finset.mem_univ _ (@Fintype.ofFinite _ (finite_affCurvePt f p.1 U.unop)) _⟩
  have hdivSec (U : S.AffineEtaleᵒᵖ) (g : affGmK.obj.obj U) (p) :
      divSec U g p = valAt U.unop g p := by dsimp only [divSec]; exact Finsupp.onFinset_apply ..
  let affDivHom : affGmK ⟶ affDiv := ⟨{
    app := fun U ↦ AddCommGrpCat.ofHom <| AddMonoidHom.mk' (divSec U) fun g₁ g₂ ↦
      Finsupp.ext fun p ↦ by
        let _ := (affEtR U.unop).toAlgebra; have := affEtR_et U.unop
        have : (RingHom.ker (affPtHom p.2)).IsPrime := RingHom.ker_isPrime _
        have _ := dvr_affPtHom_under hf p.2
        exact (hdivSec U (g₁ + g₂) p).trans <| (congrArg (etaleDvrOrder (R := R) (K := K) _)
          ((congrArg Additive.toMul (map_add (gEquiv U.unop) g₁ g₂)).trans
            (toMul_add _ _))).trans <| (etaleDvrOrder_mul (R := R) (K := K) _ _ _).trans <|
            (congrArg₂ (· + ·) (hdivSec U g₁ p).symm (hdivSec U g₂ p).symm).trans
              (Finsupp.add_apply (divSec U g₁) (divSec U g₂) p).symm
    naturality := fun {U V} φ ↦ abExt fun g ↦ Finsupp.ext fun ⟨a, v⟩ ↦ by
      let _ := (affEtR U.unop).toAlgebra; let _ := (affEtR V.unop).toAlgebra; have := U.unop.prop
      have := affEtR_et U.unop; have := affEtR_et V.unop; have := V.unop.prop
      have hφ_R : φ.unop.left.unop.hom.comp (affEtR U.unop) = affEtR V.unop := specCompRingHom <|
        (congrArg (Spec.map φ.unop.left.unop ≫ ·) (Scheme.Spec.map_preimage _)).trans
          (φ.unop.w.trans (Scheme.Spec.map_preimage _).symm)
      let φA : (U.unop.left.unop : Type u) →ₐ[R] (V.unop.left.unop : Type u) :=
        { toRingHom := φ.unop.left.unop.hom, commutes' := RingHom.congr_fun hφ_R }
      let Pv := RingHom.ker (affPtHom v)
      let Pu := RingHom.ker (affPtHom (affPtMap (cPt a) φ.unop v))
      have hker_eq : Pv.comap φA.toRingHom = Pu :=
        let hpt_c : (affPtHom v).comp φ.unop.left.unop.hom =
            affPtHom (affPtMap (cPt a) φ.unop v) := specCompRingHom <|
          (congrArg (· ≫ Spec.map φ.unop.left.unop) (Scheme.Spec.map_preimage v.left)).trans
            (Scheme.Spec.map_preimage _).symm
        Ideal.ext fun b ↦ iff_of_eq (congrArg (· = 0) (RingHom.congr_fun hpt_c b))
      have hmap_g := specPullbackGmEquiv_map (K := K) φA U.unop.hom
        (Scheme.Spec.map_preimage _).symm V.unop.hom (Scheme.Spec.map_preimage _).symm
        (FSpec.map φ.unop) rfl g
      have : Pv.IsPrime := RingHom.ker_isPrime _; have : Pu.IsPrime := RingHom.ker_isPrime _
      have : (RingHom.ker (curveEval f a)).IsPrime := RingHom.ker_isPrime _
      have _ := dvr_affPtHom_under hf v; have _ := dvr_affPtHom_under hf (affPtMap (cPt a) φ.unop v)
      have _ := dvr_atPrime_of_eq ((congrArg (Ideal.under R) hker_eq).trans (affPtHom_under _))
        (dvr_ker_curveEval hf a)
      change etaleDvrOrder (R := R) (K := K) Pv (gEquiv V.unop (affGmK.obj.map φ g)).toMul = _
      have hcast : ∀ (P₁ P₂ : Ideal _) [P₁.IsPrime] [P₂.IsPrime]
          [IsDiscreteValuationRing (Localization.AtPrime (P₁.under R))]
          [IsDiscreteValuationRing (Localization.AtPrime (P₂.under R))], P₁ = P₂ →
          etaleDvrOrder (R := R) (K := K) P₁ (gEquiv U.unop g).toMul =
            etaleDvrOrder (R := R) (K := K) P₂ (gEquiv U.unop g).toMul := by
        rintro _ _ _ _ _ _ rfl; rfl
      exact (congrArg (etaleDvrOrder (R := R) (K := K) Pv) hmap_g).trans
        ((etaleDvrOrder_naturality (R := R) (K := K) φA _ _).trans (hcast _ _ hker_eq)) }⟩
  have hzero : affGmToK ≫ affDivHom = 0 := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
    abExt fun u ↦ Finsupp.ext fun ⟨a, v⟩ ↦ by
      let _ := (affEtR U.unop).toAlgebra; have := affEtR_et U.unop; have := U.unop.prop
      have : (RingHom.ker (affPtHom v)).IsPrime := RingHom.ker_isPrime _
      have _ := dvr_affPtHom_under hf v
      exact (congrArg (etaleDvrOrder (R := R) (K := K) (RingHom.ker (affPtHom v)))
        (specPullbackGmEquiv_pushforward (R := R) (K := K) U.unop.hom
          (Scheme.Spec.map_preimage _).symm u.toMul)).trans (etaleDvrOrder_unit _ _)
  have : Mono affGmToK := ⟨fun {Z} m₁ m₂ hf ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
    abExt fun z ↦ by
      let B := (U.unop.left.unop : Type u); let _ := (affEtR U.unop).toAlgebra
      have := affEtR_et U.unop; have := U.unop.prop
      have hinc : Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
          B →+* TensorProduct R B K) := fun _ _ hab ↦ (TensorProduct.rid R B).symm.injective <|
        (Module.Flat.lTensor_preserves_injective_linearMap (M := B) (Algebra.linearMap R K)
          (IsFractionRing.injective R K)) (by simpa using hab)
      have hEq : (gEquiv U.unop (affGmToK.hom.app U (m₁.hom.app U z))).toMul.1 =
          (gEquiv U.unop (affGmToK.hom.app U (m₂.hom.app U z))).toMul.1 :=
        congrArg (fun m ↦ (gEquiv U.unop m).toMul.1)
          (ConcreteCategory.congr_hom (congrArg (fun m : Z ⟶ _ ↦ m.hom.app U) hf) z)
      have h1 (u : affGm.obj.obj U) : (gEquiv U.unop (affGmToK.hom.app U u)).toMul.1 =
          Algebra.TensorProduct.includeLeftRingHom (gIsoHom B u.toMul.1) :=
        congrArg Units.val (specPullbackGmEquiv_pushforward (R := R) (K := K) U.unop.hom
          (Scheme.Spec.map_preimage _).symm u.toMul)
      rw [h1, h1] at hEq; exact Additive.toMul.injective <| Units.ext <|
        (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective (hinc hEq)⟩
  have hexact : (ShortComplex.mk affGmToK affDivHom hzero).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    refine (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u})
      (kernel.lift affDivHom affGmToK hzero)).mp ⟨fun {U} z ↦ ?_⟩
    let g : affGmK.obj.obj (op U) := (kernel.ι affDivHom).hom.app (op U) z
    have hg : affDivHom.hom.app (op U) g = 0 :=
      (ConcreteCategory.comp_apply ((kernel.ι affDivHom).hom.app (op U)) _ z).symm.trans <|
        (ConcreteCategory.congr_hom (congrArg (fun m : kernel affDivHom ⟶ _ ↦ m.hom.app (op U))
          (kernel.condition affDivHom)) z).trans rfl
    have hLift (V : S.AffineEtale) [IsDomain (V.left.unop : Type u)] (fV : V ⟶ U)
        (W : S.AffineEtale) (φ : W ⟶ V) : ∃ sW : affGm.obj.obj (op W),
        (kernel.lift affDivHom affGmToK hzero).hom.app (op W) sW =
          (kernel affDivHom).obj.map (φ ≫ fV).op z := by
      let Bv := (V.left.unop : Type u); let _ := (affEtR V).toAlgebra; have : Etale V.hom := V.prop
      obtain ⟨uD, huD⟩ := affCurve_domain_unit_of_ord_zero hf V
        (gEquiv V (affGmK.obj.map fV.op g)).toMul fun a u ↦ by
          have h0 := (ConcreteCategory.congr_hom (affDivHom.hom.naturality fV.op) g).trans
            (by change affDiv.obj.map fV.op (affDivHom.hom.app (op U) g) = 0; rw [hg, map_zero])
          exact (hdivSec (op V) _ ⟨a, u⟩).symm.trans (congrArg (fun s : DirectSumSkyscraperSec cPt V
            ↦ s ⟨a, u⟩) h0)
      let uV : Γ(Spec (.of Bv), ⊤)ˣ := uMap (gIsoInv Bv).toMonoidHom uD
      let uV' : affGm.obj.obj (op V) := Additive.ofMul uV
      have huV : affGmToK.hom.app (op V) uV' = affGmK.obj.map fV.op g :=
        (gEquiv V).injective <| Additive.toMul.injective <| Units.ext <|
          (congrArg Units.val (specPullbackGmEquiv_pushforward (R := R) (K := K) V.hom
            (Scheme.Spec.map_preimage _).symm uV)).trans <|
              (congrArg (Algebra.TensorProduct.includeLeftRingHom : Bv →+* TensorProduct R Bv K)
                ((Scheme.ΓSpecIso (.of Bv)).commRingCatIsoToRingEquiv.apply_symm_apply uD.1)).trans
                (congrArg Units.val huD)
      exact ⟨affGm.obj.map φ.op uV', sheaf_kernel_lift_eq (A := affGm) (B := affGmK) (D := affDiv)
        (f := affGmToK) (g := affDivHom) (h := hzero) fV φ z uV' huV⟩
    choose D iCR iDom _ _ iD iOI _ hx using exists_affine_domain_open_etale_spec (FSpec.obj U)
    let VX (x : (FSpec.obj U).left) : S.AffineEtale := let _ := iCR x
      have : Etale (FSpec.obj U).hom := U.prop; have : IsOpenImmersion (iD x) := iOI x
      Scheme.AffineEtale.mk (iD x ≫ (FSpec.obj U).hom)
    let fX (x : (FSpec.obj U).left) : VX x ⟶ U := let _ := iCR x
      MorphismProperty.CostructuredArrow.homMk (Scheme.Spec.preimage (iD x)) trivial
        (congrArg (· ≫ U.hom) (Scheme.Spec.map_preimage (iD x)))
    refine J.superset_covering (S := Sieve.ofArrows VX fX) ?_ <|
      (Functor.IsDenseSubsite.functorPushforward_mem_iff (G := FSpec) (J := J)
        (K := S.smallEtaleTopology)).mp <| by
        rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
        exact Set.eq_univ_of_forall fun x ↦ let ⟨y, hy⟩ := hx x
          Set.mem_iUnion.mpr ⟨x, y, (congrArg (fun m ↦ m y)
            (Scheme.Spec.map_preimage (iD x))).trans hy⟩
    rintro W _ ⟨_, φ, _, ⟨x⟩, rfl⟩
    let _ := iCR x; have : IsDomain ((VX x).left.unop : Type u) := iDom x
    exact hLift (VX x) (fX x) W φ
  have hepi : Epi affDivHom := by
    refine (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{u}) affDivHom).mp
      ⟨fun {U} s ↦ ?_⟩
    induction s using Finsupp.induction_linear with
    | zero =>
      refine J.superset_covering (S := ⊤) ?_ (J.top_mem U)
      exact fun _ _ _ ↦ ⟨0, (map_zero _).trans (map_zero _).symm⟩
    | add _ _ h₁ h₂ =>
      refine J.superset_covering ?_ (J.intersection_covering h₁ h₂)
      rintro _ _ ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
      exact ⟨g₁ + g₂, (map_add _ g₁ g₂).trans <|
        (congrArg₂ (· + ·) hg₁ hg₂).trans (map_add _ _ _).symm⟩
    | single p m =>
      obtain ⟨a, u₀⟩ := p; let B := (U.left.unop : Type u); let _ := (affEtR U).toAlgebra
      have := affEtR_et U; let P₀ := RingHom.ker (affPtHom u₀)
      have hval (w : affPtFib (cPt a) U) (c : k) :
          affPtHom w (affEtR U (algebraMap k[X] R (Polynomial.C c))) = c := by
        change (affPtHom w).comp (affEtR U) _ = c
        rw [affPtHom_comp w, curveEval_algebraMap]; simp
      have hP_max (v : affPtFib (cPt a) U) : (RingHom.ker (affPtHom v)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨_, hval v c⟩
      have : Fintype (affPtFib (cPt a) U) := @Fintype.ofFinite _ (finite_affCurvePt f a U)
      have hsep (v : affPtFib (cPt a) U) (hv : v ≠ u₀) :
          ∃ h : B, h ∈ RingHom.ker (affPtHom v) ∧ h ∉ P₀ := by
        have hne : RingHom.ker (affPtHom v) ≠ P₀ := fun heq ↦ hv <| affCurvePt_ext <|
          (Scheme.Spec.map_preimage _).symm.trans <| (congrArg Spec.map <| CommRingCat.hom_ext <|
            RingHom.ext fun b ↦ sub_eq_zero.mp <| by
              have hmem' := heq ▸ (show b - affEtR U (algebraMap k[X] R
                  (Polynomial.C (affPtHom u₀ b))) ∈ P₀ by simp [P₀, RingHom.mem_ker, hval u₀])
              rw [RingHom.mem_ker, map_sub, hval v] at hmem'; exact hmem').trans
            (Scheme.Spec.map_preimage _)
        exact Set.not_subset.mp fun hsub ↦ hne <| (hP_max v).eq_of_le (hP_max u₀).ne_top hsub
      choose hv_in hv_ker hv_out using hsep
      let h : B := ∏ v ∈ (Finset.univ.erase u₀).attach, hv_in v.1 (Finset.ne_of_mem_erase v.2)
      have hh_out : h ∉ P₀ := fun hmem ↦
        let ⟨v, _, hv⟩ := (hP_max u₀).isPrime.prod_mem_iff.mp hmem
        hv_out v.1 (Finset.ne_of_mem_erase v.2) hv
      let el (i : Option { b : B // b ∈ P₀ }) : B := i.elim h Subtype.val
      let V (i : Option { b : B // b ∈ P₀ }) : S.AffineEtale := have : Etale U.hom := U.prop
        have := IsOpenImmersion.of_isLocalization (S := Localization.Away (el i)) (el i)
        Scheme.AffineEtale.mk (specHom (algebraMap B (Localization.Away (el i))) ≫ U.hom)
      let fV (i) : V i ⟶ U := MorphismProperty.CostructuredArrow.homMk
        (CommRingCat.ofHom (algebraMap B (Localization.Away (el i)))).op trivial rfl
      refine J.superset_covering (S := Sieve.ofArrows V fV) ?_ <|
        (Functor.IsDenseSubsite.functorPushforward_mem_iff (G := FSpec) (J := J)
          (K := S.smallEtaleTopology)).mp <| by
          rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
          exact Set.eq_univ_of_forall fun q ↦ by
            by_cases hq : P₀ ≤ q.asIdeal
            · exact Set.mem_iUnion.mpr ⟨none,
                (congrArg (q ∈ ·) (PrimeSpectrum.localization_away_comap_range
                  (Localization.Away h) h)).mpr fun hmem ↦ hh_out <|
                    show h ∈ RingHom.ker (affPtHom u₀) from
                      ((hP_max u₀).eq_of_le q.isPrime.ne_top hq).symm ▸ hmem⟩
            · obtain ⟨b, hbP, hbq⟩ := Set.not_subset.mp hq
              exact Set.mem_iUnion.mpr ⟨some ⟨b, hbP⟩,
                (congrArg (q ∈ ·) (PrimeSpectrum.localization_away_comap_range
                  (Localization.Away b) b)).mpr hbq⟩
      rintro W _ ⟨_, φ, _, ⟨i⟩, rfl⟩
      let ψW (w : affPtFib (cPt a) W) := (affPtHom w).comp φ.left.unop.hom
      have hcomp_pt (w : affPtFib (cPt a) W) :
          (ψW w).comp (algebraMap B (Localization.Away (el i))) =
            affPtHom (affPtMap (cPt a) (φ ≫ fV i) w) := specCompRingHom <|
        (congrArg (· ≫ _) (Spec.map_comp φ.left.unop (CommRingCat.ofHom (affPtHom w)))).trans <|
          (Category.assoc _ _ _).trans <| (congrArg₂ (· ≫ ·) (Scheme.Spec.map_preimage w.left)
            (Spec.map_comp (CommRingCat.ofHom (algebraMap B (Localization.Away (el i))))
              φ.left.unop).symm).trans (Scheme.Spec.map_preimage _).symm
      cases i with
      | some b =>
        refine ⟨0, (map_zero _).trans <| (Finsupp.ext fun ⟨a', w⟩ ↦ ?_).symm⟩
        change (Finsupp.single (⟨a, u₀⟩ : Σ b, affPtFib (cPt b) U) m)
          ⟨a', affPtMap (cPt a') (φ ≫ fV _) w⟩ = (0 : ℤ)
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        have ha' : a' = a := congrArg Sigma.fst heq; subst ha'
        exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b.1) b.1).map
          (ψW w)).ne_zero ((RingHom.congr_fun (hcomp_pt w) b.1).trans
            ((eq_of_heq (Sigma.mk.inj heq).2).symm ▸ RingHom.mem_ker.mp b.2))
      | none =>
        let _ := (affEtR W).toAlgebra; have := affEtR_et W
        let gW := (gEquiv W).symm (Additive.ofMul (uMap incR.toMonoidHom (uLin a ^ m)))
        refine ⟨gW, Finsupp.ext fun ⟨a', w⟩ ↦ (hdivSec (op W) gW ⟨a', w⟩).trans ?_⟩
        have : (RingHom.ker (affPtHom w)).IsPrime := RingHom.ker_isPrime _
        have _ := dvr_affPtHom_under hf w
        change valAt W gW ⟨a', w⟩ = (Finsupp.single (⟨a, u₀⟩ : Σ b, affPtFib (cPt b) U) m)
          ⟨a', affPtMap (cPt a') (φ ≫ fV none) w⟩
        have hval_gW : valAt W gW ⟨a', w⟩ = if a' = a then m else 0 := by
          simp only [valAt, affCurveOrd, gW, AddEquiv.apply_symm_apply, toMul_ofMul, map_zpow,
            etaleDvrOrder_zpow]
          have := affCurveOrd_lin hf W a a' w; simp only [affCurveOrd] at this; rw [this]
          split_ifs <;> simp
        rw [hval_gW, Finsupp.single_apply]
        by_cases ha' : a' = a
        · subst ha'; simp only [↓reduceIte]
          have hu_eq : affPtMap (cPt a') (φ ≫ fV none) w = u₀ := by
            by_contra hne; obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem
              (fun v : {v // v ∈ Finset.univ.erase u₀} ↦ hv_in v.1 (Finset.ne_of_mem_erase v.2))
              (Finset.mem_attach _ ⟨_, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩)
            exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map
              (ψW w)).ne_zero ((RingHom.congr_fun (hcomp_pt w) h).trans
                (RingHom.mem_ker.mp ((show h = _ from hc).symm ▸
                  Ideal.mul_mem_right c _ (hv_ker _ hne))))
          simp [hu_eq]
        · simp [ha', Ne.symm ha']
  have hsc : (ShortComplex.mk affGmToK affDivHom hzero).ShortExact := ⟨hexact⟩
  have hGmK : Subsingleton (affGmK.H.{u} (q + 1)) :=
    have := subsingleton_specSmallEtaleGm_H_succ_of_isC1 (K := K) q
    have : Subsingleton (F_K.H.{u} (q + 1)) := (AddEquiv.ofBijective _
      (j.bijective_smallEtaleLerayEdge_of_isZero_higherDirectImage
        (fun p ↦ isZero_higherDirectImage_gm_fractionRing (R := R) (K := K) p)
        (q + 1))).toEquiv.subsingleton
    (affineEtaleHAddEquiv F_K (q + 1)).toEquiv.subsingleton
  let T : S.AffineEtale := Scheme.AffineEtale.mk (𝟙 S); let hT := isTerminalAffineEtaleMkId (.of R)
  have hAff : Subsingleton (affGm.H.{u} (q + 1)) := by
    cases q with
    | zero =>
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hsc 0 1 rfl hGmK x
      let d : DirectSumSkyscraperSec cPt T := Sheaf.H.equiv₀ affDiv hT y
      let uPt (a : CurvePts f) : affPtFib (cPt a) T :=
        Over.homMk (specHom (curveEval f a)) (by dsimp [T]; exact Category.comp_id _)
      let gT : affGmK.obj.obj (op T) := let _ := (affEtR T).toAlgebra
        (gEquiv T).symm (Additive.ofMul (uMap incR.toMonoidHom
          (∏ a ∈ d.support.image Sigma.fst, uLin a ^ d ⟨a, uPt a⟩)))
      have hsurj : Sheaf.H.map affDivHom 0 ((Sheaf.H.equiv₀ affGmK hT).symm gT) = y := by
        apply (Sheaf.H.equiv₀ affDiv hT).injective
        rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply]
        refine Finsupp.ext fun ⟨a', w⟩ ↦ (hdivSec (op T) gT ⟨a', w⟩).trans ?_
        have hw : w = uPt a' := affCurvePt_ext ((Category.comp_id _).symm.trans (Over.w w))
        subst hw; let _ := (affEtR T).toAlgebra; have := affEtR_et T
        have : (RingHom.ker (affPtHom (uPt a'))).IsPrime := RingHom.ker_isPrime _
        have _ := dvr_affPtHom_under hf (uPt a')
        simp only [valAt, affCurveOrd, gT, AddEquiv.apply_symm_apply, toMul_ofMul, map_prod,
          map_zpow, etaleDvrOrder_prod, etaleDvrOrder_zpow]
        rw [Finset.sum_congr rfl (g := fun a ↦ if a' = a then d ⟨a, uPt a⟩ else 0) fun a _ ↦ by
          have := affCurveOrd_lin hf T a a' (uPt a'); simp only [affCurveOrd] at this
          rw [this]; split_ifs <;> simp]
        by_cases ha' : a' ∈ d.support.image Sigma.fst
        · rw [Finset.sum_eq_single a' (fun _ _ hba ↦ by simp [Ne.symm hba]) (fun h ↦ absurd ha' h)]
          simp only [↓reduceIte]; rfl
        · rw [Finset.sum_eq_zero fun _ hb ↦ by simp [show a' ≠ _ from fun heq ↦ ha' (heq ▸ hb)]]
          by_contra hne; exact ha' (Finset.mem_image.mpr ⟨⟨a', uPt a'⟩,
            Finsupp.mem_support_iff.mpr (Ne.symm hne), rfl⟩)
      exact (Sheaf.H.exact_map_δ hsc 0 1 rfl y).mpr ⟨(Sheaf.H.equiv₀ affGmK hT).symm gT, hsurj⟩
    | succ q =>
      have := subsingleton_H'_succ_directSumSkyscraper cPt (finite_affCurvePt f) q T
      have hDiv := (affDiv.cohomologyPresheafObjIsoH (q + 1) hT).addCommGroupIsoToAddEquiv.symm
      exact Sheaf.H.subsingleton_X₁ hsc (q + 1) (q + 2) rfl hDiv.toEquiv.subsingleton hGmK
  exact (affineEtaleHAddEquiv S.smallEtaleGm (q + 1)).symm.toEquiv.subsingleton
end PureAlgAffineDivSES
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
