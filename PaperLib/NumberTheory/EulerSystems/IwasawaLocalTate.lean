module
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Iwasawa Cohomology Decomposition and Reflexive Local Tate Self-Duality
Following B. Perrin-Riou (1995), *Astérisque* 229, Ch. 1, Sec. 1.3, and P. Colmez (1998),
*Ann. of Math.* (2) 148, 485-609, Prop. II.1.1, this module formalizes concrete Iwasawa
involutions (`PowerSeries R`, `MonoidAlgebra R G`), reflexive `ι`-twisted duality (`IotaDual`),
Nakayama mod-`p^nu` and `p`-adic filtration descent, rank-2 freeness (`Module.Free`, `Module.rank`),
perfect reflexive self-duality under `cupPair`, ground producers (`p = 3, 5`), sharpness, and
cross-module Perrin-Riou local Tate-Coleman singular-quotient reciprocity with `ColemanQuotientF`.
-/

@[expose] public section
open scoped Matrix
namespace NumberTheory.EulerSystems.IwasawaLocalTate

universe u

/-! ### 1. Concrete Iwasawa Involutions and Reflexive Twisted Λ-Duality -/
/-- Predicate asserting that a ring equivalence `ι : Λ ≃+* Λ` is involutive (`ι (ι a) = a`). -/
def IsIotaInvolution (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) : Prop := ∀ a : Λ, ι (ι a) = a
/-- The identity ring equivalence `RingEquiv.refl Λ` satisfies `IsIotaInvolution`. -/
theorem isIotaInvolution_refl (Λ : Type u) [CommRing Λ] :
    IsIotaInvolution Λ (RingEquiv.refl Λ) := fun _ ↦ rfl
private theorem isUnit_one_add_X (R : Type u) [CommRing R] :
    IsUnit (1 + PowerSeries.X : PowerSeries R) := by
  simp [PowerSeries.isUnit_iff_constantCoeff]
/-- The formal power series `(1 + X)⁻¹ - 1` in `PowerSeries R` defining `1 + X ↦ (1 + X)⁻¹`. -/
noncomputable def iotaSeriesParam (R : Type u) [CommRing R] : PowerSeries R :=
  Ring.inverse (1 + PowerSeries.X) - 1
/-- Adding `1` to `iotaSeriesParam R` recovers `(1 + X)⁻¹` in `PowerSeries R`. -/
@[scoped simp] theorem one_add_iotaSeriesParam (R : Type u) [CommRing R] :
    1 + iotaSeriesParam R = Ring.inverse (1 + PowerSeries.X) :=
  add_sub_cancel 1 (Ring.inverse (1 + PowerSeries.X))
/-- Multiplicative inverse identity `(1 + X) * (1 + iotaSeriesParam R) = 1` in `PowerSeries R`. -/
theorem one_add_X_mul_iotaSeriesParam (R : Type u) [CommRing R] :
    (1 + PowerSeries.X) * (1 + iotaSeriesParam R) = 1 :=
  (congrArg ((1 + PowerSeries.X) * ·) (one_add_iotaSeriesParam R)).trans
    (Ring.mul_inverse_cancel (1 + PowerSeries.X) (isUnit_one_add_X R))
/-- The substitution series `iotaSeriesParam R` has zero constant coefficient. -/
@[scoped simp] theorem constantCoeff_iotaSeriesParam (R : Type u) [CommRing R] :
    PowerSeries.constantCoeff (iotaSeriesParam R) = 0 := by
  have h := congrArg (PowerSeries.constantCoeff (R := R)) (one_add_X_mul_iotaSeriesParam R)
  simp only [map_mul, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
    add_zero, one_mul] at h
  simpa using congrArg (fun z : R ↦ z - 1) h
/-- Low-degree Taylor coefficients of `iotaSeriesParam R`: linear `-1` and quadratic `1`. -/
theorem coeff_iotaSeriesParam (R : Type u) [CommRing R] :
    PowerSeries.coeff 1 (iotaSeriesParam R) = -1 ∧
      PowerSeries.coeff 2 (iotaSeriesParam R) = 1 := by
  have hmul : (1 + PowerSeries.X) * iotaSeriesParam R = -PowerSeries.X := by
    linear_combination one_add_X_mul_iotaSeriesParam R
  have h1 := congrArg (PowerSeries.coeff (R := R) 1) hmul
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_iotaSeriesParam,
    map_neg, PowerSeries.coeff_one_X, add_zero] at h1
  have h2 := congrArg (PowerSeries.coeff (R := R) 2) hmul
  have hX2 : PowerSeries.coeff 2 (PowerSeries.X : PowerSeries R) = 0 := by
    simp [PowerSeries.coeff_X]
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, h1, map_neg, hX2, neg_zero] at h2
  exact ⟨h1, by linear_combination h2⟩
/-- Constant-term vanishing yields `PowerSeries.HasSubst (iotaSeriesParam R)`. -/
theorem hasSubst_iotaSeriesParam (R : Type u) [CommRing R] :
    PowerSeries.HasSubst (iotaSeriesParam R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_iotaSeriesParam R)
/-- Self-substitution `(iotaSeriesParam R).subst (iotaSeriesParam R) = X` in `PowerSeries R`. -/
@[scoped simp] theorem subst_iotaSeriesParam_self (R : Type u) [CommRing R] :
    PowerSeries.subst (iotaSeriesParam R) (iotaSeriesParam R) =
      (PowerSeries.X : PowerSeries R) := by
  let ha := hasSubst_iotaSeriesParam R
  let σ : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom ha
  have hinv : (1 + iotaSeriesParam R) * (1 + PowerSeries.X) = 1 :=
    (mul_comm _ _).trans (one_add_X_mul_iotaSeriesParam R)
  have hu : IsUnit (1 + iotaSeriesParam R) := isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X, hinv⟩
  have hmul : (1 + iotaSeriesParam R) *
      (1 + PowerSeries.subst (iotaSeriesParam R) (iotaSeriesParam R)) = 1 := by
    have h := congrArg σ (one_add_X_mul_iotaSeriesParam R)
    rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X ha, map_add, map_one] at h
    rwa [PowerSeries.coe_substAlgHom (R := R) (S := R) ha] at h
  exact add_left_cancel (hu.mul_left_cancel (hmul.trans hinv.symm))
/-- Self-composition identity `(substAlgHom ϖ_R) ∘ (substAlgHom ϖ_R) = id` on `PowerSeries R`. -/
theorem substAlgHom_iota_comp (R : Type u) [CommRing R] :
    (PowerSeries.substAlgHom (hasSubst_iotaSeriesParam R)).comp
      (PowerSeries.substAlgHom (hasSubst_iotaSeriesParam R)) = AlgHom.id R (PowerSeries R) := by
  ext f : 1
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have ha := hasSubst_iotaSeriesParam R
  rw [show ⇑(PowerSeries.substAlgHom ha) = PowerSeries.subst (R := R) (S := R) (iotaSeriesParam R)
    from PowerSeries.coe_substAlgHom (R := R) (S := R) ha]
  rw [PowerSeries.subst_comp_subst_apply (R := R) (S := R) ha ha,
    subst_iotaSeriesParam_self, PowerSeries.X_subst]
/-- Concrete Iwasawa ring involution on `PowerSeries R` sending `f(X)` to `f((1 + X)⁻¹ - 1)`. -/
noncomputable def iotaPowerSeries (R : Type u) [CommRing R] : PowerSeries R ≃+* PowerSeries R :=
  (AlgEquiv.ofAlgHom (PowerSeries.substAlgHom (hasSubst_iotaSeriesParam R))
    (PowerSeries.substAlgHom (hasSubst_iotaSeriesParam R))
    (substAlgHom_iota_comp R) (substAlgHom_iota_comp R)).toRingEquiv
private theorem iotaPowerSeries_apply (R : Type u) [CommRing R] (f : PowerSeries R) :
    iotaPowerSeries R f = PowerSeries.subst (iotaSeriesParam R) f :=
  congrFun (PowerSeries.coe_substAlgHom (R := R) (S := R) (hasSubst_iotaSeriesParam R)) f
/-- The power-series automorphism `iotaPowerSeries R` satisfies `IsIotaInvolution`. -/
theorem isIotaInvolution_iotaPowerSeries (R : Type u) [CommRing R] :
    IsIotaInvolution (PowerSeries R) (iotaPowerSeries R) :=
  fun f ↦ (iotaPowerSeries R).symm_apply_apply f
/-- `iotaPowerSeries R` maps `X` to `iotaSeriesParam R`. -/
@[scoped simp] theorem iotaPowerSeries_X (R : Type u) [CommRing R] :
    iotaPowerSeries R PowerSeries.X = iotaSeriesParam R := by
  rw [iotaPowerSeries_apply]
  exact PowerSeries.subst_X (hasSubst_iotaSeriesParam R)
/-- `iotaPowerSeries R` fixes every constant power series `PowerSeries.C r`. -/
@[scoped simp] theorem iotaPowerSeries_C (R : Type u) [CommRing R] (r : R) :
    iotaPowerSeries R (PowerSeries.C r) = PowerSeries.C r := by
  change PowerSeries.substAlgHom (hasSubst_iotaSeriesParam R) (algebraMap R (PowerSeries R) r) =
    PowerSeries.C r
  rw [AlgHom.commutes]
  rfl
/-- Group-like inversion law `(1 + X) ^ k * iotaPowerSeries R ((1 + X) ^ k) = 1` for all `k`. -/
theorem mul_iotaPowerSeries_pow (R : Type u) [CommRing R] (k : ℕ) :
    (1 + PowerSeries.X) * iotaPowerSeries R (1 + PowerSeries.X) = 1 ∧
      (1 + PowerSeries.X) ^ k * iotaPowerSeries R ((1 + PowerSeries.X) ^ k) = 1 := by
  have h1 : (1 + PowerSeries.X) * iotaPowerSeries R (1 + PowerSeries.X) = 1 := by
    rw [map_add, map_one, iotaPowerSeries_X, one_add_iotaSeriesParam]
    exact Ring.mul_inverse_cancel (1 + PowerSeries.X) (isUnit_one_add_X R)
  refine ⟨h1, ?_⟩
  rw [map_pow, ← mul_pow, h1, one_pow]
/-- `iotaPowerSeries R` preserves the constant term (`X = 0` specialization) of every series. -/
@[scoped simp] theorem constantCoeff_iotaPowerSeries (R : Type u) [CommRing R] (f : PowerSeries R) :
    PowerSeries.constantCoeff (iotaPowerSeries R f) = PowerSeries.constantCoeff f := by
  rw [iotaPowerSeries_apply]
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := R) (S := R)
    (constantCoeff_iotaSeriesParam R) f
/-- Concrete mod-`p^nu` Iwasawa power-series involution on `PowerSeries (ZMod (p ^ nu))`. -/
noncomputable def iotaModSeries (p nu : ℕ) :
    PowerSeries (ZMod (p ^ nu)) ≃+* PowerSeries (ZMod (p ^ nu)) := iotaPowerSeries (ZMod (p ^ nu))
/-- The mod-`p^nu` power-series involution `iotaModSeries p nu` satisfies `IsIotaInvolution`. -/
theorem isIotaInvolution_iotaModSeries (p nu : ℕ) :
    IsIotaInvolution (PowerSeries (ZMod (p ^ nu))) (iotaModSeries p nu) :=
  isIotaInvolution_iotaPowerSeries (ZMod (p ^ nu))
/-- Concrete `p`-adic Iwasawa power-series involution on `PowerSeries (PadicInt p)`. -/
noncomputable def iotaPadicSeries (p : ℕ) [Fact (Nat.Prime p)] :
    PowerSeries (PadicInt p) ≃+* PowerSeries (PadicInt p) := iotaPowerSeries (PadicInt p)
/-- The `p`-adic power-series involution `iotaPadicSeries p` satisfies `IsIotaInvolution`. -/
theorem isIotaInvolution_iotaPadicSeries (p : ℕ) [Fact (Nat.Prime p)] :
    IsIotaInvolution (PowerSeries (PadicInt p)) (iotaPadicSeries p) :=
  isIotaInvolution_iotaPowerSeries (PadicInt p)
/-- Concrete group-algebra Iwasawa involution on `MonoidAlgebra R G` sending `g` to `g⁻¹`. -/
noncomputable def iotaGroupAlgebra (R G : Type u) [CommRing R] [CommGroup G] :
    MonoidAlgebra R G ≃+* MonoidAlgebra R G :=
  (MonoidAlgebra.domCongr R R (MulEquiv.inv G)).toRingEquiv
/-- On a single group element, `iotaGroupAlgebra R G` maps `single g r` to `single g⁻¹ r`. -/
@[scoped simp]
theorem iotaGroupAlgebra_single (R G : Type u) [CommRing R] [CommGroup G] (g : G) (r : R) :
    iotaGroupAlgebra R G (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  change MonoidAlgebra.domCongr R R (MulEquiv.inv G) (MonoidAlgebra.single g r) =
    MonoidAlgebra.single g⁻¹ r
  simp
/-- The group-algebra antipode `iotaGroupAlgebra R G` satisfies `IsIotaInvolution`. -/
theorem isIotaInvolution_iotaGroupAlgebra (R G : Type u) [CommRing R] [CommGroup G] :
    IsIotaInvolution (MonoidAlgebra R G) (iotaGroupAlgebra R G) :=
  fun x ↦ (iotaGroupAlgebra R G).symm_apply_apply x
/-- The `ι`-twisted linear dual `Hom_Λ(M, Λ)^ι` of a `Λ`-module `M`. -/
structure IotaDual (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M] (ι : Λ ≃+* Λ) where
  /-- The underlying `Λ`-linear functional `M →ₗ[Λ] Λ`. -/
  hom : M →ₗ[Λ] Λ
/-- Extensionality for `IotaDual`: two twisted functionals coincide when their maps agree. -/
theorem iotaDual_ext (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) {φ ψ : IotaDual Λ M ι} (h : ∀ x : M, φ.hom x = ψ.hom x) : φ = ψ := by
  cases φ
  cases ψ
  exact congrArg IotaDual.mk (LinearMap.ext h)
/-- Scoped additive commutative group structure on `IotaDual Λ M ι`. -/
scoped instance instTateAdd (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) : AddCommGroup (IotaDual Λ M ι) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.hom + ψ.hom⟩
  neg φ := ⟨-φ.hom⟩
  sub φ ψ := ⟨φ.hom - ψ.hom⟩
  nsmul n φ := ⟨n • φ.hom⟩
  zsmul n φ := ⟨n • φ.hom⟩
  add_assoc _ _ _ := iotaDual_ext Λ M ι fun _ ↦ add_assoc _ _ _
  zero_add _ := iotaDual_ext Λ M ι fun _ ↦ zero_add _
  add_zero _ := iotaDual_ext Λ M ι fun _ ↦ add_zero _
  nsmul_zero φ := iotaDual_ext Λ M ι fun x ↦ zero_nsmul (φ.hom x)
  nsmul_succ n φ := iotaDual_ext Λ M ι fun x ↦ succ_nsmul (φ.hom x) n
  sub_eq_add_neg _ _ := iotaDual_ext Λ M ι fun _ ↦ sub_eq_add_neg _ _
  zsmul_zero' φ := iotaDual_ext Λ M ι fun x ↦ zero_zsmul (φ.hom x)
  zsmul_succ' n φ := iotaDual_ext Λ M ι fun x ↦ SubNegMonoid.zsmul_succ' n (φ.hom x)
  zsmul_neg' n φ := iotaDual_ext Λ M ι fun x ↦ SubNegMonoid.zsmul_neg' n (φ.hom x)
  neg_add_cancel _ := iotaDual_ext Λ M ι fun _ ↦ neg_add_cancel _
  add_comm _ _ := iotaDual_ext Λ M ι fun _ ↦ add_comm _ _
/-- Scoped `ι`-twisted `Λ`-module structure `(a • φ)(x) = ι(a) * φ(x)` on `IotaDual Λ M ι`. -/
scoped instance instTateMod (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) : Module Λ (IotaDual Λ M ι) where
  smul a φ := ⟨ι a • φ.hom⟩
  one_smul φ := iotaDual_ext Λ M ι fun x ↦ (congrArg (· * φ.hom x) (map_one ι)).trans (one_mul _)
  mul_smul a b φ := iotaDual_ext Λ M ι fun x ↦
    (congrArg (· * φ.hom x) (map_mul ι a b)).trans (mul_assoc _ _ _)
  smul_zero a := iotaDual_ext Λ M ι fun _ ↦ mul_zero (ι a)
  smul_add a φ ψ := iotaDual_ext Λ M ι fun x ↦ mul_add (ι a) (φ.hom x) (ψ.hom x)
  add_smul a b φ := iotaDual_ext Λ M ι fun x ↦
    (congrArg (· * φ.hom x) (map_add ι a b)).trans (add_mul _ _ _)
  zero_smul φ := iotaDual_ext Λ M ι fun x ↦
    (congrArg (· * φ.hom x) (map_zero ι)).trans (zero_mul _)
/-- Evaluating a sum in `IotaDual Λ M ι` adds the point values. -/
@[scoped simp] theorem iotaDual_add_apply (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (φ ψ : IotaDual Λ M ι) (x : M) : (φ + ψ).hom x = φ.hom x + ψ.hom x := rfl
/-- Evaluating `a • φ` in `IotaDual Λ M ι` multiplies `φ.hom x` by `ι a`. -/
@[scoped simp] theorem iotaDual_smul_apply (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (a : Λ) (φ : IotaDual Λ M ι) (x : M) : (a • φ).hom x = ι a * φ.hom x := rfl
/-- Predicate asserting that every element of `T` is annihilated by some regular element of `Λ`. -/
def IotaRegTorsion (Λ T : Type u) [CommRing Λ] [AddCommGroup T] [Module Λ T] : Prop :=
  ∀ t : T, ∃ r : Λ, IsRegular r ∧ r • t = 0
/-- Every `Λ`-linear functional on a regular-element torsion module vanishes, so `IotaDual` is a
subsingleton. -/
theorem iotaDual_subsingleton_of_torsion (Λ T : Type u) [CommRing Λ] [AddCommGroup T] [Module Λ T]
    (ι : Λ ≃+* Λ) (hT : IotaRegTorsion Λ T) :
    (∀ φ : T →ₗ[Λ] Λ, φ = 0) ∧ Subsingleton (IotaDual Λ T ι) := by
  have hzero : ∀ φ : T →ₗ[Λ] Λ, φ = 0 := fun φ ↦ by
    ext t
    obtain ⟨r, hr, hrt⟩ := hT t
    have hmul : r * φ t = r * (0 : Λ) := by
      rw [mul_zero, ← smul_eq_mul, ← φ.map_smul, hrt, φ.map_zero]
    exact hr.left hmul
  refine ⟨hzero, ⟨fun φ ψ ↦ iotaDual_ext Λ T ι fun t ↦ ?_⟩⟩
  rw [hzero φ.hom, hzero ψ.hom]
/-- Canonical `Λ`-linear double-dual evaluation `M →ₗ[Λ] IotaDual Λ (IotaDual Λ M ι) ι` sending
`x` to `φ ↦ ι(φ(x))` whenever `ι` is an involution. -/
def reflexiveEvalMap (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι) : M →ₗ[Λ] IotaDual Λ (IotaDual Λ M ι) ι where
  toFun x := { hom :=
    { toFun := fun φ ↦ ι (φ.hom x)
      map_add' := fun φ ψ ↦ map_add ι (φ.hom x) (ψ.hom x)
      map_smul' := fun a φ ↦
        (map_mul ι (ι a) (φ.hom x)).trans (congrArg (· * ι (φ.hom x)) (hι a)) } }
  map_add' x y := iotaDual_ext Λ (IotaDual Λ M ι) ι fun φ ↦
    (congrArg ι (φ.hom.map_add x y)).trans (map_add ι (φ.hom x) (φ.hom y))
  map_smul' b x := iotaDual_ext Λ (IotaDual Λ M ι) ι fun φ ↦
    (congrArg ι (φ.hom.map_smul b x)).trans (map_mul ι b (φ.hom x))
/-- Pointwise formula `(reflexiveEvalMap Λ M ι hι x).hom φ = ι (φ.hom x)`. -/
@[scoped simp]
theorem reflexiveEvalMap_apply (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι) (x : M) (φ : IotaDual Λ M ι) :
    (reflexiveEvalMap Λ M ι hι x).hom φ = ι (φ.hom x) := rfl
/-- Left-inverse basis expansion for `iotaCoordEquiv` on `IotaDual Λ (Fin d → Λ) ι`. -/
theorem iotaCoord_left_inv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (d : ℕ) (φ : IotaDual Λ (Fin d → Λ) ι) :
    (⟨∑ i : Fin d, ι (ι (φ.hom (Pi.single i 1))) • LinearMap.proj i⟩ :
      IotaDual Λ (Fin d → Λ) ι) = φ :=
  iotaDual_ext Λ (Fin d → Λ) ι fun w ↦ by
    have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : Λ) := funext fun j ↦ by simp [Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      hι, mul_comm]
/-- Right-inverse coordinate extraction for `iotaCoordEquiv` on `Fin d → Λ`. -/
theorem iotaCoord_right_inv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (d : ℕ) (v : Fin d → Λ) :
    (fun i : Fin d ↦ ι ((∑ k : Fin d,
      ι (v k) • LinearMap.proj (R := Λ) (φ := fun _ : Fin d ↦ Λ) k) (Pi.single i 1))) = v := by
  ext j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, mul_zero])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp [hι (v j)]
/-- Coordinate `Λ`-linear equivalence `IotaDual Λ (Fin d → Λ) ι ≃ₗ[Λ] (Fin d → Λ)`. -/
def iotaCoordEquiv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι) (d : ℕ) :
    IotaDual Λ (Fin d → Λ) ι ≃ₗ[Λ] (Fin d → Λ) where
  toFun φ i := ι (φ.hom (Pi.single i 1))
  invFun v := ⟨∑ i : Fin d, ι (v i) • LinearMap.proj i⟩
  left_inv := iotaCoord_left_inv Λ ι hι d
  right_inv := iotaCoord_right_inv Λ ι hι d
  map_add' φ ψ := funext fun i ↦ map_add ι (φ.hom (Pi.single i 1)) (ψ.hom (Pi.single i 1))
  map_smul' a φ := funext fun i ↦ (map_mul ι (ι a) (φ.hom (Pi.single i 1))).trans
    (congrArg (· * ι (φ.hom (Pi.single i 1))) (hι a))
/-- Evaluating `iotaCoordEquiv` at coordinate `i` yields `ι (φ.hom (Pi.single i 1))`. -/
@[scoped simp]
theorem iotaCoordEquiv_apply (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι)
    (d : ℕ) (φ : IotaDual Λ (Fin d → Λ) ι) (i : Fin d) :
    iotaCoordEquiv Λ ι hι d φ i = ι (φ.hom (Pi.single i 1)) := rfl
private theorem iotaDual_sum_proj (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (d : ℕ) (φ : IotaDual Λ (Fin d → Λ) ι) :
    φ = ∑ i : Fin d, ι (φ.hom (Pi.single i 1)) • ({ hom := LinearMap.proj i } :
      IotaDual Λ (Fin d → Λ) ι) := by
  refine iotaDual_ext Λ (Fin d → Λ) ι fun w ↦ ?_
  have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : Λ) := funext fun j ↦ by simp [Pi.single_apply]
  conv_lhs => rw [hw]
  let ev : IotaDual Λ (Fin d → Λ) ι →+ Λ := ⟨⟨fun ψ ↦ ψ.hom w, rfl⟩, fun _ _ ↦ rfl⟩
  change φ.hom _ = ev (∑ i : Fin d, ι (φ.hom (Pi.single i 1)) • { hom := LinearMap.proj i })
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change φ.hom (w i • Pi.single i 1) =
    (ι (φ.hom (Pi.single i 1)) • ({ hom := LinearMap.proj i } : IotaDual Λ (Fin d → Λ) ι)).hom w
  rw [iotaDual_smul_apply, LinearMap.proj_apply, LinearMap.map_smul, smul_eq_mul, hι, mul_comm]
/-- Right-inverse double-dual reconstruction on `Fin d → Λ`. -/
theorem reflexiveFree_right_inv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (d : ℕ) (Ψ : IotaDual Λ (IotaDual Λ (Fin d → Λ) ι) ι) :
    reflexiveEvalMap Λ (Fin d → Λ) ι hι (fun i : Fin d ↦ ι (Ψ.hom { hom := LinearMap.proj i })) =
      Ψ :=
  iotaDual_ext Λ (IotaDual Λ (Fin d → Λ) ι) ι fun φ ↦ by
    simp only [reflexiveEvalMap_apply]
    conv_rhs => rw [iotaDual_sum_proj Λ ι hι d φ]
    have hv : (fun i : Fin d ↦ ι (Ψ.hom { hom := LinearMap.proj i })) =
        ∑ i : Fin d, ι (Ψ.hom { hom := LinearMap.proj i }) • Pi.single i (1 : Λ) :=
      funext fun j ↦ by simp [Pi.single_apply]
    rw [map_sum, hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul, hι, mul_comm]
/-- Reflexivity isomorphism on every finite-rank free `Λ`-module `Fin d → Λ`. -/
def reflexiveFreeEquiv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι)
    (d : ℕ) : (Fin d → Λ) ≃ₗ[Λ] IotaDual Λ (IotaDual Λ (Fin d → Λ) ι) ι where
  toLinearMap := reflexiveEvalMap Λ (Fin d → Λ) ι hι
  invFun Ψ i := ι (Ψ.hom { hom := LinearMap.proj i })
  left_inv v := funext fun i ↦ hι (v i)
  right_inv := reflexiveFree_right_inv Λ ι hι d
/-- Applying `reflexiveFreeEquiv` agrees with `reflexiveEvalMap` on `Fin d → Λ`. -/
@[scoped simp] theorem reflexiveFreeEquiv_apply (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (d : ℕ) (v : Fin d → Λ) :
    reflexiveFreeEquiv Λ ι hι d v = reflexiveEvalMap Λ (Fin d → Λ) ι hι v := rfl
/-- Functorial `ι`-twisted dual equivalence induced by `e : M ≃ₗ[Λ] M'`. -/
def iotaDualCongr (Λ M M' : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    [AddCommGroup M'] [Module Λ M'] (ι : Λ ≃+* Λ) (e : M ≃ₗ[Λ] M') :
    IotaDual Λ M' ι ≃ₗ[Λ] IotaDual Λ M ι where
  toFun φ := ⟨φ.hom.comp e.toLinearMap⟩
  invFun ψ := ⟨ψ.hom.comp e.symm.toLinearMap⟩
  left_inv φ := iotaDual_ext Λ M' ι fun y ↦ congrArg φ.hom (e.apply_symm_apply y)
  right_inv ψ := iotaDual_ext Λ M ι fun x ↦ congrArg ψ.hom (e.symm_apply_apply x)
  map_add' _ _ := iotaDual_ext Λ M ι fun _ ↦ rfl
  map_smul' _ _ := iotaDual_ext Λ M ι fun _ ↦ rfl
/-- Pointwise evaluation of `iotaDualCongr` pulls functionals back along `e`. -/
@[scoped simp]
theorem iotaDualCongr_apply (Λ M M' : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    [AddCommGroup M'] [Module Λ M'] (ι : Λ ≃+* Λ) (e : M ≃ₗ[Λ] M') (φ : IotaDual Λ M' ι) (x : M) :
    (iotaDualCongr Λ M M' ι e φ).hom x = φ.hom (e x) := rfl
/-- Reflexivity isomorphism for any `Λ`-module `M` equipped with `e : M ≃ₗ[Λ] (Fin d → Λ)`. -/
def reflexiveModuleEquiv (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι) (d : ℕ) (e : M ≃ₗ[Λ] (Fin d → Λ)) :
    M ≃ₗ[Λ] IotaDual Λ (IotaDual Λ M ι) ι :=
  (e.trans (reflexiveFreeEquiv Λ ι hι d)).trans
    (iotaDualCongr Λ (IotaDual Λ M ι) (IotaDual Λ (Fin d → Λ) ι) ι
      (iotaDualCongr Λ M (Fin d → Λ) ι e).symm)
/-- Agreement of `reflexiveModuleEquiv` with `reflexiveEvalMap` and bijectivity on free modules. -/
theorem reflexiveModuleEquiv_bijective (Λ M : Type u) [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι) (d : ℕ) (e : M ≃ₗ[Λ] (Fin d → Λ)) :
    (∀ x : M, reflexiveModuleEquiv Λ M ι hι d e x = reflexiveEvalMap Λ M ι hι x) ∧
      Function.Bijective (reflexiveEvalMap Λ M ι hι) := by
  have heq : ∀ x : M, reflexiveModuleEquiv Λ M ι hι d e x = reflexiveEvalMap Λ M ι hι x := by
    intro x
    refine iotaDual_ext Λ (IotaDual Λ M ι) ι fun φ ↦ ?_
    change ι (φ.hom (e.symm (e x))) = ι (φ.hom x)
    rw [e.symm_apply_apply]
  have hfun : (reflexiveEvalMap Λ M ι hι : M → IotaDual Λ (IotaDual Λ M ι) ι) =
      reflexiveModuleEquiv Λ M ι hι d e := funext fun x ↦ (heq x).symm
  refine ⟨heq, ?_⟩
  rw [hfun]
  exact (reflexiveModuleEquiv Λ M ι hι d e).bijective
/-! ### 2. Perrin-Riou-Colmez Local Iwasawa Decomposition and Nakayama Filtration Descent -/
/-- Cyclotomic invariant submodule `H⁰(ℚ_p(μ_{p^∞}), T)` of `Fin d → R` under `galAct`. -/
def iwasawaInvSubmodule (R : Type u) [CommRing R] (d : ℕ) (I : Type)
    (galAct : I → ((Fin d → R) →ₗ[R] (Fin d → R))) : Submodule R (Fin d → R) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk { t : Fin d → R | ∀ i : I, galAct i t = t }
    fun {a b} (ha : ∀ i, galAct i a = a) (hb : ∀ i, galAct i b = b) i ↦
      ((galAct i).map_add a b).trans (congrArg₂ (· + ·) (ha i) (hb i)))
    fun i ↦ map_zero (galAct i))
    fun c {a} (ha : ∀ i, galAct i a = a) i ↦
      ((galAct i).map_smul c a).trans (congrArg (c • ·) (ha i))
/-- Membership in `iwasawaInvSubmodule`: `t` is invariant iff `galAct i t = t` for every `i`. -/
@[scoped simp] theorem mem_iwasawaInvSubmodule_iff (R : Type u) [CommRing R] (d : ℕ) (I : Type)
    (galAct : I → ((Fin d → R) →ₗ[R] (Fin d → R))) (t : Fin d → R) :
    t ∈ iwasawaInvSubmodule R d I galAct ↔ ∀ i : I, galAct i t = t := Iff.rfl
/-- Mod-`p` matrix reduction from `ZMod (p ^ nu)` to `ZMod p` when `1 ≤ nu`. -/
def modLatRed (p nu d : ℕ) (hnu : 1 ≤ nu)
    (A : Matrix (Fin d) (Fin d) (ZMod (p ^ nu))) : Matrix (Fin d) (Fin d) (ZMod p) :=
  A.map (ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hnu)) (ZMod p))
/-- Entrywise formula for `modLatRed`. -/
@[scoped simp] theorem modLatRed_apply (p nu d : ℕ) (hnu : 1 ≤ nu)
    (A : Matrix (Fin d) (Fin d) (ZMod (p ^ nu))) (i j : Fin d) : modLatRed p nu d hnu A i j =
      ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hnu)) (ZMod p) (A i j) := rfl
/-- Residual cyclotomic invariant vanishing `H⁰(ℚ_p(μ_{p^∞}), T / p) = 0` over `ZMod (p ^ nu)`. -/
def IwasawaResZero (p nu d : ℕ) (hnu : 1 ≤ nu) (I : Type)
    (A : I → Matrix (Fin d) (Fin d) (ZMod (p ^ nu))) : Prop :=
  ∀ v : Fin d → ZMod p, (∀ i : I, Matrix.mulVecLin (modLatRed p nu d hnu (A i)) v = v) → v = 0
/-- Mod-`p` matrix reduction from `PadicInt p` to `ZMod p` via `PadicInt.toZMod`. -/
noncomputable def iwasawaPadicRed (p d : ℕ) [Fact (Nat.Prime p)]
    (A : Matrix (Fin d) (Fin d) (PadicInt p)) : Matrix (Fin d) (Fin d) (ZMod p) :=
  A.map (PadicInt.toZMod (p := p))
/-- Entrywise formula for `iwasawaPadicRed`. -/
@[scoped simp] theorem iwasawaPadicRed_apply (p d : ℕ) [Fact (Nat.Prime p)]
    (A : Matrix (Fin d) (Fin d) (PadicInt p)) (i j : Fin d) :
    iwasawaPadicRed p d A i j = PadicInt.toZMod (A i j) := rfl
/-- Residual cyclotomic invariant vanishing `H⁰(ℚ_p(μ_{p^∞}), T / p) = 0` over `PadicInt p`. -/
def IwasawaPadicZero (p d : ℕ) [Fact (Nat.Prime p)] (I : Type)
    (A : I → Matrix (Fin d) (Fin d) (PadicInt p)) : Prop :=
  ∀ v : Fin d → ZMod p, (∀ i : I, Matrix.mulVecLin (iwasawaPadicRed p d (A i)) v = v) → v = 0
private theorem zmod_cast_of_pow (p nu k : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu) (hk : k < nu)
    (x : ZMod (p ^ nu)) (hx : (p : ZMod (p ^ nu)) ^ k * x = 0) :
    ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hnu)) (ZMod p) x = 0 := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hnez : NeZero (p ^ nu) := ⟨Nat.ne_of_gt (pow_pos hp_pos nu)⟩
  have hx_cast : x = (x.val : ZMod (p ^ nu)) := (@ZMod.natCast_zmod_val (p ^ nu) hnez x).symm
  have hdvd_full : p ^ nu ∣ p ^ k * x.val := by
    refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
    push_cast
    rwa [← hx_cast]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, nu = k + (m + 1) := Nat.exists_eq_add_of_lt hk
  have hdvd_sum : p ^ (k + (m + 1)) ∣ p ^ k * x.val := hm ▸ hdvd_full
  rw [pow_add] at hdvd_sum
  have hdvd_p : p ∣ x.val := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero m))
    ((Nat.mul_dvd_mul_iff_left (pow_pos hp_pos k)).mp hdvd_sum)
  rw [hx_cast, map_natCast]
  exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd_p
private theorem exists_mul_p_cast (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (x : ZMod (p ^ nu))
    (hx : ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hnu)) (ZMod p) x = 0) :
    ∃ y : ZMod (p ^ nu), x = (p : ZMod (p ^ nu)) * y := by
  have hnez : NeZero (p ^ nu) := ⟨Nat.ne_of_gt (pow_pos (Fact.out : Nat.Prime p).pos nu)⟩
  have hx_cast : x = (x.val : ZMod (p ^ nu)) := (@ZMod.natCast_zmod_val (p ^ nu) hnez x).symm
  have hx_mod : (x.val : ZMod p) = 0 := by rwa [hx_cast, map_natCast] at hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hx_mod
  refine ⟨(q : ZMod (p ^ nu)), ?_⟩
  rw [hx_cast, hq, Nat.cast_mul]
private theorem map_mulVec_hom {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (M : Matrix (Fin d) (Fin d) R) (u : Fin d → R) (j : Fin d) :
    f (Matrix.mulVecLin M u j) = Matrix.mulVecLin (M.map f) (fun l ↦ f (u l)) j := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
/-- **Nakayama mod-`p^nu` descent**: `IwasawaResZero` forces `iwasawaInvSubmodule = ⊥`. -/
theorem iwasawaInv_bot_of_resZero (p nu d : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (I : Type) (A : I → Matrix (Fin d) (Fin d) (ZMod (p ^ nu)))
    (hres : IwasawaResZero p nu d hnu I A) :
    iwasawaInvSubmodule (ZMod (p ^ nu)) d I (fun i ↦ Matrix.mulVecLin (A i)) = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  rw [mem_iwasawaInvSubmodule_iff] at ht
  have hfilt : ∀ k : ℕ, k ≤ nu → ∃ u : Fin d → ZMod (p ^ nu), t = (p : ZMod (p ^ nu)) ^ k • u := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨t, by simp⟩
    | succ k ih =>
      intro hk_succ
      have hk_lt : k < nu := Nat.lt_of_succ_le hk_succ
      obtain ⟨u, hu⟩ := ih (Nat.le_of_lt hk_lt)
      let π := ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hnu)) (ZMod p)
      have hbar_fix : ∀ i : I,
          Matrix.mulVecLin (modLatRed p nu d hnu (A i)) (fun j ↦ π (u j)) = (fun j ↦ π (u j)) := by
        intro i
        ext j
        dsimp only [modLatRed]
        rw [← map_mulVec_hom π (A i) u j]
        have hpk_diff : (p : ZMod (p ^ nu)) ^ k * (Matrix.mulVecLin (A i) u j - u j) = 0 := by
          have hti := congrFun (ht i) j
          rw [hu, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at hti
          linear_combination hti
        exact sub_eq_zero.mp ((map_sub π _ _).symm.trans
          (zmod_cast_of_pow p nu k hnu hk_lt _ hpk_diff))
      have hbar0 : (fun j ↦ π (u j)) = 0 := hres (fun j ↦ π (u j)) hbar_fix
      choose w hw using fun j : Fin d ↦ exists_mul_p_cast p nu hnu (u j) (congrFun hbar0 j)
      refine ⟨w, funext fun j ↦ ?_⟩
      rw [hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw j, pow_succ, mul_assoc]
  obtain ⟨u, hu⟩ := hfilt nu (le_refl nu)
  have hpnu_zero : ((p : ZMod (p ^ nu)) ^ nu) = 0 := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_self (p ^ nu))
  rw [hu, hpnu_zero, zero_smul]
private theorem padic_dvd_toZMod (p : ℕ) [Fact (Nat.Prime p)] (x : PadicInt p)
    (hx : PadicInt.toZMod x = 0) : ∃ y : PadicInt p, x = (p : PadicInt p) * y := by
  have hspec := PadicInt.toZMod_spec (p := p) x
  rw [hx, ZMod.cast_zero, sub_zero, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hspec
  exact hspec
private theorem padic_zero_of_pow (p : ℕ) [Fact (Nat.Prime p)] (x : PadicInt p)
    (h : ∀ k : ℕ, ∃ y : PadicInt p, x = (p : PadicInt p) ^ k * y) : x = 0 := by
  by_contra hx
  obtain ⟨y, hy⟩ := h (x.valuation + 1)
  have hnorm : ‖x‖ ≤ (p : ℝ) ^ (- ((x.valuation + 1 : ℕ) : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow x _).mpr (Ideal.mem_span_singleton.mpr ⟨y, hy⟩)
  exact Nat.not_succ_le_self x.valuation
    ((PadicInt.norm_le_pow_iff_le_valuation x hx (x.valuation + 1)).mp hnorm)
/-- **Nakayama `p`-adic descent**: `IwasawaPadicZero` forces `iwasawaInvSubmodule = ⊥`. -/
theorem iwasawaInv_bot_of_padicZero (p d : ℕ) [Fact (Nat.Prime p)] (I : Type)
    (A : I → Matrix (Fin d) (Fin d) (PadicInt p)) (hres : IwasawaPadicZero p d I A) :
    iwasawaInvSubmodule (PadicInt p) d I (fun i ↦ Matrix.mulVecLin (A i)) = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  rw [mem_iwasawaInvSubmodule_iff] at ht
  have hp_ne : (p : PadicInt p) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hfilt : ∀ k : ℕ, ∃ u : Fin d → PadicInt p,
      (t = (p : PadicInt p) ^ k • u) ∧ (∀ i : I, Matrix.mulVecLin (A i) u = u) := by
    intro k
    induction k with
    | zero => exact ⟨t, by simp, ht⟩
    | succ k ih =>
      obtain ⟨u, hu, hu_fix⟩ := ih
      let π : PadicInt p →+* ZMod p := PadicInt.toZMod (p := p)
      have hbar_fix : ∀ i : I,
          Matrix.mulVecLin (iwasawaPadicRed p d (A i)) (fun j ↦ π (u j)) = (fun j ↦ π (u j)) :=
        fun i ↦ funext fun j ↦ (map_mulVec_hom π (A i) u j).symm.trans (congrArg π
          (congrFun (hu_fix i) j))
      have hbar0 : (fun j ↦ π (u j)) = 0 := hres (fun j ↦ π (u j)) hbar_fix
      choose w hw using fun j : Fin d ↦ padic_dvd_toZMod p (u j) (congrFun hbar0 j)
      have huw : u = (p : PadicInt p) • w := funext fun j ↦ hw j
      have hw_fix : ∀ i : I, Matrix.mulVecLin (A i) w = w := fun i ↦ funext fun j ↦ by
        have hui := congrFun (hu_fix i) j
        rw [huw, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at hui
        exact mul_left_cancel₀ hp_ne hui
      refine ⟨w, funext fun j ↦ ?_, hw_fix⟩
      rw [hu, huw, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, pow_succ, mul_assoc]
  exact funext fun j ↦ padic_zero_of_pow p (t j) fun k ↦ ⟨(hfilt k).choose j,
    congrFun (hfilt k).choose_spec.1 j⟩
/-- Perrin-Riou-Colmez local Iwasawa decomposition of a rank-`d` Galois lattice over `R`. -/
structure ModLatDecomp (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) where
  /-- Two topological Galois matrices acting on the rank-`d` lattice `Fin d → R`. -/
  galMat : Fin 2 → Matrix (Fin d) (Fin d) R
  /-- Additive equivalence identifying `N` with `T^{G_{ℚ_p, ∞}}`. -/
  invEquiv : N ≃+ iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (galMat i))
  /-- Perrin-Riou-Colmez decomposition `H¹_Iw(ℚ_p, T) ≃ₗ[Λ] T^{G_{ℚ_p, ∞}} × (Fin d → Λ)`. -/
  cohomEquiv : H ≃ₗ[Λ] N × (Fin d → Λ)
/-- Projection `H →ₗ[Λ] N` onto the cyclotomic invariant torsion summand of `ModLatDecomp`. -/
def iwasawaTorsionProj (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d) : H →ₗ[Λ] N :=
  (LinearMap.fst Λ N (Fin d → Λ)).comp D.cohomEquiv.toLinearMap
/-- Projection `H →ₗ[Λ] (Fin d → Λ)` onto the rank-`d` free Perrin-Riou summand. -/
def iwasawaFreeProj (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d) :
    H →ₗ[Λ] (Fin d → Λ) := (LinearMap.snd Λ N (Fin d → Λ)).comp D.cohomEquiv.toLinearMap
/-- Embedding `N →ₗ[Λ] H` of the cyclotomic invariant torsion summand into `H`. -/
def iwasawaTorsionInjl (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d) : N →ₗ[Λ] H :=
  D.cohomEquiv.symm.toLinearMap.comp (LinearMap.inl Λ N (Fin d → Λ))
/-- Splitting identity recovering `x : H` from `iwasawaTorsionProj` and `iwasawaFreeProj`. -/
@[scoped simp]
theorem modLatDecomp_reconstruct (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d) (x : H) :
    D.cohomEquiv.symm (iwasawaTorsionProj Λ H N R d D x, iwasawaFreeProj Λ H N R d D x) = x := by
  change D.cohomEquiv.symm ((D.cohomEquiv x).1, (D.cohomEquiv x).2) = x
  rw [Prod.mk.eta, D.cohomEquiv.symm_apply_apply]
/-- Canonical additive equivalence identifying any subsingleton `N` with a `⊥` invariant lattice. -/
def iwasawaBotAdd (N R : Type u) [AddCommGroup N] [Subsingleton N] [CommRing R] (d : ℕ)
    (A : Fin 2 → Matrix (Fin d) (Fin d) R)
    (hbot : iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (A i)) = ⊥) :
    N ≃+ iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (A i)) where
  toFun _ := 0
  invFun _ := 0
  left_inv x := Subsingleton.elim 0 x
  right_inv y := Subtype.ext ((Submodule.mem_bot R).mp (hbot ▸ y.2)).symm
  map_add' _ _ := (add_zero 0).symm
/-- Evaluating `iwasawaBotAdd` sends every element to `0`. -/
theorem iwasawaBotAdd_apply (N R : Type u) [AddCommGroup N] [Subsingleton N] [CommRing R] (d : ℕ)
    (A : Fin 2 → Matrix (Fin d) (Fin d) R)
    (hbot : iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (A i)) = ⊥) (x : N) :
    iwasawaBotAdd N R d A hbot x = 0 := Subtype.ext rfl
/-- Left-inverse reconstruction when `iwasawaInvSubmodule` equals `⊥`. -/
theorem iwasawaBotEquiv_left_inv {Λ H N R : Type u} [CommRing Λ] [AddCommGroup H]
    [Module Λ H] [AddCommGroup N] [Module Λ N] [CommRing R] {d : ℕ} (D : ModLatDecomp Λ H N R d)
    (hbot : iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (D.galMat i)) = ⊥) (x : H) :
    D.cohomEquiv.symm (0, iwasawaFreeProj Λ H N R d D x) = x := by
  have hn0 : (D.cohomEquiv x).1 = 0 := D.invEquiv.injective
    ((D.invEquiv.map_zero).symm ▸ Subtype.ext ((Submodule.mem_bot R).mp
      (hbot ▸ (D.invEquiv (D.cohomEquiv x).1).2)))
  change D.cohomEquiv.symm (0, (D.cohomEquiv x).2) = x
  rw [← hn0, Prod.mk.eta, D.cohomEquiv.symm_apply_apply]
/-- When `iwasawaInvSubmodule` is `⊥`, `iwasawaFreeProj` upgrades to `H ≃ₗ[Λ] (Fin d → Λ)`. -/
def iwasawaBotEquiv (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d)
    (hbot : iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (D.galMat i)) = ⊥) :
    H ≃ₗ[Λ] (Fin d → Λ) where
  toLinearMap := iwasawaFreeProj Λ H N R d D
  invFun v := D.cohomEquiv.symm (0, v)
  left_inv := iwasawaBotEquiv_left_inv D hbot
  right_inv v := congrArg Prod.snd (D.cohomEquiv.apply_symm_apply (0, v))
/-- Applying `iwasawaBotEquiv` evaluates `iwasawaFreeProj`. -/
@[scoped simp]
theorem iwasawaBotEquiv_apply (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (d : ℕ) (D : ModLatDecomp Λ H N R d)
    (hbot : iwasawaInvSubmodule R d (Fin 2) (fun i ↦ Matrix.mulVecLin (D.galMat i)) = ⊥) (x : H) :
    iwasawaBotEquiv Λ H N R d D hbot x = iwasawaFreeProj Λ H N R d D x := rfl
/-! ### 3. Rank-2 Freeness Theorem for Two-Dimensional Modular Lattices -/
/-- Explicit `Λ`-linear isomorphism `H¹_Iw(ℚ_p, T_f) ≃ₗ[Λ] (Fin 2 → Λ)` for mod-`p^nu` lattices. -/
def modLatEquiv (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H] [AddCommGroup N]
    [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (D : ModLatDecomp Λ H N (ZMod (p ^ nu)) 2) (hres : IwasawaResZero p nu 2 hnu (Fin 2) D.galMat) :
    H ≃ₗ[Λ] (Fin 2 → Λ) :=
  iwasawaBotEquiv Λ H N (ZMod (p ^ nu)) 2 D
    (iwasawaInv_bot_of_resZero p nu 2 hnu (Fin 2) D.galMat hres)
/-- Pointwise evaluation of `modLatEquiv` equals `iwasawaFreeProj`. -/
@[scoped simp] theorem modLatEquiv_apply (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (D : ModLatDecomp Λ H N (ZMod (p ^ nu)) 2)
    (hres : IwasawaResZero p nu 2 hnu (Fin 2) D.galMat) (x : H) :
    modLatEquiv Λ H N p nu hnu D hres x = iwasawaFreeProj Λ H N (ZMod (p ^ nu)) 2 D x := rfl
/-- Explicit `Λ`-linear isomorphism `H¹_Iw(ℚ_p, T_f) ≃ₗ[Λ] (Fin 2 → Λ)` for `p`-adic lattices. -/
noncomputable def modPadicEquiv (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p : ℕ) [Fact (Nat.Prime p)]
    (D : ModLatDecomp Λ H N (PadicInt p) 2) (hres : IwasawaPadicZero p 2 (Fin 2) D.galMat) :
    H ≃ₗ[Λ] (Fin 2 → Λ) :=
  iwasawaBotEquiv Λ H N (PadicInt p) 2 D (iwasawaInv_bot_of_padicZero p 2 (Fin 2) D.galMat hres)
/-- Pointwise evaluation of `modPadicEquiv` equals `iwasawaFreeProj`. -/
@[scoped simp] theorem modPadicEquiv_apply (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p : ℕ) [Fact (Nat.Prime p)]
    (D : ModLatDecomp Λ H N (PadicInt p) 2) (hres : IwasawaPadicZero p 2 (Fin 2) D.galMat) (x : H) :
    modPadicEquiv Λ H N p D hres x = iwasawaFreeProj Λ H N (PadicInt p) 2 D x := rfl
/-- Canonical two-element `Λ`-basis of `H¹_Iw(ℚ_p, T_f)` for a rank-2 modular lattice. -/
noncomputable def modLatBasis (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (D : ModLatDecomp Λ H N (ZMod (p ^ nu)) 2) (hres : IwasawaResZero p nu 2 hnu (Fin 2) D.galMat) :
    Module.Basis (Fin 2) Λ H :=
  Module.Basis.ofRepr ((modLatEquiv Λ H N p nu hnu D hres).trans
    (Finsupp.linearEquivFunOnFinite Λ Λ (Fin 2)).symm)
/-- Coordinate representation of `modLatBasis` agrees with `modLatEquiv`. -/
theorem modLatBasis_repr (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (D : ModLatDecomp Λ H N (ZMod (p ^ nu)) 2) (hres : IwasawaResZero p nu 2 hnu (Fin 2) D.galMat)
    (x : H) (i : Fin 2) :
    (modLatBasis Λ H N p nu hnu D hres).repr x i = modLatEquiv Λ H N p nu hnu D hres x i := rfl
/-- **Rank-2 Freeness Theorem (mod-`p^nu` modular lattices)**: under `IwasawaResZero`, `N` is a
subsingleton, `H` is free and finite over `Λ`, and over nontrivial `Λ` has exact rank `2`. -/
theorem freeRankTwo_modLat (Λ H N : Type) [CommRing Λ] [Nontrivial Λ] [AddCommGroup H]
    [Module Λ H] [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (D : ModLatDecomp Λ H N (ZMod (p ^ nu)) 2) (hres : IwasawaResZero p nu 2 hnu (Fin 2) D.galMat) :
    Subsingleton N ∧ Module.Free Λ H ∧ Module.Finite Λ H ∧ Module.rank Λ H = 2 := by
  have hbot := iwasawaInv_bot_of_resZero p nu 2 hnu (Fin 2) D.galMat hres
  have hsub : Subsingleton N := ⟨fun x y ↦ D.invEquiv.injective (Subtype.ext
    (((Submodule.mem_bot _).mp (hbot.le (D.invEquiv x).2)).trans
      ((Submodule.mem_bot _).mp (hbot.le (D.invEquiv y).2)).symm))⟩
  let e := modLatEquiv Λ H N p nu hnu D hres
  exact ⟨hsub, Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm,
    by simp [e.rank_eq]⟩
/-- **Rank-2 Freeness Theorem (`p`-adic modular lattices)**: under `IwasawaPadicZero`, `N` is a
subsingleton, `H` is free and finite over `Λ`, and over nontrivial `Λ` has exact rank `2`. -/
theorem freeRankTwo_padic (Λ H N : Type) [CommRing Λ] [Nontrivial Λ] [AddCommGroup H]
    [Module Λ H] [AddCommGroup N] [Module Λ N] (p : ℕ) [Fact (Nat.Prime p)]
    (D : ModLatDecomp Λ H N (PadicInt p) 2) (hres : IwasawaPadicZero p 2 (Fin 2) D.galMat) :
    Subsingleton N ∧ Module.Free Λ H ∧ Module.Finite Λ H ∧ Module.rank Λ H = 2 := by
  have hbot := iwasawaInv_bot_of_padicZero p 2 (Fin 2) D.galMat hres
  have hsub : Subsingleton N := ⟨fun x y ↦ D.invEquiv.injective (Subtype.ext
    (((Submodule.mem_bot _).mp (hbot.le (D.invEquiv x).2)).trans
      ((Submodule.mem_bot _).mp (hbot.le (D.invEquiv y).2)).symm))⟩
  let e := modPadicEquiv Λ H N p D hres
  exact ⟨hsub, Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm,
    by simp [e.rank_eq]⟩
/-! ### 4. Cyclotomic-Inverted Local Tate Pairing and Reflexive Self-Duality -/
/-- Skew-`ι`-Hermitian condition `J j i = -ι (J i j)` on a `2 × 2` Gram matrix `J`. -/
def TateSkewGram (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (J : Matrix (Fin 2) (Fin 2) Λ) : Prop :=
  ∀ i j : Fin 2, J j i = -ι (J i j)
/-- Standard `2 × 2` symplectic matrix over `Λ` with determinant `1`. -/
def tateSymplecticMat (Λ : Type u) [CommRing Λ] : Matrix (Fin 2) (Fin 2) Λ :=
  Matrix.of ![![0, 1], ![-1, 0]]
/-- Sheared cyclotomic-twisted `2 × 2` Gram matrix over `Λ`. -/
def tateShearedMat (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (u a : Λ) : Matrix (Fin 2) (Fin 2) Λ :=
  Matrix.of ![![u * ι a - a * ι u, u], ![-ι u, 0]]
/-- The standard symplectic matrix `tateSymplecticMat Λ` has determinant `1` and is unimodular. -/
theorem tateSymplecticMat_det (Λ : Type u) [CommRing Λ] :
    (tateSymplecticMat Λ).det = 1 ∧ IsUnit (tateSymplecticMat Λ).det := by
  have hdet : (tateSymplecticMat Λ).det = 1 := by simp [tateSymplecticMat, Matrix.det_fin_two_of]
  exact ⟨hdet, hdet ▸ isUnit_one⟩
/-- `tateShearedMat Λ ι u a` has determinant `u * ι u` and satisfies `TateSkewGram`. -/
theorem tateShearedMat_det_skew (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (u a : Λ) :
    (tateShearedMat Λ ι u a).det = u * ι u ∧ TateSkewGram Λ ι (tateShearedMat Λ ι u a) := by
  refine ⟨by
    rw [tateShearedMat, Matrix.det_fin_two_of]
    ring, Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, rfl⟩,
      Fin.forall_fin_two.mpr ⟨?_, (map_zero ι).symm ▸ neg_zero.symm⟩⟩⟩
  · change u * ι a - a * ι u = -ι (u * ι a - a * ι u)
    rw [map_sub, map_mul, map_mul, hι a, hι u]
    ring
  · change u = -ι (-ι u)
    rw [map_neg, hι u, neg_neg]
/-- Coordinate `ι`-sesquilinear pairing `⟨v, w⟩_{J, ι} = ∑ i, ∑ j, v i * J i j * ι (w j)`. -/
def cupPairCoord (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (J : Matrix (Fin 2) (Fin 2) Λ)
    (v w : Fin 2 → Λ) : Λ := ∑ i : Fin 2, ∑ j : Fin 2, v i * J i j * ι (w j)
/-- Explicit `ι`-sesquilinearity and biadditivity of `cupPairCoord`. -/
theorem cupPairCoord_sesquilinear (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (J : Matrix (Fin 2) (Fin 2) Λ) (a b : Λ) (v₁ v₂ w₁ w₂ : Fin 2 → Λ) :
    cupPairCoord Λ ι J (a • v₁) (b • w₁) = a * ι b * cupPairCoord Λ ι J v₁ w₁ ∧
      cupPairCoord Λ ι J (v₁ + v₂) w₁ = cupPairCoord Λ ι J v₁ w₁ + cupPairCoord Λ ι J v₂ w₁ ∧
      cupPairCoord Λ ι J v₁ (w₁ + w₂) = cupPairCoord Λ ι J v₁ w₁ + cupPairCoord Λ ι J v₁ w₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cupPairCoord, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  · simp only [cupPairCoord, Fin.sum_univ_two, Pi.add_apply]
    ring
  · simp only [cupPairCoord, Fin.sum_univ_two, Pi.add_apply, map_add]
    ring
/-- Skew-`ι`-Hermitian antisymmetry `⟨w, v⟩_{J, ι} = -ι ⟨v, w⟩_{J, ι}` under `TateSkewGram`. -/
theorem cupPairCoord_skew (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ) (hι : IsIotaInvolution Λ ι)
    (J : Matrix (Fin 2) (Fin 2) Λ) (hJ : TateSkewGram Λ ι J) (v w : Fin 2 → Λ) :
    cupPairCoord Λ ι J w v = -ι (cupPairCoord Λ ι J v w) := by
  have hterm (i j : Fin 2) : w i * J i j * ι (v j) = -ι (v j * J j i * ι (w i)) := by
    rw [hJ j i, map_mul, map_mul, hι (w i)]
    ring
  simp only [cupPairCoord, Fin.sum_univ_two, map_add, hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  ring
/-- Bundled cyclotomic-inverted local Tate pairing structure on a rank-2 modular lattice. -/
structure TateCupForm (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] where
  /-- The Iwasawa ring involution `ι : Λ ≃+* Λ`. -/
  iotaEquiv : Λ ≃+* Λ
  /-- The rank-2 local Iwasawa cohomology decomposition `H ≃ₗ[Λ] N × (Fin 2 → Λ)`. -/
  latDecomp : ModLatDecomp Λ H N R 2
  /-- The `2 × 2` Gram matrix `J` of the twisted local cup-product pairing. -/
  gramMat : Matrix (Fin 2) (Fin 2) Λ
/-- The cyclotomic-inverted local Tate pairing `⟨x, y⟩_Iw ∈ Λ` associated with `F : TateCupForm`. -/
def cupPair (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R) (x y : H) : Λ :=
  cupPairCoord Λ F.iotaEquiv F.gramMat
    (iwasawaFreeProj Λ H N R 2 F.latDecomp x) (iwasawaFreeProj Λ H N R 2 F.latDecomp y)
/-- `ι`-sesquilinearity `⟨λ • x, μ • y⟩_Iw = λ * ι(μ) * ⟨x, y⟩_Iw` of `cupPair`. -/
theorem cupPair_sesquilinear (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R) (a b : Λ) (x y : H) :
    cupPair Λ H N R F (a • x) (b • y) = a * F.iotaEquiv b * cupPair Λ H N R F x y := by
  rw [cupPair, LinearMap.map_smul, LinearMap.map_smul]
  exact (cupPairCoord_sesquilinear Λ F.iotaEquiv F.gramMat a b _ 0 _ 0).1
/-- Skew-`ι`-Hermitian antisymmetry `⟨y, x⟩_Iw = -ι(⟨x, y⟩_Iw)` of `cupPair`. -/
theorem cupPair_skew (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R)
    (hι : IsIotaInvolution Λ F.iotaEquiv) (hJ : TateSkewGram Λ F.iotaEquiv F.gramMat) (x y : H) :
    cupPair Λ H N R F y x = -F.iotaEquiv (cupPair Λ H N R F x y) :=
  cupPairCoord_skew Λ F.iotaEquiv hι F.gramMat hJ _ _
/-- Every torsion class in the image of `iwasawaTorsionInjl` lies in the radical of `cupPair`. -/
theorem cupPair_torsion_zero (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R) (n : N) (y : H) :
    cupPair Λ H N R F (iwasawaTorsionInjl Λ H N R 2 F.latDecomp n) y = 0 ∧
      cupPair Λ H N R F y (iwasawaTorsionInjl Λ H N R 2 F.latDecomp n) = 0 := by
  have hproj : iwasawaFreeProj Λ H N R 2 F.latDecomp
      (iwasawaTorsionInjl Λ H N R 2 F.latDecomp n) = 0 := by
    change (F.latDecomp.cohomEquiv (F.latDecomp.cohomEquiv.symm (n, 0))).2 = 0
    rw [F.latDecomp.cohomEquiv.apply_symm_apply]
  exact ⟨by simp [cupPair, hproj, cupPairCoord], by simp [cupPair, hproj, cupPairCoord]⟩
/-- Biadditivity of `cupPair` in both cohomology arguments. -/
theorem cupPair_add (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R) (x₁ x₂ y₁ y₂ : H) :
    cupPair Λ H N R F (x₁ + x₂) y₁ = cupPair Λ H N R F x₁ y₁ + cupPair Λ H N R F x₂ y₁ ∧
      cupPair Λ H N R F x₁ (y₁ + y₂) = cupPair Λ H N R F x₁ y₁ + cupPair Λ H N R F x₁ y₂ := by
  dsimp only [cupPair]
  rw [map_add, map_add]
  exact ⟨(cupPairCoord_sesquilinear Λ F.iotaEquiv F.gramMat 1 1 _ _ _ 0).2.1,
    (cupPairCoord_sesquilinear Λ F.iotaEquiv F.gramMat 1 1 _ 0 _ _).2.2⟩
/-- Left `ι`-adjoint homomorphism `H →ₗ[Λ] IotaDual Λ H F.iotaEquiv` sending `x` to
`y ↦ ι(⟨x, y⟩_Iw)`. -/
def tateAdjointMap (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R)
    (hι : IsIotaInvolution Λ F.iotaEquiv) : H →ₗ[Λ] IotaDual Λ H F.iotaEquiv where
  toFun x := { hom :=
    { toFun := fun y ↦ F.iotaEquiv (cupPair Λ H N R F x y)
      map_add' := fun y₁ y₂ ↦
        (congrArg F.iotaEquiv (cupPair_add Λ H N R F x 0 y₁ y₂).2).trans (map_add F.iotaEquiv _ _)
      map_smul' := fun b y ↦ (congrArg F.iotaEquiv
        ((congrArg (fun z ↦ cupPair Λ H N R F z (b • y)) (one_smul Λ x).symm).trans
          ((cupPair_sesquilinear Λ H N R F 1 b x y).trans (congrArg (· * _) (one_mul _))))).trans
        ((map_mul F.iotaEquiv _ _).trans (congrArg (· * _) (hι b))) } }
  map_add' x₁ x₂ := iotaDual_ext Λ H F.iotaEquiv fun y ↦
    (congrArg F.iotaEquiv (cupPair_add Λ H N R F x₁ x₂ y 0).1).trans (map_add F.iotaEquiv _ _)
  map_smul' a x := iotaDual_ext Λ H F.iotaEquiv fun y ↦ (congrArg F.iotaEquiv
    ((congrArg (cupPair Λ H N R F (a • x)) (one_smul Λ y).symm).trans
      ((cupPair_sesquilinear Λ H N R F a 1 x y).trans
        (congrArg (· * _) ((congrArg (a * ·) (map_one F.iotaEquiv)).trans (mul_one a)))))).trans
    (map_mul F.iotaEquiv a _)
/-- Pointwise evaluation formula `(tateAdjointMap ... x).hom y = ι(⟨x, y⟩_Iw)`. -/
@[scoped simp]
theorem tateAdjointMap_apply (Λ H N R : Type u) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] [CommRing R] (F : TateCupForm Λ H N R)
    (hι : IsIotaInvolution Λ F.iotaEquiv) (x y : H) :
    (tateAdjointMap Λ H N R F hι x).hom y = F.iotaEquiv (cupPair Λ H N R F x y) := rfl
private theorem cupPairCoord_single (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (J : Matrix (Fin 2) (Fin 2) Λ) (v : Fin 2 → Λ) (k : Fin 2) :
    cupPairCoord Λ ι J v (Pi.single k 1) = Matrix.mulVecLin J.transpose v k := by
  simp only [cupPairCoord, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Pi.single_eq_of_ne hjk, map_zero, mul_zero])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k))), Pi.single_eq_same, map_one, mul_one, mul_comm]
/-- Left-inverse Cramer identity `(Jᵀ)⁻¹ *ᵥ (Jᵀ *ᵥ v) = v` for unimodular `J`. -/
theorem mulVecTranspose_left_inv {Λ : Type u} [CommRing Λ]
    (J : Matrix (Fin 2) (Fin 2) Λ) (hJ : IsUnit J.det) (v : Fin 2 → Λ) :
    Matrix.mulVecLin (J.transpose)⁻¹ (Matrix.mulVecLin J.transpose v) = v := by
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
    Matrix.nonsing_inv_mul _ (J.det_transpose.symm ▸ hJ), Matrix.mulVecLin_one, LinearMap.id_apply]
/-- Right-inverse Cramer identity `Jᵀ *ᵥ ((Jᵀ)⁻¹ *ᵥ w) = w` for unimodular `J`. -/
theorem mulVecTranspose_right_inv {Λ : Type u} [CommRing Λ]
    (J : Matrix (Fin 2) (Fin 2) Λ) (hJ : IsUnit J.det) (w : Fin 2 → Λ) :
    Matrix.mulVecLin J.transpose (Matrix.mulVecLin (J.transpose)⁻¹ w) = w := by
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
    Matrix.mul_nonsing_inv _ (J.det_transpose.symm ▸ hJ), Matrix.mulVecLin_one, LinearMap.id_apply]
/-- Coordinate unimodular `Λ`-linear equivalence `(Fin 2 → Λ) ≃ₗ[Λ] IotaDual Λ (Fin 2 → Λ) ι`. -/
noncomputable def tateCoordEquiv (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (J : Matrix (Fin 2) (Fin 2) Λ) (hJ : IsUnit J.det) :
    (Fin 2 → Λ) ≃ₗ[Λ] IotaDual Λ (Fin 2 → Λ) ι :=
  LinearEquiv.trans ⟨Matrix.mulVecLin J.transpose, Matrix.mulVecLin (J.transpose)⁻¹,
    mulVecTranspose_left_inv J hJ, mulVecTranspose_right_inv J hJ⟩ (iotaCoordEquiv Λ ι hι 2).symm
/-- Pointwise evaluation formula `(tateCoordEquiv ... v).hom w = ι(⟨v, w⟩_{J, ι})`. -/
theorem tateCoordEquiv_apply (Λ : Type u) [CommRing Λ] (ι : Λ ≃+* Λ)
    (hι : IsIotaInvolution Λ ι) (J : Matrix (Fin 2) (Fin 2) Λ) (hJ : IsUnit J.det)
    (v w : Fin 2 → Λ) : (tateCoordEquiv Λ ι hι J hJ v).hom w = ι (cupPairCoord Λ ι J v w) := by
  have hw : w = w 0 • Pi.single 0 (1 : Λ) + w 1 • Pi.single 1 (1 : Λ) :=
    funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  have hs (k : Fin 2) :
      cupPairCoord Λ ι J v (w k • Pi.single k 1) = ι (w k) * cupPairCoord Λ ι J v (Pi.single k 1) :=
    by simpa using (cupPairCoord_sesquilinear Λ ι J 1 (w k) v 0 (Pi.single k 1) 0).1
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  rw [map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
    (cupPairCoord_sesquilinear Λ ι J 1 1 v 0 _ _).2.2, hs 0, hs 1, map_add, map_mul, map_mul,
    hι (w 0), hι (w 1)]
  have heval (k : Fin 2) : (tateCoordEquiv Λ ι hι J hJ v).hom (Pi.single k 1) =
      ι (cupPairCoord Λ ι J v (Pi.single k 1)) := by
    change (∑ i : Fin 2, ι (Matrix.mulVecLin J.transpose v i) • LinearMap.proj i)
      (Pi.single k 1) = ι (cupPairCoord Λ ι J v (Pi.single k 1))
    rw [LinearMap.sum_apply, Finset.sum_eq_single k
      (fun i _ hik ↦ by rw [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hik,
        smul_zero])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
      LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      cupPairCoord_single]
  rw [heval 0, heval 1]
/-- **Perfect Reflexive Self-Duality Equivalence (mod-`p^nu` modular lattices)**. -/
noncomputable def tateModEquiv (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (F : TateCupForm Λ H N (ZMod (p ^ nu))) (hι : IsIotaInvolution Λ F.iotaEquiv)
    (hres : IwasawaResZero p nu 2 hnu (Fin 2) F.latDecomp.galMat) (hJ : IsUnit F.gramMat.det) :
    H ≃ₗ[Λ] IotaDual Λ H F.iotaEquiv :=
  ((modLatEquiv Λ H N p nu hnu F.latDecomp hres).trans
    (tateCoordEquiv Λ F.iotaEquiv hι F.gramMat hJ)).trans
    (iotaDualCongr Λ H (Fin 2 → Λ) F.iotaEquiv (modLatEquiv Λ H N p nu hnu F.latDecomp hres))
/-- **Perfect Reflexive Self-Duality Theorem (mod-`p^nu` modular lattices)**: `tateModEquiv`
coincides with `tateAdjointMap`, and both `tateAdjointMap` and `reflexiveEvalMap` are bijective. -/
theorem tateModEquiv_selfDual (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p nu : ℕ) [Fact (Nat.Prime p)] (hnu : 1 ≤ nu)
    (F : TateCupForm Λ H N (ZMod (p ^ nu))) (hι : IsIotaInvolution Λ F.iotaEquiv)
    (hres : IwasawaResZero p nu 2 hnu (Fin 2) F.latDecomp.galMat) (hJ : IsUnit F.gramMat.det) :
    (∀ x : H, tateModEquiv Λ H N p nu hnu F hι hres hJ x =
      tateAdjointMap Λ H N (ZMod (p ^ nu)) F hι x) ∧
      Function.Bijective (tateAdjointMap Λ H N (ZMod (p ^ nu)) F hι) ∧
      Function.Bijective (reflexiveEvalMap Λ H F.iotaEquiv hι) := by
  have heq : ∀ x : H, tateModEquiv Λ H N p nu hnu F hι hres hJ x =
      tateAdjointMap Λ H N (ZMod (p ^ nu)) F hι x := fun _ ↦
    iotaDual_ext Λ H F.iotaEquiv fun _ ↦ tateCoordEquiv_apply Λ F.iotaEquiv hι F.gramMat hJ _ _
  refine ⟨heq, (funext fun x ↦ (heq x).symm) ▸ (tateModEquiv Λ H N p nu hnu F hι hres hJ).bijective,
    (reflexiveModuleEquiv_bijective Λ H F.iotaEquiv hι 2
      (modLatEquiv Λ H N p nu hnu F.latDecomp hres)).2⟩
/-- **Perfect Reflexive Self-Duality Equivalence (`p`-adic modular lattices)**. -/
noncomputable def tatePadicEquiv (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p : ℕ) [Fact (Nat.Prime p)]
    (F : TateCupForm Λ H N (PadicInt p)) (hι : IsIotaInvolution Λ F.iotaEquiv)
    (hres : IwasawaPadicZero p 2 (Fin 2) F.latDecomp.galMat) (hJ : IsUnit F.gramMat.det) :
    H ≃ₗ[Λ] IotaDual Λ H F.iotaEquiv :=
  ((modPadicEquiv Λ H N p F.latDecomp hres).trans
    (tateCoordEquiv Λ F.iotaEquiv hι F.gramMat hJ)).trans
    (iotaDualCongr Λ H (Fin 2 → Λ) F.iotaEquiv (modPadicEquiv Λ H N p F.latDecomp hres))
/-- **Perfect Reflexive Self-Duality Theorem (`p`-adic modular lattices)**: `tatePadicEquiv`
coincides with `tateAdjointMap`, and `tateAdjointMap` is bijective. -/
theorem tatePadicEquiv_selfDual (Λ H N : Type) [CommRing Λ] [AddCommGroup H] [Module Λ H]
    [AddCommGroup N] [Module Λ N] (p : ℕ) [Fact (Nat.Prime p)]
    (F : TateCupForm Λ H N (PadicInt p)) (hι : IsIotaInvolution Λ F.iotaEquiv)
    (hres : IwasawaPadicZero p 2 (Fin 2) F.latDecomp.galMat) (hJ : IsUnit F.gramMat.det) :
    (∀ x : H, tatePadicEquiv Λ H N p F hι hres hJ x =
      tateAdjointMap Λ H N (PadicInt p) F hι x) ∧
      Function.Bijective (tateAdjointMap Λ H N (PadicInt p) F hι) := by
  have heq : ∀ x : H, tatePadicEquiv Λ H N p F hι hres hJ x =
      tateAdjointMap Λ H N (PadicInt p) F hι x := fun _ ↦
    iotaDual_ext Λ H F.iotaEquiv fun _ ↦ tateCoordEquiv_apply Λ F.iotaEquiv hι F.gramMat hJ _ _
  exact ⟨heq, (funext fun x ↦ (heq x).symm) ▸ (tatePadicEquiv Λ H N p F hι hres hJ).bijective⟩
/-- **Finite-level coinvariant compatibility**: any ring homomorphism `π : Λ →+* Λ₀` intertwining
`ι` and `ι₀` intertwines `cupPairCoord` and preserves Gram determinants. -/
theorem cupPairCoord_coinvariant_compat (Λ Λ₀ : Type u) [CommRing Λ] [CommRing Λ₀]
    (ι : Λ ≃+* Λ) (ι₀ : Λ₀ ≃+* Λ₀) (π : Λ →+* Λ₀) (hπ : ∀ a : Λ, π (ι a) = ι₀ (π a))
    (J : Matrix (Fin 2) (Fin 2) Λ) (v w : Fin 2 → Λ) : π (cupPairCoord Λ ι J v w) =
      cupPairCoord Λ₀ ι₀ (J.map π) (fun i ↦ π (v i)) (fun j ↦ π (w j)) ∧
      (J.map π).det = π J.det :=
  ⟨by simp only [cupPairCoord, map_sum, map_mul, hπ, Matrix.map_apply],
    (RingHom.map_det π J).symm⟩
/-- **Power-series specialization at `X = 0`**: `PowerSeries.constantCoeff` specializes `cupPair`
over `PowerSeries R` to the bilinear level-`0` local Tate pairing over `R`. -/
theorem cupPair_constantCoeff_compat (R H N R₀ : Type u) [CommRing R] [AddCommGroup H]
    [Module (PowerSeries R) H] [AddCommGroup N] [Module (PowerSeries R) N] [CommRing R₀]
    (F : TateCupForm (PowerSeries R) H N R₀) (hF : F.iotaEquiv = iotaPowerSeries R) (x y : H) :
    PowerSeries.constantCoeff (cupPair (PowerSeries R) H N R₀ F x y) =
      cupPairCoord R (RingEquiv.refl R) (F.gramMat.map PowerSeries.constantCoeff)
        (fun i ↦ PowerSeries.constantCoeff
          (iwasawaFreeProj (PowerSeries R) H N R₀ 2 F.latDecomp x i))
        (fun j ↦ PowerSeries.constantCoeff
          (iwasawaFreeProj (PowerSeries R) H N R₀ 2 F.latDecomp y j)) := by
  rw [cupPair, hF]
  exact (cupPairCoord_coinvariant_compat (PowerSeries R) R (iotaPowerSeries R) (RingEquiv.refl R)
    PowerSeries.constantCoeff (fun f ↦ constantCoeff_iotaPowerSeries R f) F.gramMat _ _).1
/-! ### 5. Explicit Ground Realizations (`p = 3, 5`) and Sharpness Counterexamples -/
private theorem one_ne_zero_zmod (n : ℕ) (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h10
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast h10)
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega
/-- Closed ground producer 1 for `IotaDual` at `p = 3` over `PowerSeries (ZMod 9)`. -/
noncomputable def iotaDualNine :
    IotaDual (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9)) (iotaModSeries 3 2) where
  hom := (PowerSeries.C (2 : ZMod 9) + PowerSeries.X) • LinearMap.proj (0 : Fin 2) +
    (PowerSeries.C (4 : ZMod 9) + PowerSeries.C (5 : ZMod 9) * PowerSeries.X) •
      LinearMap.proj (1 : Fin 2)
/-- Closed ground producer 2 for `IotaDual` at `p = 5` over `PowerSeries (ZMod 25)`. -/
noncomputable def iotaDualFive :
    IotaDual (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25)) (iotaModSeries 5 2) where
  hom := (PowerSeries.C (3 : ZMod 25) + PowerSeries.C (2 : ZMod 25) * PowerSeries.X) •
    LinearMap.proj (0 : Fin 2) +
    (PowerSeries.C (7 : ZMod 25) + PowerSeries.X ^ 2) • LinearMap.proj (1 : Fin 2)
/-- Companion verification exercising `iotaDualNine.hom`, its twisted scalar action, and
`iotaDualFive.hom`. -/
theorem iotaDual_producers_eval :
    PowerSeries.constantCoeff (iotaDualNine.hom ![1, 0]) = (2 : ZMod 9) ∧
      PowerSeries.coeff 1
        (((1 + PowerSeries.X : PowerSeries (ZMod 9)) • iotaDualNine).hom ![1, 0]) = (-1 : ZMod 9) ∧
      PowerSeries.constantCoeff
        (((1 + PowerSeries.X : PowerSeries (ZMod 25)) • iotaDualFive).hom ![1, 0]) = (3 : ZMod 25) ∧
      PowerSeries.constantCoeff (iotaDualFive.hom ![0, 1]) = (7 : ZMod 25) := by
  refine ⟨by simp [iotaDualNine], ?_, by
    have hf5 : iotaDualFive.hom ![1, 0] =
        PowerSeries.C (3 : ZMod 25) + PowerSeries.C (2 : ZMod 25) * PowerSeries.X := by
      simp [iotaDualFive]
    have hm5 : iotaModSeries 5 2 (1 + PowerSeries.X) = 1 + iotaSeriesParam (ZMod 25) := by
      change iotaPowerSeries (ZMod 25) (1 + PowerSeries.X) = 1 + iotaSeriesParam (ZMod 25)
      rw [map_add, map_one, iotaPowerSeries_X]
    rw [iotaDual_smul_apply, hf5, hm5]
    simp [constantCoeff_iotaSeriesParam], by simp [iotaDualFive]⟩
  rw [iotaDual_smul_apply]
  have hhom : iotaDualNine.hom ![1, 0] = PowerSeries.C (2 : ZMod 9) + PowerSeries.X := by
    simp [iotaDualNine]
  have h1 : iotaModSeries 3 2 (1 + PowerSeries.X) = 1 + iotaSeriesParam (ZMod 9) := by
    change iotaPowerSeries (ZMod 9) (1 + PowerSeries.X) = 1 + iotaSeriesParam (ZMod 9)
    rw [map_add, map_one, iotaPowerSeries_X]
  rw [hhom, h1, PowerSeries.coeff_one_mul]
  simp [(coeff_iotaSeriesParam (ZMod 9)).1, constantCoeff_iotaSeriesParam]
  ring
/-- Non-scalar `2 × 2` Galois matrices over `ZMod 9` at `p = 3`. -/
def iwasawaMatNine : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 9) :=
  ![Matrix.of ![![0, 2], ![1, 1]], Matrix.of ![![2, 1], ![1, 0]]]
/-- Residual cyclotomic invariant vanishing `IwasawaResZero 3 2 2` for `iwasawaMatNine`. -/
theorem iwasawaResZero_nine : IwasawaResZero 3 2 2 (Nat.le_succ 1) (Fin 2) iwasawaMatNine := by
  intro v hv
  have h0 : (modLatRed 3 2 2 (Nat.le_succ 1) (iwasawaMatNine 0) *ᵥ v) 0 = v 0 := congrFun (hv 0) 0
  have h1 : (modLatRed 3 2 2 (Nat.le_succ 1) (iwasawaMatNine 0) *ᵥ v) 1 = v 1 := congrFun (hv 0) 1
  simp only [modLatRed, iwasawaMatNine, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, map_one, map_ofNat] at h0 h1
  have hv10 : v 0 = 0 := by linear_combination h1
  have h3z : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
  have hv11 : v 1 = 0 := by linear_combination 2 * h0 + 2 * hv10 - v 1 * h3z
  exact funext (Fin.forall_fin_two.mpr ⟨hv10, hv11⟩)
/-- Additivity of the sheared coordinate map in `modLatNine`. -/
theorem modLatNine_add (f g : Fin 2 → PowerSeries (ZMod 9)) :
    ![(f + g) 0 + PowerSeries.X * (f + g) 1, (f + g) 1] =
      ![f 0 + PowerSeries.X * f 1, f 1] + ![g 0 + PowerSeries.X * g 1, g 1] :=
  funext (Fin.forall_fin_two.mpr ⟨by
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    ring, rfl⟩)
/-- Scalar linearity of the sheared coordinate map in `modLatNine`. -/
theorem modLatNine_smul (a : PowerSeries (ZMod 9)) (f : Fin 2 → PowerSeries (ZMod 9)) :
    ![(a • f) 0 + PowerSeries.X * (a • f) 1, (a • f) 1] =
      a • ![f 0 + PowerSeries.X * f 1, f 1] :=
  funext (Fin.forall_fin_two.mpr ⟨by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring, rfl⟩)
/-- Closed ground producer 1 for `ModLatDecomp` at `p = 3` (`ZMod 9`, `PowerSeries (ZMod 9)`). -/
noncomputable def modLatNine : ModLatDecomp (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))
      ↥(⊥ : Submodule (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))) (ZMod 9) 2 where
  galMat := iwasawaMatNine
  invEquiv := iwasawaBotAdd _ (ZMod 9) 2 iwasawaMatNine
    (@iwasawaInv_bot_of_resZero 3 2 2 ⟨Nat.prime_three⟩ (Nat.le_succ 1) (Fin 2)
      iwasawaMatNine iwasawaResZero_nine)
  cohomEquiv :=
    { toFun := fun f ↦ (0, ![f 0 + PowerSeries.X * f 1, f 1])
      invFun := fun p ↦ ![p.2 0 - PowerSeries.X * p.2 1, p.2 1]
      left_inv := fun f ↦ funext (Fin.forall_fin_two.mpr
        ⟨add_sub_cancel_right (f 0) (PowerSeries.X * f 1), rfl⟩)
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _)
        (funext (Fin.forall_fin_two.mpr ⟨sub_add_cancel (p.2 0) (PowerSeries.X * p.2 1), rfl⟩))
      map_add' := fun f g ↦ Prod.ext (Subsingleton.elim _ _) (modLatNine_add f g)
      map_smul' := fun a f ↦ Prod.ext (Subsingleton.elim _ _) (modLatNine_smul a f) }
/-- Non-scalar `2 × 2` Galois matrices over `ZMod 25` at `p = 5`. -/
def iwasawaMatFive : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 25) :=
  ![Matrix.of ![![3, 1], ![2, 4]], Matrix.of ![![0, 4], ![1, 2]]]
/-- Residual cyclotomic invariant vanishing `IwasawaResZero 5 2 2` for `iwasawaMatFive`. -/
theorem iwasawaResZero_five : IwasawaResZero 5 2 2 (Nat.le_succ 1) (Fin 2) iwasawaMatFive := by
  intro v hv
  have h0 : (modLatRed 5 2 2 (Nat.le_succ 1) (iwasawaMatFive 0) *ᵥ v) 0 = v 0 := congrFun (hv 0) 0
  have h1 : (modLatRed 5 2 2 (Nat.le_succ 1) (iwasawaMatFive 0) *ᵥ v) 1 = v 1 := congrFun (hv 0) 1
  simp only [modLatRed, iwasawaMatFive, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_ofNat, map_one] at h0 h1
  have h5z : (5 : ZMod 5) = 0 := by exact_mod_cast ZMod.natCast_self 5
  have hv1 : v 1 = 0 := by linear_combination 3 * h1 - 3 * h0 - v 1 * h5z
  have hv0_eq : v 0 = 0 := by linear_combination 3 * h0 - 3 * hv1 - h5z * v 0
  exact funext (Fin.forall_fin_two.mpr ⟨hv0_eq, hv1⟩)
/-- Left-inverse identity for the sheared cyclotomic coordinate map in `modLatFive`. -/
theorem modLatFive_left_inv (f : Fin 2 → PowerSeries (ZMod 25)) :
    ![f 0, (1 + iotaSeriesParam (ZMod 25)) *
      (PowerSeries.C (2 : ZMod 25) * PowerSeries.X * f 0 + (1 + PowerSeries.X) * f 1 -
        PowerSeries.C (2 : ZMod 25) * PowerSeries.X * f 0)] = f :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination f 1 * one_add_X_mul_iotaSeriesParam (ZMod 25)⟩)
/-- Right-inverse identity for the sheared cyclotomic coordinate map in `modLatFive`. -/
theorem modLatFive_right_inv (v : Fin 2 → PowerSeries (ZMod 25)) :
    ![v 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * v 0 + (1 + PowerSeries.X) *
      ((1 + iotaSeriesParam (ZMod 25)) *
        (v 1 - PowerSeries.C (2 : ZMod 25) * PowerSeries.X * v 0))] = v :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (v 1 - PowerSeries.C (2 : ZMod 25) * PowerSeries.X * v 0) *
      one_add_X_mul_iotaSeriesParam (ZMod 25)⟩)
/-- Additivity of the sheared cyclotomic coordinate map in `modLatFive`. -/
theorem modLatFive_add (f g : Fin 2 → PowerSeries (ZMod 25)) :
    ![(f + g) 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * (f + g) 0 +
      (1 + PowerSeries.X) * (f + g) 1] =
      ![f 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * f 0 + (1 + PowerSeries.X) * f 1] +
      ![g 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * g 0 + (1 + PowerSeries.X) * g 1] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, by
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩)
/-- Scalar linearity of the sheared cyclotomic coordinate map in `modLatFive`. -/
theorem modLatFive_smul (a : PowerSeries (ZMod 25)) (f : Fin 2 → PowerSeries (ZMod 25)) :
    ![(a • f) 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * (a • f) 0 +
      (1 + PowerSeries.X) * (a • f) 1] =
      a • ![f 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * f 0 + (1 + PowerSeries.X) * f 1] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩)
/-- Closed ground producer 2 for `ModLatDecomp` at `p = 5` (`ZMod 25`, `PowerSeries (ZMod 25)`). -/
noncomputable def modLatFive :
    ModLatDecomp (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25))
      ↥(⊥ : Submodule (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25))) (ZMod 25) 2 where
  galMat := iwasawaMatFive
  invEquiv := iwasawaBotAdd _ (ZMod 25) 2 iwasawaMatFive
    (@iwasawaInv_bot_of_resZero 5 2 2 ⟨Nat.prime_five⟩ (Nat.le_succ 1) (Fin 2)
      iwasawaMatFive iwasawaResZero_five)
  cohomEquiv :=
    { toFun := fun f ↦ (0, ![f 0, PowerSeries.C (2 : ZMod 25) * PowerSeries.X * f 0 +
        (1 + PowerSeries.X) * f 1])
      invFun := fun p ↦ ![p.2 0, (1 + iotaSeriesParam (ZMod 25)) *
        (p.2 1 - PowerSeries.C (2 : ZMod 25) * PowerSeries.X * p.2 0)]
      left_inv := modLatFive_left_inv
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) (modLatFive_right_inv p.2)
      map_add' := fun f g ↦ Prod.ext (Subsingleton.elim _ _) (modLatFive_add f g)
      map_smul' := fun a f ↦ Prod.ext (Subsingleton.elim _ _) (modLatFive_smul a f) }
/-- Companion verification exercising all fields of `modLatNine` and `modLatFive`. -/
theorem modLat_fields_check :
    modLatNine.galMat 0 ≠ modLatNine.galMat 1 ∧ modLatNine.invEquiv 0 = 0 ∧
      PowerSeries.coeff 1
        (iwasawaFreeProj (PowerSeries (ZMod 9)) _ _ (ZMod 9) 2 modLatNine ![0, 1] 0) =
        (1 : ZMod 9) ∧
      PowerSeries.coeff 1
        (iwasawaFreeProj (PowerSeries (ZMod 25)) _ _ (ZMod 25) 2 modLatFive ![1, 0] 1) =
        (2 : ZMod 25) := by
  refine ⟨?_, map_zero modLatNine.invEquiv, by simp [iwasawaFreeProj, modLatNine],
    by simp [iwasawaFreeProj, modLatFive]⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 9) ↦ M 0 1) h
  simp only [modLatNine, iwasawaMatNine, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply] at h01
  have h10 : (1 : ZMod 9) = 0 := by linear_combination h01
  exact one_ne_zero_zmod 9 (by norm_num) h10
/-- Closed ground producer 1 for `TateCupForm` at `p = 3` over `PowerSeries (ZMod 9)`. -/
noncomputable def tateCupNine : TateCupForm (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))
      ↥(⊥ : Submodule (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))) (ZMod 9) where
  iotaEquiv := iotaModSeries 3 2
  latDecomp := modLatNine
  gramMat := tateShearedMat (PowerSeries (ZMod 9)) (iotaModSeries 3 2) (1 + PowerSeries.X) 1
/-- Closed ground producer 2 for `TateCupForm` at `p = 5` over `PowerSeries (ZMod 25)`. -/
noncomputable def tateCupFive :
    TateCupForm (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25))
      ↥(⊥ : Submodule (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25))) (ZMod 25) where
  iotaEquiv := iotaModSeries 5 2
  latDecomp := modLatFive
  gramMat :=
    tateShearedMat (PowerSeries (ZMod 25)) (iotaModSeries 5 2) ((1 + PowerSeries.X) ^ 2) 2
/-- Companion verification exercising `tateCupNine`: determinant `1`, `TateSkewGram`, and
bijective reflexive self-duality. -/
theorem tateCupNine_selfDual : tateCupNine.gramMat.det = 1 ∧
      TateSkewGram (PowerSeries (ZMod 9)) tateCupNine.iotaEquiv tateCupNine.gramMat ∧
      Function.Bijective (tateAdjointMap (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9))
        ↥(⊥ : Submodule (PowerSeries (ZMod 9)) (Fin 2 → PowerSeries (ZMod 9)))
        (ZMod 9) tateCupNine (isIotaInvolution_iotaModSeries 3 2)) := by
  have hds := tateShearedMat_det_skew (PowerSeries (ZMod 9)) (iotaModSeries 3 2)
    (isIotaInvolution_iotaModSeries 3 2) (1 + PowerSeries.X) 1
  have hdet1 : tateCupNine.gramMat.det = 1 :=
    hds.1.trans (mul_iotaPowerSeries_pow (ZMod 9) 1).1
  exact ⟨hdet1, hds.2, (@tateModEquiv_selfDual (PowerSeries (ZMod 9)) _ _ _ _ _ _ _
    3 2 ⟨Nat.prime_three⟩ (Nat.le_succ 1) tateCupNine (isIotaInvolution_iotaModSeries 3 2)
    iwasawaResZero_nine (hdet1 ▸ isUnit_one)).2.1⟩
/-- Companion verification exercising `tateCupFive`: determinant `1`, `TateSkewGram`, and
bijective reflexive self-duality. -/
theorem tateCupFive_selfDual : tateCupFive.gramMat.det = 1 ∧
      TateSkewGram (PowerSeries (ZMod 25)) tateCupFive.iotaEquiv tateCupFive.gramMat ∧
      Function.Bijective (tateAdjointMap (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25))
        ↥(⊥ : Submodule (PowerSeries (ZMod 25)) (Fin 2 → PowerSeries (ZMod 25)))
        (ZMod 25) tateCupFive (isIotaInvolution_iotaModSeries 5 2)) := by
  have hds := tateShearedMat_det_skew (PowerSeries (ZMod 25)) (iotaModSeries 5 2)
    (isIotaInvolution_iotaModSeries 5 2) ((1 + PowerSeries.X) ^ 2) 2
  have hdet1 : tateCupFive.gramMat.det = 1 :=
    hds.1.trans (mul_iotaPowerSeries_pow (ZMod 25) 2).2
  exact ⟨hdet1, hds.2, (@tateModEquiv_selfDual (PowerSeries (ZMod 25)) _ _ _ _ _ _ _
    5 2 ⟨Nat.prime_five⟩ (Nat.le_succ 1) tateCupFive (isIotaInvolution_iotaModSeries 5 2)
    iwasawaResZero_five (hdet1 ▸ isUnit_one)).2.1⟩
/-- Concrete `p`-adic Galois matrix pair over `PadicInt 3` with vanishing residual invariants. -/
noncomputable def iwasawaMatPadic : Fin 2 → Matrix (Fin 2) (Fin 2) (PadicInt 3) :=
  ![Matrix.of ![![0, 2], ![1, 1]], Matrix.of ![![2, 1], ![1, 0]]]
/-- Concrete verification of `IwasawaPadicZero 3 2` for `iwasawaMatPadic` over `PadicInt 3`. -/
theorem iwasawaPadicZero_three :
    @IwasawaPadicZero 3 2 ⟨Nat.prime_three⟩ (Fin 2) iwasawaMatPadic := by
  intro v hv
  have h0 := congrFun (hv 0) 0
  have h1 := congrFun (hv 0) 1
  simp only [iwasawaPadicRed, iwasawaMatPadic, Matrix.mulVecLin_apply, Matrix.cons_val_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, map_one, map_ofNat] at h0 h1
  have hv10 : v 0 = 0 := by linear_combination h1
  have h2v1 : 2 * v 1 = 0 := by linear_combination h0 + hv10
  have h3z : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
  have h3v1 : 3 * v 1 = 0 := by rw [h3z, zero_mul]
  have hv11 : v 1 = 0 := by linear_combination 2 * h2v1 - h3v1
  exact funext (Fin.forall_fin_two.mpr ⟨hv10, hv11⟩)
/-! #### Sharpness Counterexample (a): Nonzero Residual Invariants Force Torsion Failure -/
/-- Upper-triangular Galois matrices over `ZMod 3` modeling `T / p = (ℤ / 3)(1) ⊕ (ℤ / 3)`. -/
def iwasawaTorsMat : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  ![Matrix.of ![![1, 1], ![0, 2]], Matrix.of ![![1, 2], ![0, 2]]]
/-- Characterization of the invariant submodule of `iwasawaTorsMat`: `v 1 = 0`. -/
theorem mem_iwasawaTors_iff (v : Fin 2 → ZMod 3) : v ∈ iwasawaInvSubmodule (ZMod 3) 2 (Fin 2)
      (fun i ↦ Matrix.mulVecLin (iwasawaTorsMat i)) ↔ v 1 = 0 := by
  rw [mem_iwasawaInvSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hv1 ↦ Fin.forall_fin_two.mpr
    ⟨funext (Fin.forall_fin_two.mpr
      ⟨by simp [iwasawaTorsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1],
       by simp [iwasawaTorsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]⟩),
     funext (Fin.forall_fin_two.mpr
      ⟨by simp [iwasawaTorsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1],
       by simp [iwasawaTorsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]⟩)⟩⟩
  have h00 := congrFun (h 0) 0
  simp only [iwasawaTorsMat, Matrix.mulVecLin_apply, Matrix.cons_val_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul] at h00
  linear_combination h00
/-- Ground `ModLatDecomp` realization at `p = 3` with nonzero torsion summand `N = ZMod 3`. -/
def modLatTors : ModLatDecomp ℤ ((ZMod 3) × (Fin 2 → ℤ)) (ZMod 3) (ZMod 3) 2 where
  galMat := iwasawaTorsMat
  invEquiv :=
    { toFun := fun a ↦ ⟨![a, 0], (mem_iwasawaTors_iff ![a, 0]).mpr rfl⟩
      invFun := fun v ↦ v.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ Subtype.ext (funext (Fin.forall_fin_two.mpr
        ⟨rfl, ((mem_iwasawaTors_iff v.1).mp v.2).symm⟩))
      map_add' := fun _ _ ↦ Subtype.ext (funext (Fin.forall_fin_two.mpr
        ⟨rfl, (add_zero (0 : ZMod 3)).symm⟩)) }
  cohomEquiv := LinearEquiv.refl ℤ ((ZMod 3) × (Fin 2 → ℤ))
/-- `ZMod 3` viewed as a `ℤ`-module satisfies `IotaRegTorsion ℤ (ZMod 3)` via `r = 3`. -/
theorem iotaTorsion_zmodThree : IotaRegTorsion ℤ (ZMod 3) := by
  intro t
  refine ⟨(3 : ℤ), ⟨fun _ _ h ↦ mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h,
    fun _ _ h ↦ mul_right_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h⟩, ?_⟩
  change ((3 : ℕ) : ℤ) • t = 0
  rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self 3, zero_mul]
/-- Nonzero `3`-torsion class in `(ZMod 3) × (Fin 2 → ℤ)` annihilated by every `ℤ`-linear form. -/
theorem modLatTors_three_torsion :
    ∃ c : (ZMod 3) × (Fin 2 → ℤ),
      c ≠ 0 ∧ (3 : ℤ) • c = 0 ∧ ∀ φ : ((ZMod 3) × (Fin 2 → ℤ)) →ₗ[ℤ] ℤ, φ c = 0 := by
  let c : (ZMod 3) × (Fin 2 → ℤ) := ((1 : ZMod 3), 0)
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero_zmod 3 (by norm_num) (congrArg Prod.fst h0)
  have hc3 : (3 : ℤ) • c = 0 := by
    refine Prod.ext ?_ (by simp [c])
    change ((3 : ℕ) : ℤ) • (1 : ZMod 3) = 0
    rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self 3, zero_mul]
  refine ⟨c, hc_ne, hc3, fun φ ↦ ?_⟩
  have hmul : (3 : ℤ) * φ c = 0 := by rw [← smul_eq_mul, ← φ.map_smul, hc3, φ.map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
/-- **Sharpness Counterexample (a)**: when `H⁰(ℚ_p(μ_{p^∞}), T / p) ≠ 0` (`modLatTors`),
`IwasawaResZero` fails and `H` is not `ℤ`-linearly isomorphic to `Fin 2 → ℤ`. -/
theorem modLatTors_not_free : iwasawaTorsMat 0 ≠ iwasawaTorsMat 1 ∧
      ¬ IwasawaResZero 3 1 2 (le_refl 1) (Fin 2) modLatTors.galMat ∧
      IsEmpty (((ZMod 3) × (Fin 2 → ℤ)) ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  have hmat_ne : iwasawaTorsMat 0 ≠ iwasawaTorsMat 1 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 1) h
    simp only [iwasawaTorsMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply] at h01
    exact one_ne_zero_zmod 3 (by norm_num) (by linear_combination -h01)
  obtain ⟨c, hc_ne, _, hc_ker⟩ := modLatTors_three_torsion
  refine ⟨hmat_ne, ?_, ⟨fun e ↦ ?_⟩⟩
  · intro hres
    let v : Fin 2 → ZMod 3 := ![1, 0]
    have hv_fix : ∀ i : Fin 2,
        Matrix.mulVecLin (modLatRed 3 1 2 (le_refl 1) (modLatTors.galMat i)) v = v :=
      Fin.forall_fin_two.mpr
        ⟨funext (Fin.forall_fin_two.mpr
          ⟨by simp [modLatRed, modLatTors, iwasawaTorsMat, v, Matrix.mulVec, dotProduct],
           by simp [modLatRed, modLatTors, iwasawaTorsMat, v, Matrix.mulVec, dotProduct]⟩),
         funext (Fin.forall_fin_two.mpr
          ⟨by simp [modLatRed, modLatTors, iwasawaTorsMat, v, Matrix.mulVec, dotProduct],
           by simp [modLatRed, modLatTors, iwasawaTorsMat, v, Matrix.mulVec, dotProduct]⟩)⟩
    exact one_ne_zero_zmod 3 (by norm_num) (congrFun (hres v hv_fix) 0)
  · exact (fun h0 ↦ hc_ne (e.injective (h0.trans e.map_zero.symm)))
      (funext fun j ↦ hc_ker ((LinearMap.proj j).comp e.toLinearMap))
/-- Companion non-injectivity of `reflexiveEvalMap` on `modLatTors`'s cohomology `(ZMod 3) × ℤ²`. -/
theorem reflexiveEval_tors_not_inj : (modLatTors.invEquiv 1 : Fin 2 → ZMod 3) 0 = 1 ∧
      ¬ Function.Injective (reflexiveEvalMap ℤ ((ZMod 3) × (Fin 2 → ℤ)) (RingEquiv.refl ℤ)
        (isIotaInvolution_refl ℤ)) := by
  refine ⟨rfl, fun hinj ↦ ?_⟩
  obtain ⟨c, hc_ne, _, hc_ker⟩ := modLatTors_three_torsion
  have heval0 : reflexiveEvalMap ℤ ((ZMod 3) × (Fin 2 → ℤ)) (RingEquiv.refl ℤ)
      (isIotaInvolution_refl ℤ) c = 0 := iotaDual_ext ℤ _ (RingEquiv.refl ℤ) fun φ ↦ hc_ker φ.hom
  rw [← LinearMap.map_zero (reflexiveEvalMap ℤ ((ZMod 3) × (Fin 2 → ℤ)) (RingEquiv.refl ℤ)
    (isIotaInvolution_refl ℤ))] at heval0
  exact hc_ne (hinj heval0)
/-! #### Sharpness Counterexample (b): `p ∣ det J` Destroys Self-Dual Bijectivity -/
/-- Bundled `TateCupForm` over `ZMod 9` with `IwasawaResZero` but degenerate `det J = 3`. -/
def tateDegenCup : TateCupForm (ZMod 9) (Fin 2 → ZMod 9)
      ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9) where
  iotaEquiv := RingEquiv.refl (ZMod 9)
  latDecomp :=
    { galMat := iwasawaMatNine
      invEquiv := iwasawaBotAdd _ (ZMod 9) 2 iwasawaMatNine
        (@iwasawaInv_bot_of_resZero 3 2 2 ⟨Nat.prime_three⟩ (Nat.le_succ 1) (Fin 2)
          iwasawaMatNine iwasawaResZero_nine)
      cohomEquiv := ⟨LinearMap.inr (ZMod 9) _ (Fin 2 → ZMod 9), Prod.snd, fun _ ↦ rfl,
        fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl⟩ }
  gramMat := Matrix.of ![![1, 0], ![0, 3]]
private theorem three_ne_zero_nine : (3 : ZMod 9) ≠ 0 := fun h30 ↦ by
  have hdvd : 9 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 9).mp (by exact_mod_cast h30)
  exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by norm_num)
/-- **Sharpness Counterexample (b)**: when `det J = 3` in `ZMod 9` (`¬ IsUnit J.det`),
`tateAdjointMap` is neither injective nor surjective onto `IotaDual`. -/
theorem tateDegenCup_not_bijective :
    tateDegenCup.gramMat.det = (3 : ZMod 9) ∧ ¬ IsUnit tateDegenCup.gramMat.det ∧
      ¬ Function.Injective (tateAdjointMap (ZMod 9) (Fin 2 → ZMod 9)
        ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9)
        tateDegenCup (isIotaInvolution_refl (ZMod 9))) ∧
      ¬ Function.Surjective (tateAdjointMap (ZMod 9) (Fin 2 → ZMod 9)
        ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9)
        tateDegenCup (isIotaInvolution_refl (ZMod 9))) := by
  have h9z : (9 : ZMod 9) = 0 := by exact_mod_cast ZMod.natCast_self 9
  have h9prod : (3 : ZMod 9) * 3 = 0 := by linear_combination h9z
  have hdet : tateDegenCup.gramMat.det = (3 : ZMod 9) := by
    change (Matrix.of ![![(1 : ZMod 9), 0], ![0, 3]]).det = 3
    simp [Matrix.det_fin_two_of]
  have hnot_unit : ¬ IsUnit tateDegenCup.gramMat.det := by
    rw [hdet]
    rintro ⟨u, hu⟩
    have hmul : (3 : ZMod 9) * ((u : ZMod 9) * ↑u⁻¹) = (3 : ZMod 9) * 1 := by rw [Units.mul_inv]
    rw [← mul_assoc, hu, h9prod, zero_mul, mul_one] at hmul
    exact three_ne_zero_nine hmul.symm
  refine ⟨hdet, hnot_unit, fun hinj ↦ ?_, fun hsurj ↦ ?_⟩
  · let v : Fin 2 → ZMod 9 := ![0, 3]
    have hv_ker : tateAdjointMap (ZMod 9) (Fin 2 → ZMod 9)
        ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9)
        tateDegenCup (isIotaInvolution_refl (ZMod 9)) v = 0 :=
      iotaDual_ext (ZMod 9) (Fin 2 → ZMod 9) (RingEquiv.refl (ZMod 9)) fun w ↦ by
        change cupPairCoord (ZMod 9) (RingEquiv.refl (ZMod 9)) tateDegenCup.gramMat v w = 0
        simp only [cupPairCoord, tateDegenCup, Fin.sum_univ_two, v, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, RingEquiv.refl_apply]
        linear_combination h9prod * w 1
    rw [← LinearMap.map_zero (tateAdjointMap (ZMod 9) (Fin 2 → ZMod 9)
      ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9)
      tateDegenCup (isIotaInvolution_refl (ZMod 9)))] at hv_ker
    exact three_ne_zero_nine (congrFun (hinj hv_ker) 1)
  · obtain ⟨x, hx⟩ := hsurj { hom := LinearMap.proj 1 }
    have hev : cupPairCoord (ZMod 9) (RingEquiv.refl (ZMod 9)) tateDegenCup.gramMat x ![0, 1] =
        (1 : ZMod 9) := congrArg (fun φ ↦ φ.hom ![0, 1]) hx
    simp only [cupPairCoord, tateDegenCup, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, RingEquiv.refl_apply] at hev
    exact three_ne_zero_nine (by linear_combination -3 * hev + x 1 * h9prod)
/-! #### Sharpness Counterexample (c): Naive `ι = id` Fails `ι`-Sesquilinear Invariance -/
/-- **Sharpness Counterexample (c)**: over `PowerSeries (ZMod 5)`, `1 + X ≠ ι(1 + X)`, so
substituting naive `id` for `iotaModSeries 5 1` violates the `ι`-sesquilinear scalar law. -/
theorem cupPair_naive_id_breaks : iotaModSeries 5 1 (1 + PowerSeries.X) ≠ (1 + PowerSeries.X) ∧
      cupPairCoord (PowerSeries (ZMod 5)) (iotaModSeries 5 1)
          (tateSymplecticMat (PowerSeries (ZMod 5))) ![1, 0]
          ((1 + PowerSeries.X : PowerSeries (ZMod 5)) • ![0, 1]) ≠
        (1 + PowerSeries.X) * cupPairCoord (PowerSeries (ZMod 5)) (iotaModSeries 5 1)
          (tateSymplecticMat (PowerSeries (ZMod 5))) ![1, 0] ![0, 1] := by
  have h10_5 : (1 : ZMod 5) ≠ 0 := one_ne_zero_zmod 5 (by norm_num)
  have hne : iotaModSeries 5 1 (1 + PowerSeries.X) ≠ (1 + PowerSeries.X) := by
    intro heq
    have hc1 := congrArg (PowerSeries.coeff (R := ZMod 5) 1) heq
    have hlhs : PowerSeries.coeff 1 (iotaModSeries 5 1 (1 + PowerSeries.X)) = (-1 : ZMod 5) := by
      change PowerSeries.coeff 1 (iotaPowerSeries (ZMod 5) (1 + PowerSeries.X)) = -1
      rw [map_add, map_one, iotaPowerSeries_X, map_add, PowerSeries.coeff_one,
        ite_eq_right one_ne_zero, zero_add, (coeff_iotaSeriesParam (ZMod 5)).1]
    have hrhs : PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries (ZMod 5)) = 1 := by
      rw [map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_add,
        PowerSeries.coeff_one_X]
    rw [hlhs, hrhs] at hc1
    have h5z : (5 : ZMod 5) = 0 := by exact_mod_cast ZMod.natCast_self 5
    have h1 : (1 : ZMod 5) = 0 := by linear_combination 2 * hc1 + h5z
    exact h10_5 h1
  refine ⟨hne, ?_⟩
  have hbase : cupPairCoord (PowerSeries (ZMod 5)) (iotaModSeries 5 1)
      (tateSymplecticMat (PowerSeries (ZMod 5))) ![1, 0] ![0, 1] = 1 := by
    dsimp only [cupPairCoord]
    simp [tateSymplecticMat, Fin.sum_univ_two]
  have hscaled := (cupPairCoord_sesquilinear (PowerSeries (ZMod 5)) (iotaModSeries 5 1)
    (tateSymplecticMat (PowerSeries (ZMod 5))) 1 (1 + PowerSeries.X) ![1, 0] 0 ![0, 1] 0).1
  rw [one_smul, one_mul, hbase, mul_one] at hscaled
  rw [hscaled, hbase, mul_one]
  exact hne
/-- Positive torsion-projection and pairing evaluation on `modLatTors` and `tateDegenCup`. -/
theorem modLatTors_and_degen_eval :
    iwasawaTorsionProj ℤ ((ZMod 3) × (Fin 2 → ℤ)) (ZMod 3) (ZMod 3) 2
        modLatTors ((2 : ZMod 3), ![5, 7]) = (2 : ZMod 3) ∧
      cupPair (ZMod 9) (Fin 2 → ZMod 9) ↥(⊥ : Submodule (ZMod 9) (Fin 2 → ZMod 9)) (ZMod 9)
        tateDegenCup ![1, 1] ![1, 1] = (4 : ZMod 9) := by
  refine ⟨rfl, ?_⟩
  dsimp only [cupPair, cupPairCoord, iwasawaFreeProj, tateDegenCup]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.of_apply, RingEquiv.refl_apply]
  norm_num

end NumberTheory.EulerSystems.IwasawaLocalTate

end
