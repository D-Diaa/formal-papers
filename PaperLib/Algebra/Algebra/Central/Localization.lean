module

public import PaperLib.RingTheory.Localization.CentralOre
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.DualNumber.Basic

import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Rat
import TauCeti.Algebra.DualNumber.TensorProduct
import TauCeti.Algebra.Subalgebra.Center

/-!
# Scalar Localization, Central Ore Localization, and the Torsion Obstruction

Whereas free scalar extensions preserve centrality unconditionally (`Algebra.IsCentral.baseChange`),
a commutative ring localization `S` of `R` at a multiplicative submonoid `U` is flat over `R`
without being free in general. This module analyzes centralizers and centers under scalar
localization `S ⊗[R] A` and central left Ore localization `OreLocalization (U.map (algebraMap R A))
A`, proving positive permanence and descent theorems alongside an infinitely generated `2`-primary
torsion counterexample over `ℤ -> ℚ` showing finite generation or `U`-torsion-freeness is essential.

## Main declarations

- `PaperLib.Subalgebra.centralizer_adjoin`,
  `PaperLib.Subalgebra.mem_center_iff_forall_mem_of_adjoin_eq_top`: generator reduction for
  centralizers and centers.
- `PaperLib.IsLocalization.exists_mk'_one_tmul_eq`,
  `PaperLib.IsLocalization.one_tmul_eq_one_tmul_iff`,
  `PaperLib.IsLocalization.baseChangeCenterAlgEquivOfSMulInjective`,
  `PaperLib.IsLocalization.exists_mk'_one_tmul_center_of_mem_center`,
  `PaperLib.Algebra.IsCentral.localization_of_smul_injective`,
  `PaperLib.Algebra.IsCentral.localization_of_finiteType`,
  `PaperLib.Algebra.IsCentral.localization_of_finite`: single-fraction normal forms,
  `S ⊗[R] Z_R(A) ≃ₐ[S] Z_S(S ⊗[R] A)`, and centrality preservation.
- `PaperLib.Algebra.isCentral_localization_iff_of_retraction`: unit-retraction descent and `iff`.
- `PaperLib.OreLocalization.instOreSetMapAlgebraMap`,
  `PaperLib.OreLocalization.localizationTensorAlgEquiv`,
  `PaperLib.Algebra.IsCentral.oreLocalization_of_finiteType`,
  `PaperLib.Algebra.IsCentral.oreLocalization_of_smul_injective`: `(Localization U)`-algebra
  isomorphism with `Localization U ⊗[R] A` and centrality criteria for central Ore localization.
- `PaperLib.Algebra.TorsionTriangular`, `PaperLib.Algebra.TorsionTriangular.instIsCentralInt`,
  `PaperLib.Algebra.TorsionTriangular.baseChangeAlgEquivOfIsLocalization`,
  `PaperLib.Algebra.TorsionTriangular.finrank_rat_tensor`,
  `PaperLib.Algebra.TorsionTriangular.not_isCentral_rat_tensor`,
  `PaperLib.Matrix.isCentral_rat_tensor_fin_two_int`: infinitely generated `ℤ`-central algebra
  whose `ℚ`-localization is `3`-dimensional, commutative, and not central over `ℚ`, contrasted with
  `ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ`.
-/

public section
open scoped TensorProduct

namespace PaperLib

/-! ### 1. Generator criterion for centralizers and centers -/

namespace Subalgebra
open _root_.Subalgebra
section AdjoinCentralizer
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The centralizer of `Algebra.adjoin R X` in `A` coincides with the centralizer of `X`. -/
theorem centralizer_adjoin (X : Set A) :
    centralizer R (Algebra.adjoin R X : Set A) = centralizer R X := by
  refine le_antisymm (centralizer_le R X (Algebra.adjoin R X) Algebra.subset_adjoin) fun z hz ↦ ?_
  rw [mem_centralizer_iff] at hz ⊢
  exact fun y hy ↦
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun x hx ↦ (hz x hx).symm).symm

/-- An element belongs to the centralizer of `Algebra.adjoin R X` if and only if it belongs to the
centralizer of `X`. -/
@[grind =] theorem mem_centralizer_adjoin_iff {X : Set A} {z : A} :
    z ∈ centralizer R (Algebra.adjoin R X : Set A) ↔ z ∈ centralizer R X := by
  rw [centralizer_adjoin]

/-- If `Algebra.adjoin R X = ⊤`, then `z ∈ center R A` iff `x * z = z * x` for all `x ∈ X`. -/
theorem mem_center_iff_forall_mem_of_adjoin_eq_top {X : Set A} (hX : Algebra.adjoin R X = ⊤)
    {z : A} : z ∈ center R A ↔ ∀ x ∈ X, x * z = z * x := by
  rw [← centralizer_univ (R := R), ← Algebra.coe_top (R := R) (A := A), ← hX,
    mem_centralizer_adjoin_iff, mem_centralizer_iff]

end AdjoinCentralizer
end Subalgebra

/-! ### 2. Scalar localization of centralizers and central algebras -/

namespace IsLocalization
section ScalarLocalization
variable {R : Type*} [CommSemiring R] (U : Submonoid R) {S : Type*} [CommSemiring S] [Algebra R S]
  [IsLocalization U S] {A : Type*} [Semiring A] [Algebra R A]

private lemma smul_mk'_one_mul_right (u v : U) :
    (v : R) • IsLocalization.mk' S 1 (u * v) = IsLocalization.mk' S 1 u := by
  rw [IsLocalization.eq_mk'_iff_mul_eq, Algebra.smul_def, mul_comm (algebraMap R S v), mul_assoc,
    ← map_mul, mul_comm (v : R), ← Submonoid.coe_mul, IsLocalization.mk'_spec]

/-- Every `z : S ⊗[R] A` over a localization `S` of `R` at `U` has the single-fraction form
`IsLocalization.mk' S 1 u ⊗ₜ[R] a` for some `u : U` and `a : A`. -/
theorem exists_mk'_one_tmul_eq (z : S ⊗[R] A) :
    ∃ (u : U) (a : A), z = IsLocalization.mk' S 1 u ⊗ₜ[R] a := by
  refine TensorProduct.inductionOn z (fun s a ↦ ?_) ?_
  · obtain ⟨⟨r, u⟩, hs⟩ := IsLocalization.surj U s
    have hmk : s = r • IsLocalization.mk' S 1 u := by
      rw [Algebra.smul_def, ← hs, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
        IsLocalization.mk'_self, mul_one]
    exact ⟨u, r • a, by rw [hmk, TensorProduct.smul_tmul]⟩
  · rintro x y ⟨u₁, a₁, rfl⟩ ⟨u₂, a₂, rfl⟩
    exact ⟨u₁ * u₂, (u₂ : R) • a₁ + (u₁ : R) • a₂, by
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        smul_mk'_one_mul_right U u₁ u₂, mul_comm u₁ u₂, smul_mk'_one_mul_right U u₂ u₁]⟩

/-- Over a localization `S` of `R` at `U`, `(1 : S) ⊗ₜ[R] a₁ = (1 : S) ⊗ₜ[R] a₂` in `S ⊗[R] A`
iff `(u : R) • a₁ = (u : R) • a₂` for some `u : U`. -/
theorem one_tmul_eq_one_tmul_iff {a₁ a₂ : A} :
    (1 : S) ⊗ₜ[R] a₁ = (1 : S) ⊗ₜ[R] a₂ ↔ ∃ u : U, (u : R) • a₁ = (u : R) • a₂ := by
  simpa [Submonoid.smul_def] using
    (IsLocalizedModule.eq_iff_exists U (TensorProduct.mk R S A 1) (x₁ := a₁) (x₂ := a₂))

end ScalarLocalization

section BaseChangeCenterHom
variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A]

private lemma center_tmul_mem_center (s : S) (c : Subalgebra.center R A) :
    s ⊗ₜ[R] (c : A) ∈ Subalgebra.center S (S ⊗[R] A) :=
  Subalgebra.mem_center_iff.mpr fun y ↦ TensorProduct.inductionOn y
    (fun t b ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm t s, Subalgebra.mem_center_iff.mp c.2 b])
    fun _ _ hy₁ hy₂ ↦ by rw [add_mul, mul_add, hy₁, hy₂]

/-- Canonical `S`-algebra homomorphism `S ⊗[R] Subalgebra.center R A →ₐ[S] Subalgebra.center S
(S ⊗[R] A)` sending `s ⊗ₜ c` to `s ⊗ₜ (c : A)`. -/
noncomputable def baseChangeCenterToAlgHom :
    S ⊗[R] Subalgebra.center R A →ₐ[S] Subalgebra.center S (S ⊗[R] A) :=
  (Algebra.TensorProduct.map (AlgHom.id S S) (Subalgebra.center R A).val).codRestrict
    (Subalgebra.center S (S ⊗[R] A)) fun x ↦
      TensorProduct.inductionOn x (fun s c ↦ center_tmul_mem_center s c) fun _ _ hx₁ hx₂ ↦ by
        rw [map_add]; exact add_mem hx₁ hx₂

/-- Underlying `S`-algebra homomorphism of `baseChangeCenterToAlgHom` into `S ⊗[R] A`. -/
theorem baseChangeCenterToAlgHom_def :
    (Subalgebra.center S (S ⊗[R] A)).val.comp (baseChangeCenterToAlgHom (R := R) (S := S) (A := A))
      = Algebra.TensorProduct.map (AlgHom.id S S) (Subalgebra.center R A).val := by rfl

/-- Evaluating `baseChangeCenterToAlgHom` on a pure tensor `s ⊗ₜ[R] c` coerces to `s ⊗ₜ[R] (c : A)`.
-/
@[simp, grind =] theorem baseChangeCenterToAlgHom_tmul_coe (s : S) (c : Subalgebra.center R A) :
    ((baseChangeCenterToAlgHom (R := R) (S := S) (A := A) (s ⊗ₜ[R] c) :
        Subalgebra.center S (S ⊗[R] A)) : S ⊗[R] A) = s ⊗ₜ[R] (c : A) := by rfl

end BaseChangeCenterHom

section CenterLocalization
variable {R : Type*} [CommSemiring R] (U : Submonoid R) {S : Type*} [CommSemiring S] [Algebra R S]
  [IsLocalization U S] {A : Type*} [Semiring A] [Algebra R A]

private lemma baseChangeCenterToAlgHom_bijective
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    Function.Bijective (baseChangeCenterToAlgHom (R := R) (S := S) (A := A)) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u₁, c₁, rfl⟩ := exists_mk'_one_tmul_eq U x₁
    obtain ⟨u₂, c₂, rfl⟩ := exists_mk'_one_tmul_eq U x₂
    have hx' : IsLocalization.mk' S 1 u₁ ⊗ₜ[R] (c₁ : A) =
        IsLocalization.mk' S 1 u₂ ⊗ₜ[R] (c₂ : A) := by simpa using congrArg Subtype.val hx
    have hmul := congrArg (fun w : S ⊗[R] A ↦ algebraMap R S (u₁ * u₂ : U) • w) hx'
    have hleft : algebraMap R S (u₁ * u₂ : U) * IsLocalization.mk' S 1 u₁ = algebraMap R S u₂ := by
      rw [Submonoid.coe_mul, map_mul, mul_comm (algebraMap R S u₁), mul_assoc,
        IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self, mul_one]
    have hright : algebraMap R S (u₁ * u₂ : U) * IsLocalization.mk' S 1 u₂ = algebraMap R S u₁ := by
      rw [Submonoid.coe_mul, map_mul, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
        IsLocalization.mk'_self, mul_one]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, hleft,
      hright] at hmul
    have hmul' : (1 : S) ⊗ₜ[R] ((u₂ : R) • (c₁ : A)) = (1 : S) ⊗ₜ[R] ((u₁ : R) • (c₂ : A)) := by
      simpa [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] using hmul
    have hc_eq : (u₂ : R) • c₁ = (u₁ : R) • c₂ :=
      Subtype.ext (hU _ ((one_tmul_eq_one_tmul_iff U).mp hmul').choose_spec)
    calc
      IsLocalization.mk' S 1 u₁ ⊗ₜ[R] c₁
        = ((u₂ : R) • IsLocalization.mk' S 1 (u₁ * u₂)) ⊗ₜ[R] c₁ := by
          rw [smul_mk'_one_mul_right U u₁ u₂]
      _ = IsLocalization.mk' S 1 (u₁ * u₂) ⊗ₜ[R] ((u₂ : R) • c₁) := TensorProduct.smul_tmul _ _ _
      _ = IsLocalization.mk' S 1 (u₁ * u₂) ⊗ₜ[R] ((u₁ : R) • c₂) := by rw [hc_eq]
      _ = ((u₁ : R) • IsLocalization.mk' S 1 (u₂ * u₁)) ⊗ₜ[R] c₂ := by
          rw [mul_comm u₁ u₂, TensorProduct.smul_tmul]
      _ = IsLocalization.mk' S 1 u₂ ⊗ₜ[R] c₂ := by rw [smul_mk'_one_mul_right U u₂ u₁]
  · obtain ⟨u, a, hz⟩ := exists_mk'_one_tmul_eq U (z : S ⊗[R] A)
    have h1a_mem : (1 : S) ⊗ₜ[R] a ∈ Subalgebra.center S (S ⊗[R] A) := by
      have hsmul : algebraMap R S u • (z : S ⊗[R] A) = (1 : S) ⊗ₜ[R] a := by
        rw [hz, TensorProduct.smul_tmul', smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
          mul_one, IsLocalization.mk'_self]
      exact hsmul ▸ Subalgebra.smul_mem (Subalgebra.center S (S ⊗[R] A)) z.2 (algebraMap R S u)
    have ha : a ∈ Subalgebra.center R A := Subalgebra.mem_center_iff.mpr fun b ↦ by
      have hcomm := Subalgebra.mem_center_iff.mp h1a_mem ((1 : S) ⊗ₜ[R] b)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hcomm
      exact hU _ ((one_tmul_eq_one_tmul_iff U).mp hcomm).choose_spec
    exact ⟨IsLocalization.mk' S 1 u ⊗ₜ[R] ⟨a, ha⟩, Subtype.ext hz.symm⟩

/-- Canonical `S`-algebra isomorphism `S ⊗[R] Subalgebra.center R A ≃ₐ[S] Subalgebra.center S
(S ⊗[R] A)` when `S` is a localization of `R` at `U` and every `u ∈ U` acts injectively on `A`. -/
noncomputable def baseChangeCenterAlgEquivOfSMulInjective
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    S ⊗[R] Subalgebra.center R A ≃ₐ[S] Subalgebra.center S (S ⊗[R] A) :=
  AlgEquiv.ofBijective (baseChangeCenterToAlgHom (R := R) (S := S) (A := A))
    (baseChangeCenterToAlgHom_bijective U hU)

/-- Underlying `S`-algebra homomorphism of `baseChangeCenterAlgEquivOfSMulInjective`. -/
theorem baseChangeCenterAlgEquivOfSMulInjective_def
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    (baseChangeCenterAlgEquivOfSMulInjective (S := S) U hU :
      S ⊗[R] Subalgebra.center R A →ₐ[S] Subalgebra.center S (S ⊗[R] A)) =
      baseChangeCenterToAlgHom := by rfl

/-- Evaluating `baseChangeCenterAlgEquivOfSMulInjective` on a pure tensor `s ⊗ₜ[R] c` coerces to
`s ⊗ₜ[R] (c : A)`. -/
@[simp, grind =] theorem baseChangeCenterAlgEquivOfSMulInjective_tmul_coe
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) (s : S) (c : Subalgebra.center R A) :
    ((baseChangeCenterAlgEquivOfSMulInjective (S := S) U hU (s ⊗ₜ[R] c) :
        Subalgebra.center S (S ⊗[R] A)) : S ⊗[R] A) = s ⊗ₜ[R] (c : A) := by rfl

/-- If `A` is a finitely generated `R`-algebra and `S` is a localization of `R` at `U`, then every
`z ∈ Subalgebra.center S (S ⊗[R] A)` equals `IsLocalization.mk' S 1 w ⊗ₜ[R] (c : A)` for some
`w : U` and `c : Subalgebra.center R A`. -/
theorem exists_mk'_one_tmul_center_of_mem_center [Algebra.FiniteType R A] {z : S ⊗[R] A}
    (hz : z ∈ Subalgebra.center S (S ⊗[R] A)) :
    ∃ (w : U) (c : Subalgebra.center R A), z = IsLocalization.mk' S 1 w ⊗ₜ[R] (c : A) := by
  obtain ⟨X, hX⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨u, a, rfl⟩ := exists_mk'_one_tmul_eq U z
  have h1a_mem : (1 : S) ⊗ₜ[R] a ∈ Subalgebra.center S (S ⊗[R] A) := by
    have hsmul : algebraMap R S u • (IsLocalization.mk' S 1 u ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] a := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
        IsLocalization.mk'_self]
    exact hsmul ▸ Subalgebra.smul_mem (Subalgebra.center S (S ⊗[R] A)) hz (algebraMap R S u)
  have hex : ∀ x : X, ∃ v : U, (v : R) • ((x : A) * a) = (v : R) • (a * (x : A)) := fun x ↦ by
    have hcomm := Subalgebra.mem_center_iff.mp h1a_mem ((1 : S) ⊗ₜ[R] (x : A))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hcomm
    exact (one_tmul_eq_one_tmul_iff U).mp hcomm
  choose v hv using hex
  classical
  let vprod : U := ∏ x : X, v x
  have hc_mem : (vprod : R) • a ∈ Subalgebra.center R A := by
    rw [Subalgebra.mem_center_iff_forall_mem_of_adjoin_eq_top hX]
    intro x hx
    let xsub : X := ⟨x, hx⟩
    let w : U := ∏ y ∈ Finset.univ.erase xsub, v y
    have hvp : vprod = w * v xsub :=
      (Finset.mul_prod_erase Finset.univ v (Finset.mem_univ xsub)).symm.trans (mul_comm (v xsub) w)
    calc
      x * ((vprod : R) • a) = (w : R) • ((v xsub : R) • (x * a)) := by
        rw [hvp, Submonoid.coe_mul, mul_smul, mul_smul_comm, mul_smul_comm]
      _ = (w : R) • ((v xsub : R) • (a * x)) := by rw [hv xsub]
      _ = ((vprod : R) • a) * x := by
        rw [hvp, Submonoid.coe_mul, mul_smul, smul_mul_assoc, smul_mul_assoc]
  exact ⟨u * vprod, ⟨(vprod : R) • a, hc_mem⟩, by
    rw [← TensorProduct.smul_tmul, smul_mk'_one_mul_right U u vprod]⟩

end CenterLocalization
end IsLocalization

namespace Algebra.IsCentral
section ScalarLocalization
variable {R : Type*} [CommSemiring R] (U : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
  [IsLocalization U S] (A : Type*) [Semiring A] [Algebra R A]

private lemma tmul_algebraMap_mem_bot (s : S) (r : R) :
    s ⊗ₜ[R] algebraMap R A r ∈ (⊥ : Subalgebra S (S ⊗[R] A)) :=
  Algebra.mem_bot.mpr ⟨s * algebraMap R S r, by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    calc
      (s * algebraMap R S r) ⊗ₜ[R] (1 : A) = (r • s) ⊗ₜ[R] (1 : A) := by
        rw [Algebra.smul_def, mul_comm]
      _ = s ⊗ₜ[R] (r • (1 : A)) := TensorProduct.smul_tmul r s 1
      _ = s ⊗ₜ[R] algebraMap R A r := by rw [Algebra.algebraMap_eq_smul_one]⟩

/-- If `A` is a central `R`-algebra, `S` is a localization of `R` at `U`, and every `u ∈ U` acts
injectively on `A`, then `S ⊗[R] A` is central over `S`. -/
theorem localization_of_smul_injective [Algebra.IsCentral R A]
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    Algebra.IsCentral S (S ⊗[R] A) where
  out z hz := by
    obtain ⟨x, hx⟩ :=
      (IsLocalization.baseChangeCenterAlgEquivOfSMulInjective (S := S) U hU).surjective ⟨z, hz⟩
    have hmem : ∀ y : S ⊗[R] Subalgebra.center R A,
        ((IsLocalization.baseChangeCenterAlgEquivOfSMulInjective (S := S) U hU y :
          Subalgebra.center S (S ⊗[R] A)) : S ⊗[R] A) ∈ (⊥ : Subalgebra S (S ⊗[R] A)) := fun y ↦
      TensorProduct.inductionOn y
        (fun s c ↦ by
          obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out c.2)
          rw [IsLocalization.baseChangeCenterAlgEquivOfSMulInjective_tmul_coe, ← hr]
          exact tmul_algebraMap_mem_bot S A s r)
        fun _ _ hy₁ hy₂ ↦ by rw [map_add, Subalgebra.coe_add]; exact add_mem hy₁ hy₂
    have hval : ((IsLocalization.baseChangeCenterAlgEquivOfSMulInjective (S := S) U hU x :
        Subalgebra.center S (S ⊗[R] A)) : S ⊗[R] A) = z := congrArg Subtype.val hx
    exact hval ▸ hmem x

include U in
/-- If `A` is a finitely generated central `R`-algebra and `S` is a localization of `R` at `U`,
then `S ⊗[R] A` is central over `S` without any torsion-freeness assumption on `A`. -/
theorem localization_of_finiteType [Algebra.FiniteType R A] [Algebra.IsCentral R A] :
    Algebra.IsCentral S (S ⊗[R] A) where
  out z hz := by
    obtain ⟨w, c, rfl⟩ := IsLocalization.exists_mk'_one_tmul_center_of_mem_center U hz
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out c.2)
    exact hr ▸ tmul_algebraMap_mem_bot S A (IsLocalization.mk' S 1 w) r

include U in
/-- If `A` is a module-finite central `R`-algebra and `S` is a localization of `R` at `U`, then
`S ⊗[R] A` is central over `S`. -/
theorem localization_of_finite [Module.Finite R A] [Algebra.IsCentral R A] :
    Algebra.IsCentral S (S ⊗[R] A) := localization_of_finiteType U S A

end ScalarLocalization

/-! ### 3. Unit-retraction descent and central Ore localization -/

section RetractionDescent
variable {R : Type*} [CommSemiring R] (U : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
  [IsLocalization U S] {A : Type*} [Semiring A] [Algebra R A]

/-- Descent of centrality along localization via a unit retraction: if `S` is a localization of `R`
at `U`, every `u ∈ U` acts injectively on `A`, `φ : A →ₗ[R] R` satisfies `φ 1 = 1`, and `S ⊗[R] A`
is central over `S`, then `A` is central over `R`. -/
theorem of_localization_of_retraction [Algebra.IsCentral S (S ⊗[R] A)]
    (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) (φ : A →ₗ[R] R) (hφ : φ 1 = 1) :
    Algebra.IsCentral R A where
  out z hz := by
    have hzS : (1 : S) ⊗ₜ[R] z ∈ Subalgebra.center S (S ⊗[R] A) :=
      Subalgebra.mem_center_iff.mpr fun y ↦ TensorProduct.inductionOn y
        (fun s a ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, Subalgebra.mem_center_iff.mp hz a])
        fun _ _ hy₁ hy₂ ↦ by rw [add_mul, mul_add, hy₁, hy₂]
    obtain ⟨s, hs⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hzS)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply] at hs
    obtain ⟨⟨r, u⟩, hsu⟩ := IsLocalization.surj U s
    have hmul := congrArg (fun w : S ⊗[R] A ↦ algebraMap R S u • w) hs.symm
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (algebraMap R S u) s, hsu,
      mul_one] at hmul
    have hmul' : (1 : S) ⊗ₜ[R] ((u : R) • z) = (1 : S) ⊗ₜ[R] algebraMap R A r := by
      simpa [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] using hmul
    have huz : (u : R) • z = algebraMap R A r :=
      hU _ ((IsLocalization.one_tmul_eq_one_tmul_iff U).mp hmul').choose_spec
    have hr : r = (u : R) * φ z := by
      have happ := congrArg φ huz
      rw [LinearMap.map_smul, Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hφ,
        smul_eq_mul, smul_eq_mul, mul_one] at happ
      exact happ.symm
    have hcancel : (u : R) • z = (u : R) • algebraMap R A (φ z) := by
      rw [huz, hr, map_mul, Algebra.smul_def]
    exact Algebra.mem_bot.mpr ⟨φ z, (hU u hcancel).symm⟩

end RetractionDescent
end Algebra.IsCentral

namespace Algebra

/-- Equivalence of centrality under localization when every `u ∈ U` acts injectively on `A` and `A`
admits an `R`-linear unit retraction `φ : A →ₗ[R] R` with `φ 1 = 1`. -/
theorem isCentral_localization_iff_of_retraction {R : Type*} [CommSemiring R] (U : Submonoid R)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization U S] {A : Type*} [Semiring A]
    [Algebra R A] (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) (φ : A →ₗ[R] R)
    (hφ : φ 1 = 1) : Algebra.IsCentral S (S ⊗[R] A) ↔ Algebra.IsCentral R A :=
  ⟨fun _ ↦ Algebra.IsCentral.of_localization_of_retraction U S hU φ hφ,
    fun _ ↦ Algebra.IsCentral.localization_of_smul_injective U S A hU⟩

end Algebra

namespace OreLocalization
open _root_.OreLocalization
section CentralOreHelper
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (U : Submonoid R)

/-- Canonical central left `OreLocalization.OreSet` instance on `U.map (algebraMap R A)` induced by
`OreLocalization.oreSetMapAlgebraMap` (priority `< 100` so `OreLocalization.oreSetComm` remains
preferred on commutative `A`, with definitionally identical Ore data). -/
scoped instance (priority := 90) instOreSetMapAlgebraMap : OreSet (U.map (algebraMap R A)) :=
  oreSetMapAlgebraMap U

private lemma isUnit_includeRight_of_mem_map (s : U.map (algebraMap R A)) :
    IsUnit ((Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A) s) := by
  rcases s with ⟨_, u, hu, rfl⟩
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Localization U) (Localization U ⊗[R] A)]
  exact (IsLocalization.map_units (Localization U) ⟨u, hu⟩).map _

end CentralOreHelper

section CentralOreLocalization
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (U : Submonoid R)
  [OreSet (U.map (algebraMap R A))]

/-- Canonical ring homomorphism `Localization U →+* OreLocalization (U.map (algebraMap R A)) A`
sending `Localization.mk r u` to `algebraMap R A r /ₒ algebraMap R A u`. -/
def localizationToOreRingHom :
    Localization U →+* OreLocalization (U.map (algebraMap R A)) A :=
  universalHom (numeratorRingHom.comp (algebraMap R A))
    { toFun := fun u ↦ numeratorUnit ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩
      map_one' := Units.ext <| map_one (numeratorRingHom.comp (algebraMap R A))
      map_mul' := fun u₁ u₂ ↦
        Units.ext <| map_mul (numeratorRingHom.comp (algebraMap R A)) (u₁ : R) (u₂ : R) }
    fun _ ↦ rfl

/-- Explicit `OreLocalization.universalHom` presentation of `localizationToOreRingHom`. -/
theorem localizationToOreRingHom_def :
    localizationToOreRingHom (A := A) U =
      universalHom (numeratorRingHom.comp (algebraMap R A))
        { toFun := fun u ↦ numeratorUnit ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩
          map_one' := Units.ext <| map_one (numeratorRingHom.comp (algebraMap R A))
          map_mul' := fun u₁ u₂ ↦
            Units.ext <| map_mul (numeratorRingHom.comp (algebraMap R A)) (u₁ : R) (u₂ : R) }
        fun _ ↦ rfl := by rfl

/-- `localizationToOreRingHom U` maps `Localization.mk r u` to the central Ore fraction
`algebraMap R A r /ₒ ⟨algebraMap R A u, _⟩`. -/
@[simp, grind =] theorem localizationToOreRingHom_mk (r : R) (u : U) :
    localizationToOreRingHom (A := A) U (Localization.mk r u) =
      algebraMap R A r /ₒ ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩ := by
  set su : U.map (algebraMap R A) := ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩
  change (((numeratorUnit su)⁻¹ : Units _) : OreLocalization (U.map (algebraMap R A)) A) *
    numeratorRingHom (algebraMap R A r) = _
  change ((1 : A) /ₒ su) * (algebraMap R A r /ₒ (1 : U.map (algebraMap R A))) = _
  rw [OreLocalization.one_div_mul, one_mul]

/-- Elements in the image of `localizationToOreRingHom` commute with all elements of
`OreLocalization (U.map (algebraMap R A)) A`. -/
theorem localizationToOreRingHom_commutes (z : Localization U)
    (x : OreLocalization (U.map (algebraMap R A)) A) :
    Commute (localizationToOreRingHom U z) x := by
  induction z using Localization.induction_on with | _ p =>
  rcases p with ⟨r, u⟩
  induction x using OreLocalization.ind with | _ a s =>
  rw [Commute, SemiconjBy, localizationToOreRingHom_mk]
  set su : U.map (algebraMap R A) := ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩
  have hcs (b : A) : (s : A) * b = b * (s : A) :=
    (Submonoid.mem_center_iff.mp (Submonoid.map_algebraMap_le_center U s.2) b).symm
  have hcsu (b : A) : (su : A) * b = b * (su : A) :=
    (Submonoid.mem_center_iff.mp (Submonoid.map_algebraMap_le_center U su.2) b).symm
  rw [oreDiv_mul_char (algebraMap R A r) a su s (algebraMap R A r) s (hcs _),
    oreDiv_mul_char a (algebraMap R A r) s su a su (hcsu _), Algebra.commutes,
    show s * su = su * s from Subtype.ext (hcs su)]

/-- Canonical `Localization U`-algebra structure on `OreLocalization (U.map (algebraMap R A)) A`. -/
scoped instance instAlgebraLocalizationMapAlgebraMap :
    Algebra (Localization U) (OreLocalization (U.map (algebraMap R A)) A) :=
  RingHom.toAlgebra' (localizationToOreRingHom U) fun z x ↦ localizationToOreRingHom_commutes U z x

/-- Scalar-tower compatibility on `OreLocalization (U.map (algebraMap R A)) A`. -/
scoped instance instIsScalarTowerLocalizationMapAlgebraMap :
    IsScalarTower R (Localization U) (OreLocalization (U.map (algebraMap R A)) A) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change numeratorRingHom (algebraMap R A r) = localizationToOreRingHom U (Localization.mk r 1)
    rw [localizationToOreRingHom_mk, numeratorRingHom_apply]
    exact congrArg (algebraMap R A r /ₒ ·) (Subtype.ext (by simp))

private noncomputable def tensorToOreAlgHom :
    Localization U ⊗[R] A →ₐ[Localization U] OreLocalization (U.map (algebraMap R A)) A :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (Localization U) (OreLocalization (U.map (algebraMap R A)) A))
    { toRingHom := numeratorRingHom, commutes' := fun _ ↦ rfl } fun z a ↦ by
      rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left z (numeratorRingHom a)

private lemma tensorToOreAlgHom_tmul (z : Localization U) (a : A) :
    tensorToOreAlgHom U (z ⊗ₜ[R] a) = z • numeratorRingHom a := by
  rw [tensorToOreAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]; rfl

private noncomputable def oreToTensorRingHom :
    OreLocalization (U.map (algebraMap R A)) A →+* Localization U ⊗[R] A :=
  universalHom (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A).toRingHom
    { toFun := fun s ↦ (isUnit_includeRight_of_mem_map U s).unit
      map_one' := Units.ext
        (map_one (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A))
      map_mul' := fun s₁ s₂ ↦ Units.ext
        (map_mul (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A)
          (s₁ : A) (s₂ : A)) }
    fun s ↦ ((isUnit_includeRight_of_mem_map U s).unit_spec).symm

private lemma oreToTensorRingHom_oreDiv (a : A) (u : U) :
    oreToTensorRingHom U (a /ₒ ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩) =
      Localization.mk 1 u ⊗ₜ[R] a := by
  rw [oreToTensorRingHom, universalHom_apply]
  set s : U.map (algebraMap R A) := ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩
  have hu := isUnit_includeRight_of_mem_map U s
  refine (Units.mul_right_inj hu.unit).mp ?_
  have h1 : (hu.unit : Localization U ⊗[R] A) *
      (((hu.unit⁻¹ : Units _) : Localization U ⊗[R] A) *
        (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A) a) =
      (1 : Localization U) ⊗ₜ[R] a := by rw [← mul_assoc, Units.mul_inv, one_mul]; rfl
  have h2 : (hu.unit : Localization U ⊗[R] A) * (Localization.mk 1 u ⊗ₜ[R] a) =
      (1 : Localization U) ⊗ₜ[R] a := by
    rw [hu.unit_spec]
    have hs : (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization U ⊗[R] A) s =
        algebraMap R (Localization U) u ⊗ₜ[R] (1 : A) := by
      change (1 : Localization U) ⊗ₜ[R] algebraMap R A u = _
      rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
    rw [hs, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Localization.mk_eq_mk',
      IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self]
  exact h1.trans h2.symm

private lemma oreToTensor_comp_tensorToOre (x : Localization U ⊗[R] A) :
    oreToTensorRingHom U (tensorToOreAlgHom U x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    induction z using Localization.induction_on with | _ p =>
    rcases p with ⟨r, u⟩
    rw [tensorToOreAlgHom_tmul, Algebra.smul_def]
    change oreToTensorRingHom U (localizationToOreRingHom U (Localization.mk r u) * (a /ₒ 1)) =
      Localization.mk r u ⊗ₜ[R] a
    rw [localizationToOreRingHom_mk, mul_div_one, oreToTensorRingHom_oreDiv]
    calc
      Localization.mk 1 u ⊗ₜ[R] (algebraMap R A r * a) = Localization.mk 1 u ⊗ₜ[R] (r • a) := by
        rw [Algebra.smul_def]
      _ = (r • Localization.mk 1 u) ⊗ₜ[R] a := (TensorProduct.smul_tmul r _ a).symm
      _ = Localization.mk r u ⊗ₜ[R] a := by rw [Localization.smul_mk, smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma tensorToOre_comp_oreToTensor (x : OreLocalization (U.map (algebraMap R A)) A) :
    tensorToOreAlgHom U (oreToTensorRingHom U x) = x := by
  induction x using OreLocalization.ind with | _ a s =>
  rcases s with ⟨_, u, hu, rfl⟩
  rw [oreToTensorRingHom_oreDiv (u := ⟨u, hu⟩), tensorToOreAlgHom_tmul, Algebra.smul_def]
  change localizationToOreRingHom U (Localization.mk 1 ⟨u, hu⟩) * (a /ₒ 1) = _
  rw [localizationToOreRingHom_mk, mul_div_one, map_one, one_mul]

/-- Explicit `(Localization U)`-algebra isomorphism between the central left Ore localization
`OreLocalization (U.map (algebraMap R A)) A` and `Localization U ⊗[R] A`, sending
`a /ₒ ⟨algebraMap R A u, _⟩` to `Localization.mk 1 u ⊗ₜ[R] a`. -/
noncomputable def localizationTensorAlgEquiv :
    OreLocalization (U.map (algebraMap R A)) A ≃ₐ[Localization U] Localization U ⊗[R] A :=
  AlgEquiv.ofAlgHom
    { toRingHom := oreToTensorRingHom U
      commutes' := fun z ↦ by
        have h := oreToTensor_comp_tensorToOre U
          (algebraMap (Localization U) (Localization U ⊗[R] A) z)
        rwa [AlgHom.commutes] at h }
    (tensorToOreAlgHom U)
    (AlgHom.ext (oreToTensor_comp_tensorToOre U)) (AlgHom.ext (tensorToOre_comp_oreToTensor U))

/-- Characterization of `(localizationTensorAlgEquiv U).symm` via `Algebra.TensorProduct.lift`. -/
theorem localizationTensorAlgEquiv_def :
    ((localizationTensorAlgEquiv (A := A) U).symm :
      Localization U ⊗[R] A →ₐ[Localization U] OreLocalization (U.map (algebraMap R A)) A) =
      Algebra.TensorProduct.lift
        (Algebra.ofId (Localization U) (OreLocalization (U.map (algebraMap R A)) A))
        { toRingHom := numeratorRingHom, commutes' := fun _ ↦ rfl } fun z a ↦ by
          rw [Algebra.ofId_apply]
          exact Algebra.commute_algebraMap_left z (numeratorRingHom a) := by rfl

/-- Forward action of `localizationTensorAlgEquiv U` on a central Ore fraction
`a /ₒ ⟨algebraMap R A u, _⟩`. -/
@[simp, grind =] theorem localizationTensorAlgEquiv_oreDiv (a : A) (u : U) :
    localizationTensorAlgEquiv U (a /ₒ ⟨algebraMap R A u, Submonoid.mem_map_of_mem _ u.2⟩) =
      Localization.mk 1 u ⊗ₜ[R] a := oreToTensorRingHom_oreDiv U a u

/-- Inverse action of `localizationTensorAlgEquiv U` on a pure tensor `z ⊗ₜ[R] a`. -/
@[simp, grind =] theorem localizationTensorAlgEquiv_symm_tmul (z : Localization U) (a : A) :
    (localizationTensorAlgEquiv U).symm (z ⊗ₜ[R] a) = z • numeratorRingHom a :=
  tensorToOreAlgHom_tmul U z a

end CentralOreLocalization
end OreLocalization

namespace Algebra.IsCentral
section CentralOreCentrality
open scoped PaperLib.OreLocalization
variable {R : Type*} [CommSemiring R] (U : Submonoid R) (A : Type*) [Semiring A] [Algebra R A]

/-- If `A` is a finitely generated central `R`-algebra, then `OreLocalization (U.map (algebraMap R
A)) A` is central over `Localization U`. -/
theorem oreLocalization_of_finiteType [OreLocalization.OreSet (U.map (algebraMap R A))]
    [Algebra.FiniteType R A] [Algebra.IsCentral R A] :
    Algebra.IsCentral (Localization U) (OreLocalization (U.map (algebraMap R A)) A) :=
  let _ := localization_of_finiteType U (Localization U) A
  Algebra.IsCentral.of_algEquiv' (Localization U)
    (OreLocalization.localizationTensorAlgEquiv U).symm

/-- If `A` is a central `R`-algebra and every `u ∈ U` acts injectively on `A`, then
`OreLocalization (U.map (algebraMap R A)) A` is central over `Localization U`. -/
theorem oreLocalization_of_smul_injective [OreLocalization.OreSet (U.map (algebraMap R A))]
    [Algebra.IsCentral R A] (hU : ∀ u : U, Function.Injective ((u : R) • · : A → A)) :
    Algebra.IsCentral (Localization U) (OreLocalization (U.map (algebraMap R A)) A) :=
  let _ := localization_of_smul_injective U (Localization U) A hU
  Algebra.IsCentral.of_algEquiv' (Localization U)
    (OreLocalization.localizationTensorAlgEquiv U).symm

end CentralOreCentrality
end Algebra.IsCentral

/-! ### 4. Infinitely-generated torsion counterexample to localization centrality -/

namespace Algebra

/-- The `2`-primary torsion direct sum `⨁ n : ℕ, ZMod (2 ^ (2 * n + 2))` underlying
`Algebra.TorsionTriangular`. -/
abbrev TorsionBimodule : Type := DirectSum ℕ fun n ↦ ZMod (2 ^ (2 * n + 2))

private def dualLeftFactor (x : DualNumber ℤ) (n : ℕ) : ZMod (2 ^ (2 * n + 2)) :=
  (x.fst : ZMod (2 ^ (2 * n + 2))) +
    (x.snd : ZMod (2 ^ (2 * n + 2))) * (2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2)))

private lemma dualLeftFactor_add (x₁ x₂ : DualNumber ℤ) (n : ℕ) :
    dualLeftFactor (x₁ + x₂) n = dualLeftFactor x₁ n + dualLeftFactor x₂ n := by
  simp only [dualLeftFactor, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Int.cast_add]; ring

private lemma dualLeftFactor_mul (x₁ x₂ : DualNumber ℤ) (n : ℕ) :
    dualLeftFactor (x₁ * x₂) n = dualLeftFactor x₁ n * dualLeftFactor x₂ n := by
  simp only [dualLeftFactor, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, Int.cast_add, Int.cast_mul]
  have hsq :
      ((2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2))) * (2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2)))) = 0 := by
    rw [← pow_add, show n + 1 + (n + 1) = 2 * n + 2 by omega]
    exact_mod_cast ZMod.natCast_self (2 ^ (2 * n + 2))
  have hring :
      ((x₁.fst : ZMod (2 ^ (2 * n + 2))) + (x₁.snd : ZMod (2 ^ (2 * n + 2))) * 2 ^ (n + 1)) *
        ((x₂.fst : ZMod (2 ^ (2 * n + 2))) + (x₂.snd : ZMod (2 ^ (2 * n + 2))) * 2 ^ (n + 1)) =
      (x₁.fst : ZMod (2 ^ (2 * n + 2))) * x₂.fst + (x₁.fst * x₂.snd + x₁.snd * x₂.fst) * 2 ^ (n + 1)
        + x₁.snd * x₂.snd * ((2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2))) * 2 ^ (n + 1)) := by ring
  rw [hring, hsq, mul_zero, add_zero]

/-- Additive endomorphism of `Algebra.TorsionBimodule` giving the left action of
`x : DualNumber ℤ`, multiplying coordinate `n` by `x.fst + x.snd * 2 ^ (n + 1)`. -/
def dualLeftAct (x : DualNumber ℤ) : TorsionBimodule →+ TorsionBimodule :=
  DirectSum.map fun n ↦
    { toFun := fun v ↦ dualLeftFactor x n * v, map_zero' := mul_zero _, map_add' := mul_add _ }

/-- Explicit coordinatewise `DirectSum.map` presentation of `Algebra.dualLeftAct`. -/
theorem dualLeftAct_def (x : DualNumber ℤ) :
    dualLeftAct x = DirectSum.map fun n ↦
      { toFun := fun v ↦
          ((x.fst : ZMod (2 ^ (2 * n + 2))) +
            (x.snd : ZMod (2 ^ (2 * n + 2))) * (2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2)))) * v
        map_zero' := mul_zero _, map_add' := mul_add _ } := by rfl

/-- Coordinate evaluation of `Algebra.dualLeftAct x m` at index `n : ℕ`. -/
@[simp, grind =] theorem dualLeftAct_apply (x : DualNumber ℤ) (m : TorsionBimodule) (n : ℕ) :
    dualLeftAct x m n =
      ((x.fst : ZMod (2 ^ (2 * n + 2))) +
        (x.snd : ZMod (2 ^ (2 * n + 2))) * (2 ^ (n + 1) : ZMod (2 ^ (2 * n + 2)))) * m n := by rfl

/-- Infinitely generated triangular `ℤ`-algebra `DualNumber ℤ × ℤ × (⨁ n, ZMod (2 ^ (2 * n + 2)))`
with multiplication `(x₁, c₁, m₁) * (x₂, c₂, m₂) = (x₁ * x₂, c₁ * c₂, x₁ • m₂ + c₂ • m₁)`, which is
central over `ℤ` yet fails to remain central after localizing at `2` (in particular over `ℚ`). -/
@[ext] structure TorsionTriangular where
  /-- Upper-left dual-integer coordinate in `DualNumber ℤ`. -/
  fst : DualNumber ℤ
  /-- Lower-right integer coordinate in `ℤ`. -/
  snd : ℤ
  /-- Strictly upper-triangular `2`-primary torsion bimodule coordinate in `TorsionBimodule`. -/
  trd : TorsionBimodule

namespace TorsionTriangular

/-- Zero `(0, 0, 0)` on `Algebra.TorsionTriangular`. -/
instance instZero : Zero TorsionTriangular := ⟨⟨0, 0, 0⟩⟩

/-- Identity `(1, 1, 0)` on `Algebra.TorsionTriangular`. -/
instance instOne : One TorsionTriangular := ⟨⟨1, 1, 0⟩⟩

/-- Coordinatewise addition on `Algebra.TorsionTriangular`. -/
instance instAdd : Add TorsionTriangular :=
  ⟨fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd, a.trd + b.trd⟩⟩

/-- Coordinatewise negation on `Algebra.TorsionTriangular`. -/
instance instNeg : Neg TorsionTriangular := ⟨fun a ↦ ⟨-a.fst, -a.snd, -a.trd⟩⟩

/-- Coordinatewise subtraction on `Algebra.TorsionTriangular`. -/
instance instSub : Sub TorsionTriangular :=
  ⟨fun a b ↦ ⟨a.fst - b.fst, a.snd - b.snd, a.trd - b.trd⟩⟩

/-- Coordinatewise `ℕ`-scalar action on `Algebra.TorsionTriangular`. -/
instance instSMulNat : SMul ℕ TorsionTriangular := ⟨fun n a ↦ ⟨n • a.fst, n • a.snd, n • a.trd⟩⟩

/-- Coordinatewise `ℤ`-scalar action on `Algebra.TorsionTriangular`. -/
instance instSMulInt : SMul ℤ TorsionTriangular := ⟨fun r a ↦ ⟨r • a.fst, r • a.snd, r • a.trd⟩⟩

/-- Triangular multiplication on `Algebra.TorsionTriangular`. -/
instance instMul : Mul TorsionTriangular :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.snd * b.snd, dualLeftAct a.fst b.trd + b.snd • a.trd⟩⟩

/-- Natural-number cast `n ↦ (n, n, 0)` on `Algebra.TorsionTriangular`. -/
instance instNatCast : NatCast TorsionTriangular := ⟨fun n ↦ ⟨n, n, 0⟩⟩

/-- Integer cast `r ↦ (r, r, 0)` on `Algebra.TorsionTriangular`. -/
instance instIntCast : IntCast TorsionTriangular := ⟨fun r ↦ ⟨r, r, 0⟩⟩

/-- Upper-left coordinate of `0 : TorsionTriangular`. -/
@[simp, grind =] theorem zero_fst : (0 : TorsionTriangular).fst = 0 := by rfl

/-- Lower-right coordinate of `0 : TorsionTriangular`. -/
@[simp, grind =] theorem zero_snd : (0 : TorsionTriangular).snd = 0 := by rfl

/-- Bimodule coordinate of `0 : TorsionTriangular`. -/
@[simp, grind =] theorem zero_trd : (0 : TorsionTriangular).trd = 0 := by rfl

/-- Upper-left coordinate of `1 : TorsionTriangular`. -/
@[simp, grind =] theorem one_fst : (1 : TorsionTriangular).fst = 1 := by rfl

/-- Lower-right coordinate of `1 : TorsionTriangular`. -/
@[simp, grind =] theorem one_snd : (1 : TorsionTriangular).snd = 1 := by rfl

/-- Bimodule coordinate of `1 : TorsionTriangular`. -/
@[simp, grind =] theorem one_trd : (1 : TorsionTriangular).trd = 0 := by rfl

/-- Upper-left coordinate of `a + b` in `TorsionTriangular`. -/
@[simp, grind =] theorem add_fst (a b : TorsionTriangular) : (a + b).fst = a.fst + b.fst := by rfl

/-- Lower-right coordinate of `a + b` in `TorsionTriangular`. -/
@[simp, grind =] theorem add_snd (a b : TorsionTriangular) : (a + b).snd = a.snd + b.snd := by rfl

/-- Bimodule coordinate of `a + b` in `TorsionTriangular`. -/
@[simp, grind =] theorem add_trd (a b : TorsionTriangular) : (a + b).trd = a.trd + b.trd := by rfl

/-- Upper-left coordinate of `a * b` in `TorsionTriangular`. -/
@[simp, grind =] theorem mul_fst (a b : TorsionTriangular) : (a * b).fst = a.fst * b.fst := by rfl

/-- Lower-right coordinate of `a * b` in `TorsionTriangular`. -/
@[simp, grind =] theorem mul_snd (a b : TorsionTriangular) : (a * b).snd = a.snd * b.snd := by rfl

/-- Bimodule coordinate of `a * b` in `TorsionTriangular`. -/
@[simp, grind =] theorem mul_trd (a b : TorsionTriangular) :
    (a * b).trd = dualLeftAct a.fst b.trd + b.snd • a.trd := by rfl

/-- Associative unital `Ring` structure on `Algebra.TorsionTriangular` (also supplying its canonical
`Algebra ℤ` structure `r ↦ (algebraMap ℤ _ r, r, 0)`). -/
instance instRing : Ring TorsionTriangular where
  add_assoc _ _ _ := TorsionTriangular.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TorsionTriangular.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := TorsionTriangular.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := TorsionTriangular.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  nsmul n a := n • a; zsmul r a := r • a; natCast n := n; intCast r := r
  nsmul_zero _ := TorsionTriangular.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := TorsionTriangular.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := TorsionTriangular.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := TorsionTriangular.ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TorsionTriangular.ext (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  natCast_zero := TorsionTriangular.ext Nat.cast_zero rfl rfl
  natCast_succ n := TorsionTriangular.ext (Nat.cast_succ n) rfl (zero_add 0).symm
  intCast_ofNat n := TorsionTriangular.ext (Int.cast_natCast n) rfl rfl
  intCast_negSucc n := TorsionTriangular.ext (Int.cast_negSucc n) rfl neg_zero.symm
  sub_eq_add_neg _ _ :=
    TorsionTriangular.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ :=
    TorsionTriangular.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  left_distrib _ _ _ := TorsionTriangular.ext (mul_add _ _ _) (mul_add _ _ _) <| DirectSum.ext
    fun _ ↦ by simp only [mul_trd, add_trd, add_snd, DirectSum.add_apply, DirectSum.smul_apply,
      dualLeftAct_apply, zsmul_eq_mul, Int.cast_add]; ring
  right_distrib a b _ := TorsionTriangular.ext (add_mul _ _ _) (add_mul _ _ _) <| DirectSum.ext
    fun n ↦ by
      have hadd := dualLeftFactor_add a.fst b.fst n; simp only [dualLeftFactor] at hadd
      simp only [mul_trd, add_trd, add_fst, DirectSum.add_apply, DirectSum.smul_apply,
        dualLeftAct_apply, zsmul_eq_mul, hadd]; ring
  zero_mul _ := TorsionTriangular.ext (zero_mul _) (zero_mul _) <| DirectSum.ext fun _ ↦ by simp
  mul_zero _ := TorsionTriangular.ext (mul_zero _) (mul_zero _) <| DirectSum.ext fun _ ↦ by simp
  mul_assoc a b _ := TorsionTriangular.ext (mul_assoc _ _ _) (mul_assoc _ _ _) <| DirectSum.ext
    fun n ↦ by
      have hmul := dualLeftFactor_mul a.fst b.fst n; simp only [dualLeftFactor] at hmul
      simp only [mul_trd, mul_fst, mul_snd, DirectSum.add_apply, DirectSum.smul_apply,
        dualLeftAct_apply, zsmul_eq_mul, Int.cast_mul, hmul]; ring
  one_mul _ := TorsionTriangular.ext (one_mul _) (one_mul _) <| DirectSum.ext fun _ ↦ by simp
  mul_one _ := TorsionTriangular.ext (mul_one _) (mul_one _) <| DirectSum.ext fun _ ↦ by simp

/-- Upper-left coordinate of the integer cast `(r : TorsionTriangular)`. -/
@[simp, grind =] theorem intCast_fst (r : ℤ) : (r : TorsionTriangular).fst = r := by rfl

/-- Lower-right coordinate of the integer cast `(r : TorsionTriangular)`. -/
@[simp, grind =] theorem intCast_snd (r : ℤ) : (r : TorsionTriangular).snd = r := by rfl

/-- Bimodule coordinate of the integer cast `(r : TorsionTriangular)`. -/
@[simp, grind =] theorem intCast_trd (r : ℤ) : (r : TorsionTriangular).trd = 0 := by rfl

/-- Upper-left coordinate of `r • a` in `TorsionTriangular` for `r : ℤ`. -/
@[grind =] theorem smul_int_fst (r : ℤ) (a : TorsionTriangular) : (r • a).fst = r • a.fst := by rfl

/-- Lower-right coordinate of `r • a` in `TorsionTriangular` for `r : ℤ`. -/
@[grind =] theorem smul_int_snd (r : ℤ) (a : TorsionTriangular) : (r • a).snd = r • a.snd := by rfl

/-- Bimodule coordinate of `r • a` in `TorsionTriangular` for `r : ℤ`. -/
@[grind =] theorem smul_int_trd (r : ℤ) (a : TorsionTriangular) : (r • a).trd = r • a.trd := by rfl

/-- Explicit coordinate formula for `algebraMap ℤ TorsionTriangular r`. -/
@[grind =] theorem algebraMap_int_apply (r : ℤ) :
    algebraMap ℤ TorsionTriangular r = ⟨algebraMap ℤ (DualNumber ℤ) r, r, 0⟩ := by rfl

/-- `Algebra.TorsionTriangular` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial TorsionTriangular :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg snd h)⟩⟩

/-- `ℤ` acts faithfully on `Algebra.TorsionTriangular`. -/
instance instFaithfulSMulInt : FaithfulSMul ℤ TorsionTriangular :=
  (faithfulSMul_iff_algebraMap_injective ℤ TorsionTriangular).mpr fun _ _ h ↦ congrArg snd h

private lemma eq_zero_of_forall_two_pow_dvd {z : ℤ} (h : ∀ n : ℕ, (2 : ℤ) ^ (n + 1) ∣ z) :
    z = 0 := by
  by_contra hz
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    (by simpa using Int.natAbs_dvd_natAbs.mpr (h z.natAbs) : (2 : ℕ) ^ (z.natAbs + 1) ∣ z.natAbs)
  have hlt := Nat.lt_trans z.natAbs.lt_two_pow_self
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  omega

/-- Exact characterization of `Subalgebra.center ℤ Algebra.TorsionTriangular`: `z` is central iff
`z = algebraMap ℤ TorsionTriangular r` (`= (r, r, 0)`) for some `r : ℤ`. -/
theorem mem_center_int_iff {z : TorsionTriangular} :
    z ∈ Subalgebra.center ℤ TorsionTriangular ↔ ∃ r : ℤ, z = algebraMap ℤ TorsionTriangular r := by
  refine ⟨fun hz ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ Subalgebra.algebraMap_mem _ r⟩
  rw [Subalgebra.mem_center_iff] at hz
  have hm : z.trd = 0 := DirectSum.ext fun n ↦ by
    simpa [DirectSum.smul_apply] using congrArg (fun w : TorsionTriangular ↦ w.trd n) (hz ⟨1, 0, 0⟩)
  have hcong (n : ℕ) :
      ((2 ^ (2 * n + 2) : ℕ) : ℤ) ∣ (z.fst.fst - z.snd) + 2 ^ (n + 1) * z.fst.snd := by
    let δ : TorsionBimodule := DirectSum.of (fun k ↦ ZMod (2 ^ (2 * k + 2))) n 1
    have hδ := congrArg (fun w : TorsionTriangular ↦ w.trd n) (hz ⟨0, 0, δ⟩)
    simp only [mul_trd, DirectSum.add_apply, DirectSum.smul_apply, dualLeftAct_apply, hm,
      DirectSum.zero_apply, mul_zero, zero_add, zero_smul, add_zero, δ, DirectSum.of_eq_same,
      mul_one, zsmul_eq_mul] at hδ
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hrew : (z.fst.fst : ZMod (2 ^ (2 * n + 2))) - z.snd + 2 ^ (n + 1) * z.fst.snd =
        (z.fst.fst + z.fst.snd * 2 ^ (n + 1)) - z.snd := by ring
    rw [hrew, ← hδ, sub_self]
  have hac : z.fst.fst = z.snd := sub_eq_zero.mp <| eq_zero_of_forall_two_pow_dvd fun n ↦
    (dvd_add_left (dvd_mul_right ((2 : ℤ) ^ (n + 1)) z.fst.snd)).mp <|
      dvd_trans (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega)) (hcong n)
  have hb : z.fst.snd = 0 := eq_zero_of_forall_two_pow_dvd fun n ↦ by
    have hdvd := hcong n
    rw [Nat.cast_pow, Nat.cast_ofNat, hac, sub_self, zero_add,
      show 2 * n + 2 = (n + 1) + (n + 1) by omega, pow_add] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero (n + 1) (by decide : (2 : ℤ) ≠ 0))).mp hdvd
  exact ⟨z.snd, TorsionTriangular.ext (TrivSqZeroExt.ext hac hb) rfl hm⟩

/-- `Algebra.TorsionTriangular` is a central `ℤ`-algebra. -/
instance instIsCentralInt : Algebra.IsCentral ℤ TorsionTriangular where
  out _ hz := let ⟨r, hr⟩ := mem_center_int_iff.mp hz; Algebra.mem_bot.mpr ⟨r, hr.symm⟩

private lemma exists_two_pow_smul_eq_zero (m : TorsionBimodule) :
    ∃ k : ℕ, ((2 : ℤ) ^ k) • m = 0 := by
  refine DirectSum.induction_on m ⟨0, by simp⟩ (fun n v ↦ ⟨2 * n + 2, ?_⟩) ?_
  · ext j; by_cases hjn : j = n
    · subst hjn
      simp only [DirectSum.smul_apply, DirectSum.of_eq_same, DirectSum.zero_apply, zsmul_eq_mul]
      have hz : (((2 : ℤ) ^ (2 * j + 2) : ℤ) : ZMod (2 ^ (2 * j + 2))) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ (2 * j + 2))
      rw [hz, zero_mul]
    · simp only [DirectSum.smul_apply,
        DirectSum.of_eq_of_ne (β := fun k ↦ ZMod (2 ^ (2 * k + 2))) n j v hjn, smul_zero,
        DirectSum.zero_apply]
  · rintro m₁ m₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, by
      rw [smul_add, pow_add, mul_comm ((2 : ℤ) ^ k₁), mul_smul, hk₁, smul_zero, mul_comm, mul_smul,
        hk₂, smul_zero, add_zero]⟩

/-- When `(2 : S)` is invertible in `S`, every `s ⊗ₜ[ℤ] ⟨0, 0, m⟩` vanishes in
`S ⊗[ℤ] Algebra.TorsionTriangular`. -/
theorem tmul_zero_zero_trd_eq_zero {S : Type*} [CommRing S] (h2 : IsUnit (2 : S)) (s : S)
    (m : TorsionBimodule) : s ⊗ₜ[ℤ] (⟨0, 0, m⟩ : TorsionTriangular) = 0 := by
  obtain ⟨k, hk⟩ := exists_two_pow_smul_eq_zero m
  obtain ⟨u, hu⟩ := h2.pow k
  have hu_pow : (u : S) = (((2 : ℤ) ^ k : ℤ) : S) := by rw [hu, Int.cast_pow, Int.cast_ofNat]
  have hsmul : ((2 : ℤ) ^ k) • (⟨0, 0, m⟩ : TorsionTriangular) = 0 :=
    TorsionTriangular.ext (smul_zero _) (smul_zero _) hk
  calc
    s ⊗ₜ[ℤ] (⟨0, 0, m⟩ : TorsionTriangular)
      = (s * ((u⁻¹ : Sˣ) * (u : S))) ⊗ₜ[ℤ] ⟨0, 0, m⟩ := by simp
    _ = (((2 : ℤ) ^ k) • (s * (u⁻¹ : Sˣ))) ⊗ₜ[ℤ] ⟨0, 0, m⟩ := by
        rw [hu_pow, ← mul_assoc, mul_comm _ (((2 : ℤ) ^ k : ℤ) : S), ← zsmul_eq_mul]
    _ = (s * (u⁻¹ : Sˣ)) ⊗ₜ[ℤ] (((2 : ℤ) ^ k) • ⟨0, 0, m⟩) := TensorProduct.smul_tmul _ _ _
    _ = 0 := by rw [hsmul, TensorProduct.tmul_zero]

/-- Over any localization `S` of `ℤ` at a submonoid `U` containing `2`, every `s ⊗ₜ[ℤ] ⟨0, 0, m⟩`
vanishes in `S ⊗[ℤ] Algebra.TorsionTriangular`. -/
theorem tmul_zero_zero_trd_eq_zero_of_isLocalization {U : Submonoid ℤ} {S : Type*} [CommRing S]
    [IsLocalization U S] (h2 : (2 : ℤ) ∈ U) (s : S) (m : TorsionBimodule) :
    s ⊗ₜ[ℤ] (⟨0, 0, m⟩ : TorsionTriangular) = 0 :=
  tmul_zero_zero_trd_eq_zero (by simpa using IsLocalization.map_units S (⟨2, h2⟩ : U)) s m

/-- Canonical `S`-algebra homomorphism `S ⊗[ℤ] Algebra.TorsionTriangular →ₐ[S]
(S ⊗[ℤ] DualNumber ℤ) × S` projecting away from `Algebra.TorsionBimodule`. -/
noncomputable def baseChangeToProdAlgHom (S : Type*) [CommRing S] :
    S ⊗[ℤ] TorsionTriangular →ₐ[S] (S ⊗[ℤ] DualNumber ℤ) × S :=
  AlgHom.prod
    (Algebra.TensorProduct.map (AlgHom.id S S)
      { toFun := fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
        map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl })
    ((Algebra.TensorProduct.rid ℤ S S).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id S S)
      { toFun := snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
        map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }))

/-- Explicit `AlgHom.prod` presentation of `baseChangeToProdAlgHom`. -/
theorem baseChangeToProdAlgHom_def (S : Type*) [CommRing S] :
    baseChangeToProdAlgHom S = AlgHom.prod
      (Algebra.TensorProduct.map (AlgHom.id S S)
        { toFun := fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
          map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl })
      ((Algebra.TensorProduct.rid ℤ S S).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id S S)
        { toFun := snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
          map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl })) := by rfl

/-- Evaluating `baseChangeToProdAlgHom S` on a pure tensor `s ⊗ₜ[ℤ] a`. -/
@[simp, grind =] theorem baseChangeToProdAlgHom_tmul (S : Type*) [CommRing S] (s : S)
    (a : TorsionTriangular) :
    baseChangeToProdAlgHom S (s ⊗ₜ[ℤ] a) = (s ⊗ₜ[ℤ] a.fst, a.snd • s) :=
  by refine Prod.ext rfl (by simp [baseChangeToProdAlgHom, mul_comm, zsmul_eq_mul])

private noncomputable def prodToBaseChangeLinearMap (S : Type*) [CommRing S] :
    (S ⊗[ℤ] DualNumber ℤ) × S →ₗ[S] S ⊗[ℤ] TorsionTriangular :=
  LinearMap.coprod
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S)
      { toFun := fun d : DualNumber ℤ ↦ (⟨d, 0, 0⟩ : TorsionTriangular)
        map_add' := fun _ _ ↦ TorsionTriangular.ext rfl (add_zero 0).symm (add_zero 0).symm
        map_smul' := fun r _ ↦ TorsionTriangular.ext rfl (smul_zero r).symm (smul_zero r).symm })
    (LinearMap.toSpanSingleton S _ ((1 : S) ⊗ₜ[ℤ] (⟨0, 1, 0⟩ : TorsionTriangular)))

/-- Explicit `S`-algebra isomorphism `S ⊗[ℤ] Algebra.TorsionTriangular ≃ₐ[S]
(S ⊗[ℤ] DualNumber ℤ) × S` whenever `(2 : S)` is invertible in the commutative ring `S`. -/
noncomputable def baseChangeAlgEquivOfIsUnitTwo (S : Type*) [CommRing S] (h2 : IsUnit (2 : S)) :
    S ⊗[ℤ] TorsionTriangular ≃ₐ[S] (S ⊗[ℤ] DualNumber ℤ) × S :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (baseChangeToProdAlgHom S).toLinearMap (prodToBaseChangeLinearMap S)
      (LinearMap.ext fun ⟨w, s⟩ ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          prodToBaseChangeLinearMap, LinearMap.coprod_apply, map_add, LinearMap.id_apply]
        have hw : baseChangeToProdAlgHom S (TensorProduct.AlgebraTensorModule.map
            (LinearMap.id : S →ₗ[S] S)
            { toFun := fun d : DualNumber ℤ ↦ (⟨d, 0, 0⟩ : TorsionTriangular)
              map_add' := fun _ _ ↦ TorsionTriangular.ext rfl (add_zero 0).symm (add_zero 0).symm
              map_smul' := fun r _ ↦
                TorsionTriangular.ext rfl (smul_zero r).symm (smul_zero r).symm } w) = (w, 0) :=
          TensorProduct.inductionOn w (fun _ _ ↦ by simp) fun _ _ hu hv ↦ by
            rw [map_add, map_add, hu, hv]; simp
        rw [hw, show baseChangeToProdAlgHom S (LinearMap.toSpanSingleton S _
          ((1 : S) ⊗ₜ[ℤ] (⟨0, 1, 0⟩ : TorsionTriangular)) s) = (0, s) by
            simp [LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul']]; simp)
      (LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.id_apply]
        induction z using TensorProduct.inductionOn with
        | tmul s a =>
          rw [baseChangeToProdAlgHom_tmul, prodToBaseChangeLinearMap, LinearMap.coprod_apply]
          simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply]
          have h2term : (a.snd • s) • ((1 : S) ⊗ₜ[ℤ] (⟨0, 1, 0⟩ : TorsionTriangular)) =
              s ⊗ₜ[ℤ] (⟨0, a.snd, 0⟩ : TorsionTriangular) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
            exact congrArg (s ⊗ₜ[ℤ] ·)
              (TorsionTriangular.ext (smul_zero a.snd) (zsmul_one a.snd) (smul_zero a.snd))
          rw [h2term, ← TensorProduct.tmul_add]
          have hdecomp : a = (⟨a.fst, 0, 0⟩ + ⟨0, a.snd, 0⟩ : TorsionTriangular) + ⟨0, 0, a.trd⟩ :=
            TorsionTriangular.ext (by simp) (by simp) (by simp)
          conv_rhs => rw [hdecomp, TensorProduct.tmul_add, tmul_zero_zero_trd_eq_zero h2, add_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy]))
    (map_one (baseChangeToProdAlgHom S)) (map_mul (baseChangeToProdAlgHom S))

/-- Underlying `S`-algebra homomorphism of `baseChangeAlgEquivOfIsUnitTwo`. -/
theorem baseChangeAlgEquivOfIsUnitTwo_def (S : Type*) [CommRing S] (h2 : IsUnit (2 : S)) :
    (baseChangeAlgEquivOfIsUnitTwo S h2 :
      S ⊗[ℤ] TorsionTriangular →ₐ[S] (S ⊗[ℤ] DualNumber ℤ) × S) =
      baseChangeToProdAlgHom S := by rfl

/-- Evaluating `baseChangeAlgEquivOfIsUnitTwo S h2` on a pure tensor `s ⊗ₜ[ℤ] a`. -/
@[simp, grind =] theorem baseChangeAlgEquivOfIsUnitTwo_tmul (S : Type*) [CommRing S]
    (h2 : IsUnit (2 : S)) (s : S) (a : TorsionTriangular) :
    baseChangeAlgEquivOfIsUnitTwo S h2 (s ⊗ₜ[ℤ] a) = (s ⊗ₜ[ℤ] a.fst, a.snd • s) :=
  baseChangeToProdAlgHom_tmul S s a

/-- Explicit `S`-algebra isomorphism `S ⊗[ℤ] Algebra.TorsionTriangular ≃ₐ[S]
(S ⊗[ℤ] DualNumber ℤ) × S` for any localization `S` of `ℤ` at a submonoid `U` containing `2`. -/
noncomputable def baseChangeAlgEquivOfIsLocalization (U : Submonoid ℤ) (S : Type*) [CommRing S]
    [IsLocalization U S] (h2 : (2 : ℤ) ∈ U) :
    S ⊗[ℤ] TorsionTriangular ≃ₐ[S] (S ⊗[ℤ] DualNumber ℤ) × S :=
  baseChangeAlgEquivOfIsUnitTwo S (by simpa using IsLocalization.map_units S (⟨2, h2⟩ : U))

/-- Explicit presentation of `baseChangeAlgEquivOfIsLocalization`. -/
theorem baseChangeAlgEquivOfIsLocalization_def (U : Submonoid ℤ) (S : Type*) [CommRing S]
    [IsLocalization U S] (h2 : (2 : ℤ) ∈ U) :
    baseChangeAlgEquivOfIsLocalization U S h2 = baseChangeAlgEquivOfIsUnitTwo S
      (by simpa using IsLocalization.map_units S (⟨2, h2⟩ : U)) := by rfl

/-- Evaluating `baseChangeAlgEquivOfIsLocalization U S h2` on a pure tensor `s ⊗ₜ[ℤ] a`. -/
@[simp, grind =] theorem baseChangeAlgEquivOfIsLocalization_tmul (U : Submonoid ℤ) (S : Type*)
    [CommRing S] [IsLocalization U S] (h2 : (2 : ℤ) ∈ U) (s : S) (a : TorsionTriangular) :
    baseChangeAlgEquivOfIsLocalization U S h2 (s ⊗ₜ[ℤ] a) = (s ⊗ₜ[ℤ] a.fst, a.snd • s) :=
  baseChangeToProdAlgHom_tmul S s a

private noncomputable def ratTensorAlgEquiv :
    ℚ ⊗[ℤ] TorsionTriangular ≃ₐ[ℚ] (DualNumber ℚ × ℚ) :=
  (baseChangeAlgEquivOfIsLocalization (nonZeroDivisors ℤ) ℚ
    (mem_nonZeroDivisors_of_ne_zero (by decide : (2 : ℤ) ≠ 0))).trans
    (AlgEquiv.prodCongr (TauCeti.dualNumberAlgebraTensorAlgEquiv ℤ ℚ) (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ))

/-- Commutative `Ring` structure on `ℚ ⊗[ℤ] Algebra.TorsionTriangular`. -/
scoped instance instCommRingRatTensor : CommRing (ℚ ⊗[ℤ] TorsionTriangular) where
  mul_comm x y := by exact ratTensorAlgEquiv.injective (by rw [map_mul, map_mul, mul_comm])

/-- `ℚ ⊗[ℤ] Algebra.TorsionTriangular` is free over `ℚ`. -/
scoped instance instModuleFreeRatTensor : Module.Free ℚ (ℚ ⊗[ℤ] TorsionTriangular) :=
  by exact Module.Free.of_equiv ratTensorAlgEquiv.symm.toLinearEquiv

/-- `ℚ ⊗[ℤ] Algebra.TorsionTriangular` is finite-dimensional over `ℚ`. -/
scoped instance instModuleFiniteRatTensor : Module.Finite ℚ (ℚ ⊗[ℤ] TorsionTriangular) :=
  by exact Module.Finite.equiv ratTensorAlgEquiv.symm.toLinearEquiv

/-- `ℚ ⊗[ℤ] Algebra.TorsionTriangular` has dimension `3` over `ℚ`. -/
theorem finrank_rat_tensor : Module.finrank ℚ (ℚ ⊗[ℤ] TorsionTriangular) = 3 := by
  rw [ratTensorAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_eq_card_basis (TauCeti.dualNumberBasis ℚ), Module.finrank_self, Fintype.card_fin]

/-- Counterexample to unconditional localization of central algebras: although
`Algebra.TorsionTriangular` is a nontrivial faithful central `ℤ`-algebra, `ℚ ⊗[ℤ] TorsionTriangular`
is not central over `ℚ`. -/
theorem not_isCentral_rat_tensor : ¬ Algebra.IsCentral ℚ (ℚ ⊗[ℤ] TorsionTriangular) := by
  intro hcent
  have hprod :=
    Algebra.IsCentral.of_algEquiv ℚ (ℚ ⊗[ℤ] TorsionTriangular) (DualNumber ℚ × ℚ) ratTensorAlgEquiv
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp <| hprod.out
    (Subalgebra.mem_center_iff.mpr fun p ↦ mul_comm p ((1 : DualNumber ℚ), (0 : ℚ)))
  have hq1 : (algebraMap ℚ (DualNumber ℚ) q).fst = 1 :=
    congrArg (fun p : DualNumber ℚ × ℚ ↦ p.1.fst) hq
  have hq2 : q = 0 := congrArg Prod.snd hq
  simp [hq2] at hq1

end TorsionTriangular
end Algebra

namespace Matrix

/-- Positive nontriviality witness: `ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ` is nontrivial. -/
scoped instance instNontrivialRatTensorFinTwoInt :
    Nontrivial (ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  let entry00 : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℚ :=
    { toFun := fun M ↦ (M 0 0 : ℚ), map_add' := by simp, map_smul' := by simp }
  have hf := congrArg (TensorProduct.lift ((LinearMap.mul ℤ ℚ).compl₂ entry00)) h
  simp [entry00, Algebra.TensorProduct.one_def] at hf

/-- Positive centrality witness: `ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ` is central over `ℚ`. -/
theorem isCentral_rat_tensor_fin_two_int :
    Algebra.IsCentral ℚ (ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ) :=
  Algebra.IsCentral.localization_of_finite (nonZeroDivisors ℤ) ℚ (Matrix (Fin 2) (Fin 2) ℤ)

end Matrix

end PaperLib
