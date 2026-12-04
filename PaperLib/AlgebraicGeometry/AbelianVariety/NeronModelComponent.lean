/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Néron Model Connected Component Groups and Grothendieck's Monodromy Pairing

Formalizes the connected component group `Φ_v = 𝒜_v / 𝒜_v⁰` of the Néron model of a semistable
abelian variety over a discrete valuation ring via Grothendieck's monodromy pairing
`u : X × Y → ℤ` (Grothendieck, SGA 7 I, Exposé IX, §§10–11; Bosch, Lütkebohmert, and Raynaud,
*Néron Models*, Ch. 7–9), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DVR valuations** (`IsNormalizedDiscreteVal`, `dvrUnitsVal`): surjective `Kˣ →+ ℤ` with
   `ker(v) = Rˣ` and `v(x) ≥ 0 ↔ x ∈ R`.
2. **Exact cokernel presentation** (`monodromyAdjoint`, `monodromyCokernel`,
   `IsNondegenerateMonodromy`, `IsSymmetricPolarizedMonodromy`, `IsMonodromyPresentation`,
   `monodromyPresentationEquiv`, `quotientMonodromyPresentationEquiv`): `Φ_v ≃+ coker(u : Y → X∨)`.
3. **Finiteness, Smith normal form, `|Φ_v| = |det u|`, and duality** (`monodromyMatrix`,
   `pairingOfMatrix`, `finite_monodromyCokernel_iff`, `natCard_monodromyCokernel_eq_det_natAbs`,
   `monodromyCokernel_equiv_pi_zmod`, `grothendieckDualityPairing`): finiteness, exact order
   `|det u|`, `|Φ_v(A∨)| = |Φ_v(A)|`, and perfect duality `Φ_v(A) × Φ_v(A∨) → ℚ / ℤ`.
4. **Isogenies** (`IsIsogenyMonodromyCompat`, `isogenyComponentMap`, `natCard_isogeny_formula`,
   `isogenySnakeBoundary`, `isogenySnakeMidMap`, `isogenySnakeCokerMap`): functoriality, 4-term
   snake exact sequence, and `|Φ_{v,1}| · |coker f*| = |Φ_{v,2}| · |coker f_*|`.
5. **Ramified base change** (`baseChangeMonodromy`, `baseChangeComponentMap`,
   `baseChangeComponentMap_injective`, `baseChangeComponentMapCokernelEquiv`,
   `natCard_baseChangeMonodromyCokernel`): injectivity (`e > 0`), cokernel `(ℤ/eℤ)^r`, order
   scaling `e^r · |Φ_v|`, unramified invariance, and transitivity.
6. **Ground realizations and sharpness**: multiplicative Tate curve `I₅`, rank-2 abelian surface
   `[[4, 2], [2, 4]]` with isogeny and base change, and sharp singular/indefinite/`e = 0` checks.

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergeb. Math. Grenzgeb. (3) **21**,
  Springer, 1990, Ch. 7–9, ISBN 978-3-540-50587-7, doi:10.1007/978-3-642-51438-8.
* A. Grothendieck, *Modèles de Néron et monodromie*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 I)*, Lecture Notes in Math. **288**, Springer, 1972, Exposé IX, §§10–11.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer, 1990, Ch. II, doi:10.1007/978-3-662-02632-8.
-/

public noncomputable section

open scoped Matrix

namespace PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 1. Normalized Additive Valuations on Discrete Valuation Rings -/

section DiscreteValuation

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- A normalized discrete valuation on a field `F` is a surjective additive homomorphism
`v : Additive Fˣ →+ ℤ` satisfying the non-Archimedean ultrametric inequality. -/
@[expose] def IsNormalizedDiscreteVal {F : Type*} [Field F] (v : Additive Fˣ →+ ℤ) : Prop :=
  Function.Surjective v ∧
    ∀ (a b : Fˣ) (h : (a : F) + (b : F) ≠ 0),
      min (v (Additive.ofMul a)) (v (Additive.ofMul b)) ≤ v (Additive.ofMul (Units.mk0 _ h))

private lemma addVal_toNat_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (IsDiscreteValuationRing.addVal R (a * b)).toNat =
      (IsDiscreteValuationRing.addVal R a).toNat + (IsDiscreteValuationRing.addVal R b).toNat :=
  by rw [IsDiscreteValuationRing.addVal_mul, ENat.toNat_add
    ((IsDiscreteValuationRing.addVal_eq_top_iff (R := R)).not.mpr ha)
    ((IsDiscreteValuationRing.addVal_eq_top_iff (R := R)).not.mpr hb)]

private lemma dvrUnitsVal_wellDef {a₁ b₁ a₂ b₂ : R} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap R K a₁ / algebraMap R K b₁ = algebraMap R K a₂ / algebraMap R K b₂) :
    ((IsDiscreteValuationRing.addVal R a₁).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal R b₁).toNat : ℤ) =
      ((IsDiscreteValuationRing.addVal R a₂).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal R b₂).toNat : ℤ) := by
  have hK1 : algebraMap R K b₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₁
  have hK2 : algebraMap R K b₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb₂
  have hmulR : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective R K <| by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hK1 hK2).mp heq
  have hnat := congrArg (fun r ↦ (IsDiscreteValuationRing.addVal R r).toNat) hmulR
  rw [addVal_toNat_mul R ha₁ hb₂, addVal_toNat_mul R ha₂ hb₁] at hnat; omega

private def dvrFracRaw (z : K) : ℤ :=
  let h := IsFractionRing.div_surjective (A := R) z
  ((IsDiscreteValuationRing.addVal R h.choose).toNat : ℤ) -
    ((IsDiscreteValuationRing.addVal R h.choose_spec.choose).toNat : ℤ)

private lemma dvrFracRaw_eq_sub {z : K} (hz : z ≠ 0) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdiv : z = algebraMap R K a / algebraMap R K b) :
    dvrFracRaw R K z = ((IsDiscreteValuationRing.addVal R a).toNat : ℤ) -
      ((IsDiscreteValuationRing.addVal R b).toNat : ℤ) := by
  dsimp only [dvrFracRaw]
  set h := IsFractionRing.div_surjective (A := R) z
  set a' := h.choose; set b' := h.choose_spec.choose
  have hb' : b' ≠ 0 := nonZeroDivisors.ne_zero h.choose_spec.choose_spec.1
  have hspec : algebraMap R K a' / algebraMap R K b' = z := h.choose_spec.choose_spec.2
  have ha' : a' ≠ 0 := fun h0 ↦ hz (by rw [← hspec, h0, map_zero, zero_div])
  exact dvrUnitsVal_wellDef R K ha' hb' ha hb (hspec.trans hdiv)

/-- The canonical normalized additive valuation `Kˣ →+ ℤ` of a discrete valuation ring `R` with
fraction field `K`, sending `a / b` (`a, b ∈ R \ {0}`) to `v(a) - v(b)`. -/
def dvrUnitsVal : Additive Kˣ →+ ℤ where
  toFun x := dvrFracRaw R K (Additive.toMul x : Kˣ).val
  map_zero' := by
    have h1 : (Additive.toMul (0 : Additive Kˣ) : Kˣ).val = 1 := rfl
    rw [h1, dvrFracRaw_eq_sub R K one_ne_zero one_ne_zero one_ne_zero (by simp), sub_self]
  map_add' x y := by
    let ux : Kˣ := Additive.toMul x; let uy : Kˣ := Additive.toMul y
    obtain ⟨ax, bx, hbx', hdx⟩ := IsFractionRing.div_surjective (A := R) ux.val
    obtain ⟨ay, by_, hby', hdy⟩ := IsFractionRing.div_surjective (A := R) uy.val
    have hbx := nonZeroDivisors.ne_zero hbx'; have hby := nonZeroDivisors.ne_zero hby'
    have hax : ax ≠ 0 := fun h0 ↦ ux.ne_zero (by rw [← hdx, h0, map_zero, zero_div])
    have hay : ay ≠ 0 := fun h0 ↦ uy.ne_zero (by rw [← hdy, h0, map_zero, zero_div])
    have hmul : (Additive.toMul (x + y) : Kˣ).val =
        algebraMap R K (ax * ay) / algebraMap R K (bx * by_) := by
      change ux.val * uy.val = _; rw [← hdx, ← hdy, map_mul, map_mul, div_mul_div_comm]
    rw [dvrFracRaw_eq_sub R K (Additive.toMul (x + y) : Kˣ).ne_zero (mul_ne_zero hax hay)
        (mul_ne_zero hbx hby) hmul, dvrFracRaw_eq_sub R K ux.ne_zero hax hbx hdx.symm,
      dvrFracRaw_eq_sub R K uy.ne_zero hay hby hdy.symm, addVal_toNat_mul R hax hay,
      addVal_toNat_mul R hbx hby]; push_cast; ring

/-- Explicit formula for `dvrUnitsVal R K` on a fraction `a / b` with `a, b ∈ R \ {0}`. -/
theorem dvrUnitsVal_eq_sub {x : Kˣ} {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : (x : K) = algebraMap R K a / algebraMap R K b) :
    dvrUnitsVal R K (Additive.ofMul x) =
      ((IsDiscreteValuationRing.addVal R a).toNat : ℤ) -
        ((IsDiscreteValuationRing.addVal R b).toNat : ℤ) :=
  dvrFracRaw_eq_sub R K x.ne_zero ha hb hx

/-- Every uniformizer `ϖ` of a DVR `R` has `dvrUnitsVal R K ϖ = 1`. -/
theorem dvrUnitsVal_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    dvrUnitsVal R K (Additive.ofMul (Units.mk0 (algebraMap R K ϖ)
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero))) = 1 := by
  rw [dvrUnitsVal_eq_sub R K hϖ.ne_zero one_ne_zero (by simp),
    IsDiscreteValuationRing.addVal_uniformizer hϖ, IsDiscreteValuationRing.addVal_one]; simp

/-- An element `x ∈ Kˣ` has nonnegative valuation if and only if it belongs to `R`. -/
theorem dvrUnitsVal_nonneg_iff_mem_ring (x : Kˣ) :
    0 ≤ dvrUnitsVal R K (Additive.ofMul x) ↔ ∃ r : R, algebraMap R K r = (x : K) := by
  refine ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨a, b, hb', hdiv⟩ := IsFractionRing.div_surjective (A := R) (x : K)
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb'
    have ha : a ≠ 0 := fun h0 ↦ x.ne_zero (by rw [← hdiv, h0, map_zero, zero_div])
    rw [dvrUnitsVal_eq_sub R K ha hb hdiv.symm] at hv
    have hle : IsDiscreteValuationRing.addVal R b ≤ IsDiscreteValuationRing.addVal R a := by
      rw [← ENat.natCast_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff (R := R)).not.mpr ha),
        ← ENat.natCast_toNat ((IsDiscreteValuationRing.addVal_eq_top_iff (R := R)).not.mpr hb)]
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨r, hr⟩ := (IsDiscreteValuationRing.addVal_le_iff_dvd).mp hle
    have hKb := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb
    exact ⟨r, by rw [← hdiv, hr, map_mul, mul_div_cancel_left₀ _ hKb]⟩
  · have hr0 : r ≠ 0 := fun h0 ↦ x.ne_zero (by rw [← hr, h0, map_zero])
    rw [dvrUnitsVal_eq_sub R K hr0 one_ne_zero (by rw [hr, map_one, div_one]),
      IsDiscreteValuationRing.addVal_one]; simp

/-- The canonical DVR valuation `dvrUnitsVal R K` is a normalized discrete valuation
(surjective onto `ℤ` and satisfying the ultrametric inequality). -/
theorem dvrUnitsVal_surjective : IsNormalizedDiscreteVal (dvrUnitsVal R K) := by
  refine ⟨fun n ↦ ?_, fun a b h ↦ ?_⟩
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    refine ⟨n • Additive.ofMul (Units.mk0 (algebraMap R K ϖ)
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero)), ?_⟩
    rw [map_zsmul, dvrUnitsVal_uniformizer R K hϖ, smul_eq_mul, mul_one]
  · have hstep : ∀ (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0),
        dvrUnitsVal R K (Additive.ofMul x) ≤ dvrUnitsVal R K (Additive.ofMul y) →
        dvrUnitsVal R K (Additive.ofMul x) ≤ dvrUnitsVal R K (Additive.ofMul (Units.mk0 _ hxy)) :=
      fun x y hxy hle ↦ by
        have hyx : 0 ≤ dvrUnitsVal R K (Additive.ofMul (y * x⁻¹)) := by
          change 0 ≤ dvrUnitsVal R K (Additive.ofMul y - Additive.ofMul x); rw [map_sub]; omega
        obtain ⟨r, hr⟩ := (dvrUnitsVal_nonneg_iff_mem_ring R K (y * x⁻¹)).mp hyx
        have hsum : algebraMap R K (1 + r) = (Units.mk0 _ hxy * x⁻¹ : Kˣ) := by
          rw [map_add, map_one, hr, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_mk0, add_mul, mul_inv_cancel₀ x.ne_zero]
        have h0 : 0 ≤ dvrUnitsVal R K (Additive.ofMul (Units.mk0 _ hxy * x⁻¹)) :=
          (dvrUnitsVal_nonneg_iff_mem_ring R K _).mpr ⟨1 + r, hsum⟩
        change 0 ≤ dvrUnitsVal R K (Additive.ofMul (Units.mk0 _ hxy) - Additive.ofMul x) at h0
        rw [map_sub] at h0; omega
    rcases le_total (dvrUnitsVal R K (Additive.ofMul a)) (dvrUnitsVal R K (Additive.ofMul b)) with
      hle | hle
    · rw [min_eq_left hle]; exact hstep a b h hle
    · rw [min_eq_right hle]
      have h' : (b : K) + (a : K) ≠ 0 := by rwa [add_comm]
      have heq : Units.mk0 _ h = Units.mk0 _ h' := Units.ext (add_comm _ _)
      rw [heq]; exact hstep b a h' hle

/-- An element `x ∈ Kˣ` has valuation `0` if and only if it lies in the unit group `Rˣ`. -/
theorem dvrUnitsVal_eq_zero_iff_mem_units (x : Kˣ) :
    dvrUnitsVal R K (Additive.ofMul x) = 0 ↔ ∃ u : Rˣ, algebraMap R K u = (x : K) := by
  refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hv' : dvrUnitsVal R K (Additive.ofMul x⁻¹) = 0 := by
      change dvrUnitsVal R K (-Additive.ofMul x) = 0; rw [map_neg, hv, neg_zero]
    obtain ⟨c, hc⟩ := (dvrUnitsVal_nonneg_iff_mem_ring R K x).mp hv.ge
    obtain ⟨d, hd⟩ := (dvrUnitsVal_nonneg_iff_mem_ring R K x⁻¹).mp hv'.ge
    have hcd : c * d = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, map_one, hc, hd]; exact x.mul_inv)
    exact ⟨⟨c, d, hcd, by rw [mul_comm, hcd]⟩, hc⟩
  · rw [dvrUnitsVal_eq_sub R K (a := (u : R)) (b := 1) u.ne_zero one_ne_zero
        (by rw [hu, map_one, div_one]),
      IsDiscreteValuationRing.addVal_eq_zero_of_unit u, IsDiscreteValuationRing.addVal_one]; simp

end DiscreteValuation

/-! ### 2. Grothendieck's Monodromy Pairing and Exact Cokernel Presentation -/

section MonodromyPresentation

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The adjoint linear map `uᵀ : Y →ₗ[ℤ] X∨` of a monodromy pairing `u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ`. -/
@[expose] def monodromyAdjoint (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) : Y →ₗ[ℤ] Module.Dual ℤ X := u.flip

/-- Grothendieck's monodromy cokernel `coker(u : Y → X∨) = X∨ / uᵀ(Y)`, modeling the connected
component group `Φ_v = 𝒜_v / 𝒜_v⁰` of the Néron model of a semistable abelian variety. -/
abbrev monodromyCokernel (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) : Type _ :=
  Module.Dual ℤ X ⧸ LinearMap.range u.flip

/-- Canonical quotient homomorphism `X∨ →+ coker(u : Y → X∨)`. -/
@[expose] def monodromyCokernelMk (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Module.Dual ℤ X →+ monodromyCokernel u :=
  (Submodule.mkQ (LinearMap.range u.flip)).toAddMonoidHom

/-- Nondegeneracy of a monodromy pairing `u : X × Y → ℤ`: `X, Y` are finitely generated over `ℤ`,
`uᵀ` is injective, and `rank Y = rank X`. -/
@[expose] def IsNondegenerateMonodromy (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) : Prop :=
  Module.Finite ℤ X ∧ Module.Finite ℤ Y ∧
    Function.Injective u.flip ∧ Module.finrank ℤ Y = Module.finrank ℤ X

/-- Polarized symmetry and positive definiteness of `u : X × Y → ℤ` with respect to
`pol : Y →ₗ[ℤ] X` (SGA 7 I, Exposé IX, §10.4). -/
@[expose] def IsSymmetricPolarizedMonodromy (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (pol : Y →ₗ[ℤ] X) : Prop :=
  Function.Injective pol ∧
    (∀ y₁ y₂ : Y, u (pol y₁) y₂ = u (pol y₂) y₁) ∧
    (∀ y : Y, y ≠ 0 → 0 < u (pol y) y)

/-- A homomorphism `δ : X∨ →+ Φ` is an exact monodromy presentation of `Φ` by `u` if `δ` is
surjective with `ker δ = range uᵀ`. -/
@[expose] def IsMonodromyPresentation (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) {Φ : Type*} [AddCommGroup Φ]
    (δ : Module.Dual ℤ X →+ Φ) : Prop :=
  Function.Surjective δ ∧ δ.ker = (LinearMap.range u.flip).toAddSubgroup

theorem monodromyCokernelMk_isMonodromyPresentation (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    IsMonodromyPresentation u (monodromyCokernelMk u) := by
  refine ⟨Submodule.mkQ_surjective _, ?_⟩
  ext φ; simp [monodromyCokernelMk, AddMonoidHom.mem_ker, Submodule.Quotient.mk_eq_zero]

/-- **Exact Presentation Theorem**: any group `Φ` with exact monodromy presentation `δ : X∨ →+ Φ`
is canonically isomorphic to `coker(u : Y → X∨)`. -/
@[expose] def monodromyPresentationEquiv (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) {Φ : Type*} [AddCommGroup Φ]
    (δ : Module.Dual ℤ X →+ Φ) (hδ : IsMonodromyPresentation u δ) :
    monodromyCokernel u ≃+ Φ :=
  (QuotientAddGroup.quotientAddEquivOfEq hδ.2.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ.1)

@[simp] theorem monodromyPresentationEquiv_mk (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) {Φ : Type*} [AddCommGroup Φ]
    (δ : Module.Dual ℤ X →+ Φ) (hδ : IsMonodromyPresentation u δ) (φ : Module.Dual ℤ X) :
    monodromyPresentationEquiv u δ hδ (monodromyCokernelMk u φ) = δ φ := rfl

/-- **Exact Quotient Presentation Theorem**: for an ambient group `G` with identity-part subgroup
`G₀ ≤ G`, surjective valuation `val : G →+ X∨` with `ker val = G₀`, and period map `ι : Y →+ G`
satisfying `val (ι y) x = u x y`, the component quotient `(G / ι(Y)) / (G₀ mod ι(Y))` is
canonically isomorphic to `coker(u : Y → X∨)`. -/
@[expose] def quotientMonodromyPresentationEquiv (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    {G : Type*} [AddCommGroup G] (G₀ : AddSubgroup G)
    (val : G →+ Module.Dual ℤ X) (hval_surj : Function.Surjective val) (hval_ker : val.ker = G₀)
    (ι : Y →+ G) (hcompat : ∀ y x, val (ι y) x = u x y) :
    ((G ⧸ ι.range) ⧸ G₀.map (QuotientAddGroup.mk' ι.range)) ≃+ monodromyCokernel u := by
  have hval_u : ∀ y : Y, val (ι y) = u.flip y := fun y ↦ by ext x; exact hcompat y x
  let desc1 : (G ⧸ ι.range) →+ monodromyCokernel u :=
    QuotientAddGroup.lift ι.range ((monodromyCokernelMk u).comp val) (by
      rintro _ ⟨y, rfl⟩; change Submodule.mkQ (LinearMap.range u.flip) (val (ι y)) = 0
      rw [hval_u, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩)
  let desc2 : ((G ⧸ ι.range) ⧸ G₀.map (QuotientAddGroup.mk' ι.range)) →+ monodromyCokernel u :=
    QuotientAddGroup.lift (G₀.map (QuotientAddGroup.mk' ι.range)) desc1 (by
      rintro _ ⟨g₀, hg₀, rfl⟩
      have h0 : val g₀ = 0 := by rwa [← AddMonoidHom.mem_ker, hval_ker]
      change monodromyCokernelMk u (val g₀) = 0; rw [h0, map_zero])
  refine AddEquiv.ofBijective desc2 ⟨?_, fun c ↦ Submodule.Quotient.induction_on _ c fun φ ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    refine QuotientAddGroup.induction_on z (fun w hw ↦
      QuotientAddGroup.induction_on w (fun g hg ↦ ?_) hw) hz
    change Submodule.mkQ (LinearMap.range u.flip) (val g) = 0 at hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg; obtain ⟨y, hy⟩ := hg
    have hg0 : g - ι y ∈ G₀ := by
      rw [← hval_ker, AddMonoidHom.mem_ker, map_sub, hval_u, hy, sub_self]
    change QuotientAddGroup.mk (QuotientAddGroup.mk g) = 0
    rw [QuotientAddGroup.eq_zero_iff]; refine ⟨g - ι y, hg0, ?_⟩
    change QuotientAddGroup.mk (g - ι y) = QuotientAddGroup.mk g
    rw [QuotientAddGroup.mk_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]; exact ⟨y, rfl⟩
  · obtain ⟨g, rfl⟩ := hval_surj φ; exact ⟨QuotientAddGroup.mk (QuotientAddGroup.mk g), rfl⟩

@[simp] theorem quotientMonodromyPresentationEquiv_mk (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    {G : Type*} [AddCommGroup G] (G₀ : AddSubgroup G)
    (val : G →+ Module.Dual ℤ X) (hval_surj : Function.Surjective val) (hval_ker : val.ker = G₀)
    (ι : Y →+ G) (hcompat : ∀ y x, val (ι y) x = u x y) (g : G) :
    quotientMonodromyPresentationEquiv u G₀ val hval_surj hval_ker ι hcompat
      (QuotientAddGroup.mk (QuotientAddGroup.mk g)) = monodromyCokernelMk u (val g) := rfl

/-- Positive definiteness of a polarized monodromy pairing implies injectivity of `uᵀ : Y → X∨`. -/
theorem IsSymmetricPolarizedMonodromy.injective_flip {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {pol : Y →ₗ[ℤ] X}
    (h : IsSymmetricPolarizedMonodromy u pol) : Function.Injective u.flip := by
  rw [injective_iff_map_eq_zero]; intro y hy; by_contra hy0
  have hpos : 0 < u (pol y) y := h.2.2 y hy0
  have hzero : u (pol y) y = 0 := by
    simpa [LinearMap.flip_apply] using LinearMap.congr_fun hy (pol y)
  omega

/-- A symmetric positive-definite polarized monodromy pairing on equal-rank finite lattices is
nondegenerate. -/
theorem IsSymmetricPolarizedMonodromy.isNondegenerateMonodromy [Module.Finite ℤ X]
    [Module.Finite ℤ Y] {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {pol : Y →ₗ[ℤ] X}
    (h : IsSymmetricPolarizedMonodromy u pol) (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    IsNondegenerateMonodromy u :=
  ⟨inferInstance, inferInstance, h.injective_flip, hrank⟩

end MonodromyPresentation

/-! ### 3. Monodromy Matrix, Finiteness, Exact Order `|det u|`, and Grothendieck Duality -/

section MonodromyMatrixAndOrder

variable {X Y ι : Type*} [AddCommGroup X] [AddCommGroup Y]

private lemma finrank_dual_int [Module.Free ℤ X] [Module.Finite ℤ X] :
    Module.finrank ℤ (Module.Dual ℤ X) = Module.finrank ℤ X := by
  let b := Module.Free.chooseBasis ℤ X
  rw [Module.finrank_eq_card_basis b.dualBasis, Module.finrank_eq_card_basis b]

private lemma finrank_ker_add_finrank_range_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    (f : M →ₗ[ℤ] N) :
    Module.finrank ℤ (LinearMap.ker f) + Module.finrank ℤ (LinearMap.range f) =
      Module.finrank ℤ M := by
  let bR := Module.Free.chooseBasis ℤ (LinearMap.range f)
  let s : LinearMap.range f →ₗ[ℤ] M := bR.constr ℤ fun i ↦ (bR i).2.choose
  have hsec : ∀ r : LinearMap.range f, f (s r) = r.1 := fun r ↦ by
    conv_rhs => rw [← bR.sum_repr r]
    conv_lhs => rw [← bR.sum_repr r]
    rw [map_sum, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [s]; rw [map_smul, map_smul, Module.Basis.constr_basis, (bR i).2.choose_spec,
      SetLike.val_smul]
  let e : (LinearMap.ker f × LinearMap.range f) ≃ₗ[ℤ] M :=
    { toFun := fun p ↦ p.1.1 + s p.2
      invFun := fun m ↦ (⟨m - s ⟨f m, m, rfl⟩,
          by rw [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩, ⟨f m, m, rfl⟩)
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
                               abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
                                  smul_add, RingHom.id_apply]
      left_inv := fun ⟨⟨k, hk⟩, r⟩ ↦ by
        ext
        · change k + s r - s ⟨f (k + s r), k + s r, rfl⟩ = k
          have hfr : (⟨f (k + s r), k + s r, rfl⟩ : LinearMap.range f) = r := by
            ext; change f (k + s r) = r.1; rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hsec]
          rw [hfr, add_sub_cancel_right]
        · change f (k + s r) = r.1; rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hsec]
      right_inv := fun _ ↦ by dsimp only; abel }
  rw [← Module.finrank_prod, e.finrank_eq]

/-- The integer matrix `M_{ij} = u (bX i) (bY j)` representing `u` in `ℤ`-bases `bX, bY`. -/
@[expose] def monodromyMatrix (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j ↦ u (bX i) (bY j)

@[simp] theorem monodromyMatrix_apply (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (i j : ι) :
    monodromyMatrix bX bY u i j = u (bX i) (bY j) := rfl

/-- Canonical bilinear pairing `(Fin n → ℤ) × (Fin n → ℤ) → ℤ` of an `n × n` integer matrix `M`. -/
@[expose] def pairingOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ dotProduct x (M *ᵥ y))
    (fun x₁ x₂ y ↦ add_dotProduct x₁ x₂ (M *ᵥ y))
    (fun c x y ↦ smul_dotProduct c x (M *ᵥ y))
    (fun x y₁ y₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
    (fun c x y ↦ by rw [Matrix.mulVec_smul, dotProduct_smul])

@[simp] theorem pairingOfMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℤ) : pairingOfMatrix M x y = dotProduct x (M *ᵥ y) := rfl

@[simp] theorem monodromyMatrix_pairingOfMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    monodromyMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) (pairingOfMatrix M) = M := by
  ext i j; simp [monodromyMatrix, pairingOfMatrix, Matrix.mulVec_single]

theorem monodromyMatrix_flip (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    monodromyMatrix bY bX u.flip = (monodromyMatrix bX bY u)ᵀ := rfl

theorem monodromyMatrix_eq_toMatrix [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    monodromyMatrix bX bY u = LinearMap.toMatrix bY bX.dualBasis u.flip := by
  ext i j; simp [monodromyMatrix, LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]

theorem monodromyMatrix_mulVec [Fintype ι] (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) (i : ι) :
    (monodromyMatrix bX bY u *ᵥ bY.repr y) i = u (bX i) y := by
  conv_rhs => rw [← bY.sum_repr y]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, monodromyMatrix_apply, map_smul, smul_eq_mul, mul_comm]

theorem vecMul_monodromyMatrix [Fintype ι] (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (x : X) (j : ι) :
    (bX.repr x ᵥ* monodromyMatrix bX bY u) j = u x (bY j) := by
  conv_rhs => rw [← bX.sum_repr x]
  rw [map_sum, LinearMap.sum_apply]
  simp only [Matrix.vecMul, dotProduct, monodromyMatrix_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- **Finiteness of the Monodromy Cokernel**: nondegeneracy implies `Finite (monodromyCokernel u)`.
-/
theorem finite_monodromyCokernel_of_isNondegenerate [Module.Free ℤ X] [Module.Finite ℤ X]
    {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} (hu : IsNondegenerateMonodromy u) : Finite (monodromyCokernel u) :=
  Submodule.finiteQuotientOfFreeOfRankEq (LinearMap.range u.flip) <| by
    rw [LinearMap.finrank_range_of_inj hu.2.2.1, hu.2.2.2, finrank_dual_int]

/-- **Finiteness Characterization**: for equal-rank free finite `ℤ`-modules,
`Finite (monodromyCokernel u) ↔ IsNondegenerateMonodromy u`. -/
theorem finite_monodromyCokernel_iff [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    Finite (monodromyCokernel u) ↔ IsNondegenerateMonodromy u := by
  refine ⟨fun hFin ↦ ⟨inferInstance, inferInstance, ?_, hrank⟩,
    finite_monodromyCokernel_of_isNondegenerate⟩
  have hfrR : Module.finrank ℤ (LinearMap.range u.flip) = Module.finrank ℤ (Module.Dual ℤ X) :=
    (Submodule.finiteQuotient_iff (LinearMap.range u.flip)).mp hFin
  have hker0 : Module.finrank ℤ (LinearMap.ker u.flip) = 0 := by
    have hrn := finrank_ker_add_finrank_range_int u.flip
    rw [hfrR, finrank_dual_int, ← hrank] at hrn; omega
  have hsub : Subsingleton (LinearMap.ker u.flip) := Module.finrank_zero_iff.mp hker0
  rw [LinearMap.ker_eq_bot.symm]; ext y
  exact ⟨fun hy ↦ congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : LinearMap.ker u.flip) 0),
    fun hy ↦ by rw [hy]; exact Submodule.zero_mem _⟩

private lemma natCard_eq_det_of_nondeg [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
    (hu : IsNondegenerateMonodromy u) :
    Nat.card (monodromyCokernel u) = (monodromyMatrix bX bY u).det.natAbs := by
  have := Module.Free.of_basis bX; have := Module.Finite.of_basis bX
  let bR : Module.Basis ι ℤ (LinearMap.range u.flip) :=
    bY.map (LinearEquiv.ofInjective u.flip hu.2.2.1)
  rw [← Submodule.natAbs_det_basis_change bX.dualBasis (LinearMap.range u.flip) bR]
  congr 2; rw [Module.Basis.det_apply]; congr 1
  ext i j; simp [Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr, bR, monodromyMatrix]

/-- **Nondegeneracy Determinant Criterion**: `IsNondegenerateMonodromy u ↔ det(M(u)) ≠ 0`. -/
theorem isNondegenerateMonodromy_iff_det_ne_zero [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    IsNondegenerateMonodromy u ↔ (monodromyMatrix bX bY u).det ≠ 0 := by
  have := Module.Free.of_basis bX; have := Module.Finite.of_basis bX
  have := Module.Free.of_basis bY; have := Module.Finite.of_basis bY
  constructor
  · intro hu
    have : Finite (monodromyCokernel u) := finite_monodromyCokernel_of_isNondegenerate hu
    have hpos : 0 < Nat.card (monodromyCokernel u) := Nat.card_pos
    rw [natCard_eq_det_of_nondeg bX bY hu] at hpos; exact Int.natAbs_ne_zero.mp hpos.ne'
  · intro hdet
    refine ⟨inferInstance, inferInstance, ?_,
      by rw [Module.finrank_eq_card_basis bY, Module.finrank_eq_card_basis bX]⟩
    rw [injective_iff_map_eq_zero]; intro y hy; set M := monodromyMatrix bX bY u
    have hmv : M *ᵥ (bY.repr y : ι → ℤ) = 0 := by
      ext i; rw [monodromyMatrix_mulVec bX bY u y i, Pi.zero_apply]
      simpa [LinearMap.flip_apply] using LinearMap.congr_fun hy (bX i)
    have hadj : M.det • (bY.repr y : ι → ℤ) = 0 := by
      calc M.det • (bY.repr y : ι → ℤ)
          = (M.det • (1 : Matrix ι ι ℤ)) *ᵥ (bY.repr y : ι → ℤ) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = M.adjugate *ᵥ (M *ᵥ (bY.repr y : ι → ℤ)) := by
            rw [← Matrix.adjugate_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    exact bY.repr.injective (by rw [map_zero]; ext j
                                exact (mul_eq_zero.mp (congrFun hadj j)).resolve_left hdet)

/-- **Exact Order Formula (`|Φ_v| = |det u|`)**: for any bilinear pairing `u` on equal-rank
lattices with bases `bX, bY`, `Nat.card (monodromyCokernel u) = |det u|`. -/
theorem natCard_monodromyCokernel_eq_det_natAbs [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Nat.card (monodromyCokernel u) = (monodromyMatrix bX bY u).det.natAbs := by
  have := Module.Free.of_basis bX; have := Module.Finite.of_basis bX
  have := Module.Free.of_basis bY; have := Module.Finite.of_basis bY
  by_cases hdet : (monodromyMatrix bX bY u).det = 0
  · have hnotFin : ¬ Finite (monodromyCokernel u) := by
      rw [finite_monodromyCokernel_iff u
        (by rw [Module.finrank_eq_card_basis bY, Module.finrank_eq_card_basis bX]),
        isNondegenerateMonodromy_iff_det_ne_zero bX bY u]; exact not_not.mpr hdet
    have : Infinite (monodromyCokernel u) := not_finite_iff_infinite.mp hnotFin
    rw [Nat.card_eq_zero_of_infinite, hdet, Int.natAbs_zero]
  · exact natCard_eq_det_of_nondeg bX bY
      ((isNondegenerateMonodromy_iff_det_ne_zero bX bY u).mpr hdet)

theorem natCard_monodromyCokernel_pos [Module.Free ℤ X] [Module.Finite ℤ X]
    {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} (hu : IsNondegenerateMonodromy u) :
    0 < Nat.card (monodromyCokernel u) := by
  have : Finite (monodromyCokernel u) := finite_monodromyCokernel_of_isNondegenerate hu
  exact Nat.card_pos

theorem natCard_of_isMonodromyPresentation [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    {Φ : Type*} [AddCommGroup Φ] (δ : Module.Dual ℤ X →+ Φ) (hδ : IsMonodromyPresentation u δ) :
    Nat.card Φ = (monodromyMatrix bX bY u).det.natAbs := by
  rw [← Nat.card_congr (monodromyPresentationEquiv u δ hδ).toEquiv,
    natCard_monodromyCokernel_eq_det_natAbs bX bY u]

theorem monodromyMatrix_det_natAbs_basis_indep {ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι']
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (bX' : Module.Basis ι' ℤ X) (bY' : Module.Basis ι' ℤ Y)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    (monodromyMatrix bX bY u).det.natAbs = (monodromyMatrix bX' bY' u).det.natAbs := by
  rw [← natCard_monodromyCokernel_eq_det_natAbs bX bY u,
    natCard_monodromyCokernel_eq_det_natAbs bX' bY' u]

/-- **Duality Order Equality**: `|Φ_v(A∨)| = |Φ_v(A)|`. -/
theorem natCard_dualMonodromyCokernel_eq [Finite ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Nat.card (monodromyCokernel u.flip) = Nat.card (monodromyCokernel u) := by
  classical
  have := Fintype.ofFinite ι
  rw [natCard_monodromyCokernel_eq_det_natAbs bY bX u.flip, monodromyMatrix_flip,
    Matrix.det_transpose, ← natCard_monodromyCokernel_eq_det_natAbs bX bY u]

/-- **Good Reduction Triviality**: toric rank `0` gives trivial `Φ_v` of order `1`. -/
theorem subsingleton_monodromyCokernel_of_subsingleton [Subsingleton X]
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Subsingleton (monodromyCokernel u) ∧ Nat.card (monodromyCokernel u) = 1 := by
  have hsubDual : Subsingleton (Module.Dual ℤ X) :=
    ⟨fun f g ↦ by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have hsubQ : Subsingleton (monodromyCokernel u) :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun φ ψ ↦
      congrArg Submodule.Quotient.mk (Subsingleton.elim φ ψ)⟩
  exact ⟨hsubQ, Nat.card_unique⟩

/-- **Smith Normal Form Structure Theorem**: under nondegeneracy, `monodromyCokernel u` decomposes
as `∏ i, ZMod (d i).natAbs` with `d i ≠ 0` and `∏ i, (d i).natAbs = |det u|`. -/
theorem monodromyCokernel_equiv_pi_zmod [Fintype ι] [DecidableEq ι]
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y) {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
    (hu : IsNondegenerateMonodromy u) :
    ∃ d : ι → ℤ, (∀ i, d i ≠ 0) ∧
      Nonempty (monodromyCokernel u ≃+ ∀ i : ι, ZMod (d i).natAbs) ∧
      ∏ i : ι, (d i).natAbs = (monodromyMatrix bX bY u).det.natAbs := by
  have := Module.Free.of_basis bX; have := Module.Finite.of_basis bX
  have := Module.Free.of_basis bY; have := Module.Finite.of_basis bY
  have hrank : Module.finrank ℤ (LinearMap.range u.flip) = Module.finrank ℤ (Module.Dual ℤ X) := by
    rw [LinearMap.finrank_range_of_inj hu.2.2.1, hu.2.2.2, finrank_dual_int]
  let d := Submodule.smithNormalFormCoeffs bX.dualBasis hrank
  have hd_ne : ∀ i, d i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero bX.dualBasis hrank
  let e := Submodule.quotientEquivPiZMod (LinearMap.range u.flip) bX.dualBasis hrank
  refine ⟨d, hd_ne, ⟨e⟩, ?_⟩
  have hcard1 : Nat.card (monodromyCokernel u) = ∏ i : ι, (d i).natAbs := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : NeZero (d i).natAbs := ⟨Int.natAbs_ne_zero.mpr (hd_ne i)⟩; exact Nat.card_zmod _
  rw [← hcard1, natCard_eq_det_of_nondeg bX bY hu]

/-- The additive circle group `ℚ / ℤ` receiving Grothendieck's monodromy duality pairing. -/
abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

section Duality

variable [Fintype ι] [DecidableEq ι] (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
variable (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

private def rawDualityNum (φ : Module.Dual ℤ X) (ψ : Module.Dual ℤ Y) : ℤ :=
  ∑ i : ι, ∑ j : ι, ψ (bY i) * (monodromyMatrix bX bY u).adjugate i j * φ (bX j)

private def rawDualityQ (φ : Module.Dual ℤ X) (ψ : Module.Dual ℤ Y) : ℚ :=
  (rawDualityNum bX bY u φ ψ : ℚ) / ((monodromyMatrix bX bY u).det : ℚ)

private lemma rawDualityNum_symm (φ : Module.Dual ℤ X) (ψ : Module.Dual ℤ Y) :
    rawDualityNum bY bX u.flip ψ φ = rawDualityNum bX bY u φ ψ := by
  dsimp only [rawDualityNum]
  rw [monodromyMatrix_flip, ← Matrix.adjugate_transpose, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply]; ring

private lemma rawDualityQ_symm (φ : Module.Dual ℤ X) (ψ : Module.Dual ℤ Y) :
    rawDualityQ bY bX u.flip ψ φ = rawDualityQ bX bY u φ ψ := by
  rw [rawDualityQ, rawDualityQ, rawDualityNum_symm, monodromyMatrix_flip, Matrix.det_transpose]

private lemma rawDualityNum_flip_left (y : Y) (ψ : Module.Dual ℤ Y) :
    rawDualityNum bX bY u (u.flip y) ψ = (monodromyMatrix bX bY u).det * ψ y := by
  set M := monodromyMatrix bX bY u
  have hinner : ∀ i : ι, ∑ j : ι, M.adjugate i j * u (bX j) y = M.det * bY.repr y i := fun i ↦ by
    have hc : ∀ j, u (bX j) y = ∑ k : ι, M j k * bY.repr y k :=
      fun j ↦ (monodromyMatrix_mulVec bX bY u y j).symm
    simp_rw [hc, Finset.mul_sum]; rw [Finset.sum_comm]
    have hp : ∀ k : ι, ∑ j : ι, M.adjugate i j * (M j k * bY.repr y k) =
        (M.adjugate * M) i k * bY.repr y k := fun k ↦ by
      simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl
    simp_rw [hp, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; simp
  calc rawDualityNum bX bY u (u.flip y) ψ
      = ∑ i : ι, ψ (bY i) * ∑ j : ι, M.adjugate i j * u (bX j) y := by
        dsimp only [rawDualityNum, LinearMap.flip_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = M.det * ∑ i : ι, bY.repr y i * ψ (bY i) := by
        simp_rw [hinner]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = M.det * ψ y := by
        congr 1; conv_rhs => rw [← bY.sum_repr y]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

/-- **Grothendieck's Monodromy Duality Pairing** `Φ_v(A) × Φ_v(A∨) → ℚ / ℤ` (SGA 7 I, Exposé IX,
§§1.2 and 11.4), induced by `([φ], [ψ]) ↦ ψ(u_ℚ⁻¹ φ) mod ℤ`. -/
@[expose] def grothendieckDualityPairing (hdet : (monodromyMatrix bX bY u).det ≠ 0) :
    monodromyCokernel u →+ monodromyCokernel u.flip →+ RatModInt :=
  QuotientAddGroup.lift (LinearMap.range u.flip).toAddSubgroup
    { toFun := fun φ ↦ QuotientAddGroup.lift (LinearMap.range u.flip.flip).toAddSubgroup
        { toFun := fun ψ ↦ QuotientAddGroup.mk
            (((∑ i : ι, ∑ j : ι,
                ψ (bY i) * (monodromyMatrix bX bY u).adjugate i j * φ (bX j) : ℤ) : ℚ) /
              ((monodromyMatrix bX bY u).det : ℚ))
          map_zero' := by simp
          map_add' := fun _ _ ↦ by
            rw [← QuotientAddGroup.mk_add]; congr 1
            simp only [LinearMap.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add,
              add_div] }
        (fun ψ ⟨x, hx⟩ ↦ by
          rw [← hx]; change QuotientAddGroup.mk (rawDualityQ bX bY u φ (u.flip.flip x)) = 0
          rw [← rawDualityQ_symm, rawDualityQ, rawDualityNum_flip_left, monodromyMatrix_flip,
            Matrix.det_transpose, Int.cast_mul,
            mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hdet), QuotientAddGroup.eq_zero_iff]
          exact ⟨φ x, rfl⟩)
      map_zero' := by
        ext ψ; refine Submodule.Quotient.induction_on _ ψ fun ψ₀ ↦ ?_
        change QuotientAddGroup.mk (rawDualityQ bX bY u 0 ψ₀) = 0; simp [rawDualityQ, rawDualityNum]
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ; refine Submodule.Quotient.induction_on _ ψ fun ψ₀ ↦ ?_
        change QuotientAddGroup.mk (rawDualityQ bX bY u (φ₁ + φ₂) ψ₀) =
          QuotientAddGroup.mk (rawDualityQ bX bY u φ₁ ψ₀) +
            QuotientAddGroup.mk (rawDualityQ bX bY u φ₂ ψ₀)
        rw [← QuotientAddGroup.mk_add]; congr 1
        simp only [rawDualityQ, rawDualityNum, LinearMap.add_apply, mul_add, Finset.sum_add_distrib,
          Int.cast_add, add_div] }
    (fun φ ⟨y, hy⟩ ↦ by
      rw [← hy]; ext ψ; refine Submodule.Quotient.induction_on _ ψ fun ψ₀ ↦ ?_
      change QuotientAddGroup.mk (rawDualityQ bX bY u (u.flip y) ψ₀) = 0
      rw [rawDualityQ, rawDualityNum_flip_left, Int.cast_mul,
        mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hdet), QuotientAddGroup.eq_zero_iff]
      exact ⟨ψ₀ y, rfl⟩)

/-- Explicit evaluation formula for Grothendieck's monodromy duality pairing on cosets. -/
@[simp] theorem grothendieckDualityPairing_mk (hdet : (monodromyMatrix bX bY u).det ≠ 0)
    (φ : Module.Dual ℤ X) (ψ : Module.Dual ℤ Y) :
    grothendieckDualityPairing bX bY u hdet
        (monodromyCokernelMk u φ) (monodromyCokernelMk u.flip ψ) =
      QuotientAddGroup.mk
        (((∑ i : ι, ∑ j : ι,
            ψ (bY i) * (monodromyMatrix bX bY u).adjugate i j * φ (bX j) : ℤ) : ℚ) /
          ((monodromyMatrix bX bY u).det : ℚ)) := rfl

/-- Symmetry of Grothendieck's duality pairing under replacing `u` by `u.flip`. -/
theorem grothendieckDualityPairing_symm (hdet : (monodromyMatrix bX bY u).det ≠ 0)
    (x : monodromyCokernel u) (y : monodromyCokernel u.flip) :
    grothendieckDualityPairing bY bX u.flip
        (by rw [monodromyMatrix_flip, Matrix.det_transpose]; exact hdet) y x =
      grothendieckDualityPairing bX bY u hdet x y := by
  refine Submodule.Quotient.induction_on _ x fun φ ↦
    Submodule.Quotient.induction_on _ y fun ψ ↦ ?_
  change QuotientAddGroup.mk (rawDualityQ bY bX u.flip ψ φ) =
    QuotientAddGroup.mk (rawDualityQ bX bY u φ ψ)
  rw [rawDualityQ_symm]

/-- **Left Nondegeneracy of Grothendieck's Duality Pairing**: `x ∈ Φ_v(A)` pairs to `0` with every
`y ∈ Φ_v(A∨)` if and only if `x = 0`. -/
theorem grothendieckDualityPairing_left_nondeg (hdet : (monodromyMatrix bX bY u).det ≠ 0)
    (x : monodromyCokernel u) :
    (∀ y : monodromyCokernel u.flip, grothendieckDualityPairing bX bY u hdet x y = 0) ↔ x = 0 := by
  refine ⟨fun hall ↦ Submodule.Quotient.induction_on _ x (fun φ hφ ↦ ?_) hall,
    by rintro rfl y; simp⟩
  set M := monodromyMatrix bX bY u
  have hcoeff : ∀ i : ι, ∃ c : ℤ, ∑ j : ι, M.adjugate i j * φ (bX j) = M.det * c := fun i ↦ by
    have hi := hφ (monodromyCokernelMk u.flip (bY.dualBasis i))
    change QuotientAddGroup.mk (rawDualityQ bX bY u φ (bY.dualBasis i)) = 0 at hi
    rw [QuotientAddGroup.eq_zero_iff] at hi; obtain ⟨c, hc⟩ := hi
    have hnum : rawDualityNum bX bY u φ (bY.dualBasis i) =
        ∑ j : ι, M.adjugate i j * φ (bX j) := by
      dsimp only [rawDualityNum]; rw [Finset.sum_eq_single i]
      · simp [M]
      · intro k _ hki; simp [hki.symm]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    refine ⟨c, Int.cast_injective (α := ℚ) ?_⟩
    have hq : ((rawDualityNum bX bY u φ (bY.dualBasis i) : ℤ) : ℚ) = (c : ℚ) * (M.det : ℚ) :=
      (div_eq_iff (Int.cast_ne_zero.mpr hdet)).mp hc.symm
    rw [hnum] at hq; push_cast at hq ⊢; linarith
  choose c hc using hcoeff; let y : Y := ∑ i : ι, c i • bY i
  have hφ_eq : u.flip y = φ := by
    apply bX.ext; intro k; refine mul_left_cancel₀ hdet ?_
    have h1 : u.flip y (bX k) = ∑ i : ι, M k i * c i := by simp [y, M, map_sum, map_smul, mul_comm]
    calc M.det * u.flip y (bX k)
        = ∑ i : ι, M k i * (M.det * c i) := by
          rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : ι, (M * M.adjugate) k j * φ (bX j) := by
          simp_rw [← hc, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = M.det * φ (bX k) := by rw [Matrix.mul_adjugate]; simp [Matrix.one_apply, ite_mul]
  rw [Submodule.Quotient.mk_eq_zero]; exact ⟨y, hφ_eq⟩

/-- **Right Nondegeneracy of Grothendieck's Duality Pairing**: `y ∈ Φ_v(A∨)` pairs to `0` with
every `x ∈ Φ_v(A)` if and only if `y = 0`. -/
theorem grothendieckDualityPairing_right_nondeg (hdet : (monodromyMatrix bX bY u).det ≠ 0)
    (y : monodromyCokernel u.flip) :
    (∀ x : monodromyCokernel u, grothendieckDualityPairing bX bY u hdet x y = 0) ↔ y = 0 := by
  have hdet' : (monodromyMatrix bY bX u.flip).det ≠ 0 := by
    rw [monodromyMatrix_flip, Matrix.det_transpose]; exact hdet
  have hL := grothendieckDualityPairing_left_nondeg bY bX u.flip hdet' y
  refine ⟨fun h ↦ hL.mp fun x ↦ ?_, by rintro rfl x; simp⟩
  have hx := h x; rwa [← grothendieckDualityPairing_symm bX bY u hdet x y] at hx

end Duality

end MonodromyMatrixAndOrder

/-! ### 4. Exact Behavior under Isogenies -/

section Isogenies

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
variable [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
variable [AddCommGroup X₃] [AddCommGroup Y₃]

/-- Compatibility of an isogeny-induced pair `(f* : X₂ → X₁, f_* : Y₁ → Y₂)` with monodromy
pairings `u₁, u₂`: `u₁ (f* x₂) y₁ = u₂ x₂ (f_* y₁)`. -/
@[expose] def IsIsogenyMonodromyCompat (u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ)
    (fX : X₂ →ₗ[ℤ] X₁) (fY : Y₁ →ₗ[ℤ] Y₂) : Prop :=
  ∀ x₂ : X₂, ∀ y₁ : Y₁, u₁ (fX x₂) y₁ = u₂ x₂ (fY y₁)

/-- Induced homomorphism `Φ(f) : Φ_{v,1} →+ Φ_{v,2}` on component groups. -/
@[expose] def isogenyComponentMap (u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ)
    (fX : X₂ →ₗ[ℤ] X₁) (fY : Y₁ →ₗ[ℤ] Y₂) (hcompat : IsIsogenyMonodromyCompat u₁ u₂ fX fY) :
    monodromyCokernel u₁ →+ monodromyCokernel u₂ :=
  (Submodule.mapQ (LinearMap.range u₁.flip) (LinearMap.range u₂.flip) fX.dualMap (by
    rintro _ ⟨y₁, rfl⟩; exact ⟨fY y₁, by ext x₂; exact (hcompat x₂ y₁).symm⟩)).toAddMonoidHom

@[simp] theorem isogenyComponentMap_mk (u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ)
    (fX : X₂ →ₗ[ℤ] X₁) (fY : Y₁ →ₗ[ℤ] Y₂) (hcompat : IsIsogenyMonodromyCompat u₁ u₂ fX fY)
    (φ : Module.Dual ℤ X₁) :
    isogenyComponentMap u₁ u₂ fX fY hcompat (monodromyCokernelMk u₁ φ) =
      monodromyCokernelMk u₂ (fX.dualMap φ) := rfl

theorem isogenyComponentMap_id (u : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) :
    isogenyComponentMap u u LinearMap.id LinearMap.id (fun _ _ ↦ rfl) = AddMonoidHom.id _ := by
  ext x; refine Submodule.Quotient.induction_on _ x fun _ ↦ rfl

theorem isogenyComponentMap_comp {u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ} {u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ}
    {u₃ : X₃ →ₗ[ℤ] Y₃ →ₗ[ℤ] ℤ} {fX : X₂ →ₗ[ℤ] X₁} {fY : Y₁ →ₗ[ℤ] Y₂}
    {gX : X₃ →ₗ[ℤ] X₂} {gY : Y₂ →ₗ[ℤ] Y₃}
    (hf : IsIsogenyMonodromyCompat u₁ u₂ fX fY)
    (hg : IsIsogenyMonodromyCompat u₂ u₃ gX gY) :
    isogenyComponentMap u₁ u₃ (fX.comp gX) (gY.comp fY)
        (fun x₃ y₁ ↦ (hf (gX x₃) y₁).trans (hg x₃ (fY y₁))) =
      (isogenyComponentMap u₂ u₃ gX gY hg).comp (isogenyComponentMap u₁ u₂ fX fY hf) := by
  ext x; refine Submodule.Quotient.induction_on _ x fun _ ↦ rfl

theorem isogenyComponentMap_nsmul (u : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (m : ℕ) (x : monodromyCokernel u) :
    isogenyComponentMap u u ((m : ℤ) • LinearMap.id) ((m : ℤ) • LinearMap.id)
      (fun _ _ ↦ by simp) x = m • x := by
  refine Submodule.Quotient.induction_on _ x fun φ ↦ ?_
  change monodromyCokernelMk u (((m : ℤ) • LinearMap.id).dualMap φ) = m • monodromyCokernelMk u φ
  rw [← map_nsmul]; congr 1; apply LinearMap.ext; intro v; simp

private lemma natCard_coker_eq_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (b₁ : Module.Basis ι ℤ M₁) (b₂ : Module.Basis ι ℤ M₂)
    (f : M₁ →ₗ[ℤ] M₂) (hf : Function.Injective f) :
    Nat.card (M₂ ⧸ LinearMap.range f) = (LinearMap.toMatrix b₁ b₂ f).det.natAbs := by
  have : Module.Free ℤ M₂ := Module.Free.of_basis b₂
  have : Module.Finite ℤ M₂ := Module.Finite.of_basis b₂
  let bR : Module.Basis ι ℤ (LinearMap.range f) := b₁.map (LinearEquiv.ofInjective f hf)
  rw [← Submodule.natAbs_det_basis_change b₂ (LinearMap.range f) bR]
  congr 2; rw [Module.Basis.det_apply]; congr 1
  ext i j; simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, bR]

/-- **Exact Isogeny Order Scaling Formula**:
`|Φ_{v,1}| · |coker(f*)| = |Φ_{v,2}| · |coker(f_*)|`. -/
theorem natCard_isogeny_formula {ι : Type*} [Finite ι]
    (bX₁ : Module.Basis ι ℤ X₁) (bY₁ : Module.Basis ι ℤ Y₁)
    (bX₂ : Module.Basis ι ℤ X₂) (bY₂ : Module.Basis ι ℤ Y₂)
    (u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ)
    (fX : X₂ →ₗ[ℤ] X₁) (fY : Y₁ →ₗ[ℤ] Y₂)
    (hfX : Function.Injective fX) (hfY : Function.Injective fY)
    (hcompat : IsIsogenyMonodromyCompat u₁ u₂ fX fY) :
    Nat.card (monodromyCokernel u₁) * Nat.card (X₁ ⧸ LinearMap.range fX) =
      Nat.card (monodromyCokernel u₂) * Nat.card (Y₂ ⧸ LinearMap.range fY) := by
  classical
  have := Fintype.ofFinite ι
  rw [natCard_monodromyCokernel_eq_det_natAbs bX₁ bY₁ u₁,
    natCard_monodromyCokernel_eq_det_natAbs bX₂ bY₂ u₂,
    natCard_coker_eq_det_toMatrix bX₂ bX₁ fX hfX,
    natCard_coker_eq_det_toMatrix bY₁ bY₂ fY hfY, ← Int.natAbs_mul, ← Int.natAbs_mul]
  congr 1
  have hmat : (LinearMap.toMatrix bX₂ bX₁ fX)ᵀ * monodromyMatrix bX₁ bY₁ u₁ =
      monodromyMatrix bX₂ bY₂ u₂ * LinearMap.toMatrix bY₁ bY₂ fY := by
    ext i j
    have hL : ((LinearMap.toMatrix bX₂ bX₁ fX)ᵀ * monodromyMatrix bX₁ bY₁ u₁) i j =
        u₁ (fX (bX₂ i)) (bY₁ j) := by
      rw [Matrix.mul_apply, ← vecMul_monodromyMatrix bX₁ bY₁ u₁ (fX (bX₂ i)) j]
      simp [Matrix.vecMul, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    have hR : (monodromyMatrix bX₂ bY₂ u₂ * LinearMap.toMatrix bY₁ bY₂ fY) i j =
        u₂ (bX₂ i) (fY (bY₁ j)) := by
      rw [Matrix.mul_apply, ← monodromyMatrix_mulVec bX₂ bY₂ u₂ (fY (bY₁ j)) i]
      simp [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply]
    rw [hL, hR, hcompat]
  calc (monodromyMatrix bX₁ bY₁ u₁).det * (LinearMap.toMatrix bX₂ bX₁ fX).det
      = ((LinearMap.toMatrix bX₂ bX₁ fX)ᵀ * monodromyMatrix bX₁ bY₁ u₁).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, mul_comm]
    _ = (monodromyMatrix bX₂ bY₂ u₂).det * (LinearMap.toMatrix bY₁ bY₂ fY).det := by
        rw [hmat, Matrix.det_mul]

private def snakePreKer (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ) (fX : X₂ →ₗ[ℤ] X₁) :
    Submodule ℤ (Module.Dual ℤ X₁) :=
  (LinearMap.range u₂.flip).comap fX.dualMap

section IsogenySnake

variable (u₁ : X₁ →ₗ[ℤ] Y₁ →ₗ[ℤ] ℤ) (u₂ : X₂ →ₗ[ℤ] Y₂ →ₗ[ℤ] ℤ)
variable (fX : X₂ →ₗ[ℤ] X₁) (fY : Y₁ →ₗ[ℤ] Y₂) (hcompat : IsIsogenyMonodromyCompat u₁ u₂ fX fY)

private def snakePreEquivKer :
    (isogenyComponentMap u₁ u₂ fX fY hcompat).ker ≃+
      (snakePreKer u₂ fX ⧸ (LinearMap.range u₁.flip).submoduleOf (snakePreKer u₂ fX)) := by
  let S := (LinearMap.range u₁.flip).submoduleOf (snakePreKer u₂ fX)
  let fwd : (snakePreKer u₂ fX ⧸ S) →+ (isogenyComponentMap u₁ u₂ fX fY hcompat).ker :=
    QuotientAddGroup.lift S.toAddSubgroup
      { toFun := fun φ ↦ ⟨monodromyCokernelMk u₁ φ.1, by
          rw [AddMonoidHom.mem_ker, isogenyComponentMap_mk]
          exact (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mpr φ.2⟩
        map_zero' := by ext; rfl
        map_add' := fun _ _ ↦ by ext; rfl }
      (fun φ hφ ↦ by
        ext; change Submodule.mkQ (LinearMap.range u₁.flip) φ.1 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hφ)
  refine (AddEquiv.ofBijective fwd ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]; intro q hq
    refine Submodule.Quotient.induction_on _ q (fun φ hφ ↦ ?_) hq
    have h0 : Submodule.Quotient.mk (p := LinearMap.range u₁.flip) φ.1 = 0 :=
      congrArg Subtype.val hφ
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range u₁.flip)).mp h0
  · rintro ⟨x, hx⟩; refine Submodule.Quotient.induction_on _ x (fun φ hφ ↦ ?_) hx
    have hmem : φ ∈ snakePreKer u₂ fX := by
      have h0 : Submodule.Quotient.mk (p := LinearMap.range u₂.flip) (fX.dualMap φ) = 0 := hφ
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mp h0
    exact ⟨Submodule.mkQ S ⟨φ, hmem⟩, by ext; rfl⟩

/-- **Snake Lemma Connecting Homomorphism** `∂ : ker(Φ(f)) →+ coker(f_*)` for a compatible isogeny
when `u₂ᵀ` is injective. -/
def isogenySnakeBoundary (hu₂ : Function.Injective u₂.flip) :
    (isogenyComponentMap u₁ u₂ fX fY hcompat).ker →+ (Y₂ ⧸ LinearMap.range fY) :=
  let e₂ : Y₂ ≃ₗ[ℤ] LinearMap.range u₂.flip := LinearEquiv.ofInjective u₂.flip hu₂
  let raw : snakePreKer u₂ fX →ₗ[ℤ] Y₂ :=
    e₂.symm.toLinearMap.comp (fX.dualMap.restrict (q := LinearMap.range u₂.flip) (fun _ h ↦ h))
  let S := (LinearMap.range u₁.flip).submoduleOf (snakePreKer u₂ fX)
  let lift : (snakePreKer u₂ fX ⧸ S) →+ (Y₂ ⧸ LinearMap.range fY) :=
    (Submodule.liftQ S ((Submodule.mkQ (LinearMap.range fY)).comp raw) (by
      rintro ⟨φ, hφ⟩ ⟨y₁, hy₁⟩; have hy₁' : u₁.flip y₁ = φ := hy₁
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have hraw : raw ⟨φ, hφ⟩ = fY y₁ := hu₂ <| by
        have h1 : u₂.flip (raw ⟨φ, hφ⟩) = fX.dualMap φ :=
          congrArg Subtype.val (e₂.apply_symm_apply ⟨fX.dualMap φ, hφ⟩)
        rw [h1, ← hy₁']; ext x₂; exact hcompat x₂ y₁
      rw [hraw]; exact ⟨y₁, rfl⟩)).toAddMonoidHom
  lift.comp (snakePreEquivKer u₁ u₂ fX fY hcompat).toAddMonoidHom

theorem isogenySnakeBoundary_apply (hu₂ : Function.Injective u₂.flip)
    (φ : Module.Dual ℤ X₁) (y₂ : Y₂) (hy₂ : fX.dualMap φ = u₂.flip y₂)
    (hk : monodromyCokernelMk u₁ φ ∈ (isogenyComponentMap u₁ u₂ fX fY hcompat).ker) :
    isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂ ⟨monodromyCokernelMk u₁ φ, hk⟩ =
      Submodule.mkQ (LinearMap.range fY) y₂ := by
  let S := (LinearMap.range u₁.flip).submoduleOf (snakePreKer u₂ fX)
  have hmem : φ ∈ snakePreKer u₂ fX := ⟨y₂, hy₂.symm⟩
  have heq : snakePreEquivKer u₁ u₂ fX fY hcompat ⟨monodromyCokernelMk u₁ φ, hk⟩ =
      Submodule.mkQ S ⟨φ, hmem⟩ := by
    apply (snakePreEquivKer u₁ u₂ fX fY hcompat).symm.injective
    rw [AddEquiv.symm_apply_apply]; ext; rfl
  dsimp only [isogenySnakeBoundary, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [heq, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.comp_apply]; congr 1; apply hu₂
  exact (congrArg Subtype.val
    ((LinearEquiv.ofInjective u₂.flip hu₂).apply_symm_apply ⟨fX.dualMap φ, hmem⟩)).trans hy₂

/-- **Snake Injectivity**: when `(f*)∨` is injective, `∂ : ker(Φ(f)) →+ coker(f_*)` is injective.
-/
theorem isogenySnakeBoundary_injective (hu₂ : Function.Injective u₂.flip)
    (hfXDual : Function.Injective fX.dualMap) :
    Function.Injective (isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨x, hx⟩ h0; ext
  refine Submodule.Quotient.induction_on _ x (fun φ hφ h0' ↦ ?_) hx h0
  obtain ⟨y₂, hy₂⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mp hφ
  change isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂ ⟨monodromyCokernelMk u₁ φ, hφ⟩ = 0 at h0'
  rw [isogenySnakeBoundary_apply u₁ u₂ fX fY hcompat hu₂ φ y₂ hy₂.symm hφ,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0'
  obtain ⟨y₁, rfl⟩ := h0'
  have hφ_eq : φ = u₁.flip y₁ := hfXDual <| by rw [← hy₂]; ext x₂; exact (hcompat x₂ y₁).symm
  change Submodule.Quotient.mk φ = 0; rw [Submodule.Quotient.mk_eq_zero]; exact ⟨y₁, hφ_eq.symm⟩

/-- Induced map `ū₂ : coker(f_*) →+ coker((f*)∨)` in the isogeny snake sequence. -/
@[expose] def isogenySnakeMidMap :
    (Y₂ ⧸ LinearMap.range fY) →+ (Module.Dual ℤ X₂ ⧸ LinearMap.range fX.dualMap) :=
  (Submodule.mapQ (LinearMap.range fY) (LinearMap.range fX.dualMap) u₂.flip (by
    rintro _ ⟨y₁, rfl⟩; exact ⟨u₁.flip y₁, by ext x₂; exact hcompat x₂ y₁⟩)).toAddMonoidHom

/-- Induced surjection `coker((f*)∨) →+ coker(Φ(f))` in the isogeny snake sequence. -/
@[expose] def isogenySnakeCokerMap :
    (Module.Dual ℤ X₂ ⧸ LinearMap.range fX.dualMap) →+
      (monodromyCokernel u₂ ⧸ (isogenyComponentMap u₁ u₂ fX fY hcompat).range) :=
  QuotientAddGroup.lift (LinearMap.range fX.dualMap).toAddSubgroup
    ((QuotientAddGroup.mk' (isogenyComponentMap u₁ u₂ fX fY hcompat).range).comp
      (monodromyCokernelMk u₂))
    (fun ψ ⟨φ, hφ⟩ ↦ by
      rw [← hφ]; change QuotientAddGroup.mk (monodromyCokernelMk u₂ (fX.dualMap φ)) = 0
      rw [QuotientAddGroup.eq_zero_iff]; exact ⟨monodromyCokernelMk u₁ φ, rfl⟩)

/-- **Exactness at `coker(f_*)`**: `range(∂) = ker(ū₂)` in the four-term isogeny snake sequence. -/
theorem isogenySnake_exact_at_cokerY (hu₂ : Function.Injective u₂.flip) :
    (isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂).range =
      (isogenySnakeMidMap u₁ u₂ fX fY hcompat).ker := by
  ext z; refine Submodule.Quotient.induction_on _ z fun y₂ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, hEq⟩; refine Submodule.Quotient.induction_on _ x (fun φ hφ hEq' ↦ ?_) hx hEq
    obtain ⟨y₂', hy₂'⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mp hφ
    change isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂ ⟨monodromyCokernelMk u₁ φ, hφ⟩ = _ at hEq'
    rw [isogenySnakeBoundary_apply u₁ u₂ fX fY hcompat hu₂ φ y₂' hy₂'.symm hφ] at hEq'
    rw [AddMonoidHom.mem_ker, ← hEq']
    change Submodule.mkQ (LinearMap.range fX.dualMap) (u₂.flip y₂') = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hy₂']; exact ⟨φ, rfl⟩
  · intro hker; rw [AddMonoidHom.mem_ker] at hker
    change Submodule.mkQ (LinearMap.range fX.dualMap) (u₂.flip y₂) = 0 at hker
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker; obtain ⟨φ, hφ⟩ := hker
    have hk : monodromyCokernelMk u₁ φ ∈ (isogenyComponentMap u₁ u₂ fX fY hcompat).ker := by
      rw [AddMonoidHom.mem_ker, isogenyComponentMap_mk, hφ]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mpr ⟨y₂, rfl⟩
    exact ⟨⟨monodromyCokernelMk u₁ φ, hk⟩,
      isogenySnakeBoundary_apply u₁ u₂ fX fY hcompat hu₂ φ y₂ hφ hk⟩

/-- **Exactness at `coker((f*)∨)` and Surjectivity**: `range(ū₂) = ker(coker((f*)∨) → coker Φ(f))`
and the final map is surjective. -/
theorem isogenySnake_exact_at_cokerXDual :
    (isogenySnakeMidMap u₁ u₂ fX fY hcompat).range =
        (isogenySnakeCokerMap u₁ u₂ fX fY hcompat).ker ∧
      Function.Surjective (isogenySnakeCokerMap u₁ u₂ fX fY hcompat) := by
  refine ⟨?_, fun q ↦ QuotientAddGroup.induction_on q fun x ↦
    Submodule.Quotient.induction_on _ x fun ψ ↦ ⟨Submodule.mkQ (LinearMap.range fX.dualMap) ψ, rfl⟩⟩
  ext w; refine Submodule.Quotient.induction_on _ w fun ψ ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩; refine Submodule.Quotient.induction_on _ z (fun y₂ hy₂ ↦ ?_) hz
    rw [AddMonoidHom.mem_ker, ← hy₂]
    change QuotientAddGroup.mk (monodromyCokernelMk u₂ (u₂.flip y₂)) = 0
    have h0 : monodromyCokernelMk u₂ (u₂.flip y₂) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range u₂.flip)).mpr ⟨y₂, rfl⟩
    rw [h0, QuotientAddGroup.mk_zero]
  · intro hker; rw [AddMonoidHom.mem_ker] at hker
    change QuotientAddGroup.mk (monodromyCokernelMk u₂ ψ) = 0 at hker
    rw [QuotientAddGroup.eq_zero_iff] at hker; obtain ⟨x, hx⟩ := hker
    refine Submodule.Quotient.induction_on _ x (fun φ hφ ↦ ?_) hx
    have hφ' : monodromyCokernelMk u₂ (fX.dualMap φ) = monodromyCokernelMk u₂ ψ := hφ
    have hdiff : ψ - fX.dualMap φ ∈ LinearMap.range u₂.flip := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      change monodromyCokernelMk u₂ ψ - monodromyCokernelMk u₂ (fX.dualMap φ) = 0
      rw [hφ', sub_self]
    obtain ⟨y₂, hy₂⟩ := hdiff; refine ⟨Submodule.mkQ (LinearMap.range fY) y₂, ?_⟩
    change Submodule.mkQ (LinearMap.range fX.dualMap) (u₂.flip y₂) =
      Submodule.mkQ (LinearMap.range fX.dualMap) ψ
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hy₂]
    exact ⟨-φ, by simp⟩

/-- When `f* : X₂ → X₁` is bijective and `u₂ᵀ` is injective, `Φ(f)` is surjective and
`∂ : ker(Φ(f)) →+ coker(f_*)` is bijective. -/
theorem isogenyComponentMap_surjective_of_bijective_fX
    (hfX : Function.Bijective fX) (hu₂ : Function.Injective u₂.flip) :
    Function.Surjective (isogenyComponentMap u₁ u₂ fX fY hcompat) ∧
      Function.Bijective (isogenySnakeBoundary u₁ u₂ fX fY hcompat hu₂) := by
  let eX : X₂ ≃ₗ[ℤ] X₁ := LinearEquiv.ofBijective fX hfX
  have hdualBij : Function.Bijective fX.dualMap := by
    have heq : fX.dualMap = (eX.dualMap : Module.Dual ℤ X₁ →ₗ[ℤ] Module.Dual ℤ X₂) := by
      ext φ x₂; rfl
    rw [heq]; exact eX.dualMap.bijective
  refine ⟨?_, isogenySnakeBoundary_injective u₁ u₂ fX fY hcompat hu₂ hdualBij.1, ?_⟩
  · intro z; refine Submodule.Quotient.induction_on _ z fun ψ ↦ ?_
    obtain ⟨φ, rfl⟩ := hdualBij.2 ψ; exact ⟨monodromyCokernelMk u₁ φ, rfl⟩
  · intro z; have hmem : z ∈ (isogenySnakeMidMap u₁ u₂ fX fY hcompat).ker := by
      refine Submodule.Quotient.induction_on _ z fun y₂ ↦ ?_
      rw [AddMonoidHom.mem_ker]; change Submodule.mkQ (LinearMap.range fX.dualMap) (u₂.flip y₂) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hdualBij.2 (u₂.flip y₂)
    rwa [← isogenySnake_exact_at_cokerY u₁ u₂ fX fY hcompat hu₂] at hmem

/-- When `f_* : Y₁ → Y₂` is surjective and `(f*)∨`, `u₂ᵀ` are injective, `Φ(f)` is injective. -/
theorem isogenyComponentMap_injective_of_surjective_fY
    (hfY : Function.Surjective fY) (hu₂ : Function.Injective u₂.flip)
    (hfXDual : Function.Injective fX.dualMap) :
    Function.Injective (isogenyComponentMap u₁ u₂ fX fY hcompat) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hsub : Subsingleton (Y₂ ⧸ LinearMap.range fY) := by
    rw [LinearMap.range_eq_top.mpr hfY]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  have hk0 : (⟨x, hx⟩ : (isogenyComponentMap u₁ u₂ fX fY hcompat).ker) = 0 :=
    isogenySnakeBoundary_injective u₁ u₂ fX fY hcompat hu₂ hfXDual (Subsingleton.elim _ _)
  exact congrArg Subtype.val hk0

end IsogenySnake

end Isogenies

/-! ### 5. Exact Behavior under Ramified Base Change -/

section RamifiedBaseChange

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Monodromy pairing after ramified DVR base change of ramification index `e`: `u_{K'} = e · u`.
-/
@[expose] def baseChangeMonodromy (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ :=
  (e : ℤ) • u

@[simp] theorem baseChangeMonodromy_apply (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (x : X) (y : Y) :
    baseChangeMonodromy e u x y = (e : ℤ) * u x y := rfl

theorem baseChangeMonodromy_mul (e₁ e₂ : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    baseChangeMonodromy e₂ (baseChangeMonodromy e₁ u) = baseChangeMonodromy (e₁ * e₂) u := by
  ext x y; simp only [baseChangeMonodromy_apply, Nat.cast_mul]; ring

theorem monodromyMatrix_baseChange {ι : Type*} (bX : Module.Basis ι ℤ X)
    (bY : Module.Basis ι ℤ Y) (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    monodromyMatrix bX bY (baseChangeMonodromy e u) = (e : ℤ) • monodromyMatrix bX bY u := rfl

theorem baseChangeMonodromy_isNondegenerate {e : ℕ} (he : 0 < e) {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
    (hu : IsNondegenerateMonodromy u) : IsNondegenerateMonodromy (baseChangeMonodromy e u) := by
  refine ⟨hu.1, hu.2.1, ?_, hu.2.2.2⟩
  rw [injective_iff_map_eq_zero]; intro y hy
  apply hu.2.2.1; rw [map_zero]; ext x
  have h1 : (e : ℤ) * u x y = 0 := by simpa [baseChangeMonodromy] using LinearMap.congr_fun hy x
  exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr he.ne')

theorem baseChangeMonodromy_isSymmetricPolarized {e : ℕ} (he : 0 < e) {u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
    {pol : Y →ₗ[ℤ] X} (h : IsSymmetricPolarizedMonodromy u pol) :
    IsSymmetricPolarizedMonodromy (baseChangeMonodromy e u) pol :=
  ⟨h.1, fun y₁ y₂ ↦ by simp [baseChangeMonodromy_apply, h.2.1 y₁ y₂],
    fun y hy ↦ mul_pos (Int.natCast_pos.mpr he) (h.2.2 y hy)⟩

/-- Canonical base-change homomorphism `β_e : Φ_v →+ Φ_{v'}` induced by `φ ↦ e • φ` on `X∨`. -/
@[expose] def baseChangeComponentMap (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    monodromyCokernel u →+ monodromyCokernel (baseChangeMonodromy e u) :=
  (Submodule.mapQ (LinearMap.range u.flip) (LinearMap.range (baseChangeMonodromy e u).flip)
    ((e : ℤ) • LinearMap.id) (by
      rintro _ ⟨y, rfl⟩; exact ⟨y, by ext x; simp [baseChangeMonodromy]⟩)).toAddMonoidHom

@[simp] theorem baseChangeComponentMap_mk (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (φ : Module.Dual ℤ X) :
    baseChangeComponentMap e u (monodromyCokernelMk u φ) =
      monodromyCokernelMk (baseChangeMonodromy e u) ((e : ℤ) • φ) := rfl

/-- **Ramified Base-Change Injectivity** (BLR §9.6; SGA 7 I, Exposé IX, §11.5): for every
ramification index `e > 0`, `β_e : Φ_v →+ Φ_{v'}` is injective. -/
theorem baseChangeComponentMap_injective {e : ℕ} (he : 0 < e) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Function.Injective (baseChangeComponentMap e u) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  refine Submodule.Quotient.induction_on _ x (fun φ hφ ↦ ?_) hx
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (baseChangeMonodromy e u).flip)).mp hφ
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨y, LinearMap.ext fun v ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne') ?_⟩
  simpa [baseChangeMonodromy] using LinearMap.congr_fun hy v

/-- **Unramified Invariance**: for `e = 1`, `β₁ : Φ_v →+ Φ_{v'}` is bijective. -/
theorem baseChangeComponentMap_one_bijective (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    Function.Bijective (baseChangeComponentMap 1 u) := by
  refine ⟨baseChangeComponentMap_injective Nat.one_pos u, fun z ↦
    Submodule.Quotient.induction_on _ z fun φ ↦ ⟨monodromyCokernelMk u φ, ?_⟩⟩
  rw [baseChangeComponentMap_mk]; simp; rfl

/-- **Exact Cokernel of Ramified Base Change**: `coker(β_e) ≃+ (ι → ZMod e)`, giving
`0 → Φ_v → Φ_{v'} → (ℤ/eℤ)^r → 0` for `e > 0`. -/
@[expose] def baseChangeComponentMapCokernelEquiv {ι : Type*}
    (bX : Module.Basis ι ℤ X) (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) :
    (monodromyCokernel (baseChangeMonodromy e u) ⧸ (baseChangeComponentMap e u).range) ≃+
      (ι → ZMod e) := by
  let proj : Module.Dual ℤ X →+ (ι → ZMod e) :=
    { toFun := fun φ i ↦ (φ (bX i) : ZMod e), map_zero' := by ext i; simp
      map_add' := fun _ _ ↦ by ext i; simp }
  let lift1 : monodromyCokernel (baseChangeMonodromy e u) →+ (ι → ZMod e) :=
    QuotientAddGroup.lift (LinearMap.range (baseChangeMonodromy e u).flip).toAddSubgroup proj
      (fun φ ⟨y, hy⟩ ↦ by
        rw [← hy]; ext i; change (((e : ℤ) * u (bX i) y : ℤ) : ZMod e) = 0; push_cast; simp)
  let lift2 : (monodromyCokernel (baseChangeMonodromy e u) ⧸ (baseChangeComponentMap e u).range) →+
      (ι → ZMod e) :=
    QuotientAddGroup.lift (baseChangeComponentMap e u).range lift1 (by
      rintro _ ⟨x, rfl⟩; refine Submodule.Quotient.induction_on _ x fun φ ↦ ?_
      change lift1 (monodromyCokernelMk (baseChangeMonodromy e u) ((e : ℤ) • φ)) = 0
      ext i; change (((e : ℤ) * φ (bX i) : ℤ) : ZMod e) = 0; push_cast; simp)
  refine AddEquiv.ofBijective lift2 ⟨?_, fun f ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    refine QuotientAddGroup.induction_on q (fun x hx ↦
      Submodule.Quotient.induction_on _ x (fun φ hφ ↦ ?_) hx) hq
    choose c hc using fun i : ι ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (φ (bX i)) e).mp (congrFun hφ i)
    have hφ_eq : (e : ℤ) • (bX.constr ℤ c : Module.Dual ℤ X) = φ := bX.ext fun i ↦ by
      rw [LinearMap.smul_apply, Module.Basis.constr_basis, smul_eq_mul, hc i]
    change QuotientAddGroup.mk (monodromyCokernelMk (baseChangeMonodromy e u) φ) = 0
    rw [QuotientAddGroup.eq_zero_iff, ← hφ_eq]; exact ⟨monodromyCokernelMk u (bX.constr ℤ c), rfl⟩
  · choose c hc using fun i : ι ↦ ZMod.intCast_surjective (f i)
    refine ⟨QuotientAddGroup.mk (monodromyCokernelMk (baseChangeMonodromy e u) (bX.constr ℤ c)), ?_⟩
    ext i; change (((bX.constr ℤ c : Module.Dual ℤ X) (bX i) : ℤ) : ZMod e) = f i
    rw [Module.Basis.constr_basis, hc i]

@[simp] theorem baseChangeComponentMapCokernelEquiv_mk {ι : Type*}
    (bX : Module.Basis ι ℤ X) (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (φ : Module.Dual ℤ X) (i : ι) :
    baseChangeComponentMapCokernelEquiv bX e u
      (QuotientAddGroup.mk (monodromyCokernelMk (baseChangeMonodromy e u) φ)) i =
        (φ (bX i) : ZMod e) := rfl

/-- **Exact Ramified Base-Change Order Scaling Law**: `|Φ_{v'}| = e^{rank X} · |Φ_v|`. -/
theorem natCard_baseChangeMonodromyCokernel [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] (e : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    Nat.card (monodromyCokernel (baseChangeMonodromy e u)) =
      e ^ Module.finrank ℤ X * Nat.card (monodromyCokernel u) := by
  let bX := Module.Free.chooseBasis ℤ X; let bY₀ := Module.Free.chooseBasis ℤ Y
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Y) =
      Fintype.card (Module.Free.ChooseBasisIndex ℤ X) := by
    rw [← Module.finrank_eq_card_basis bY₀, ← Module.finrank_eq_card_basis bX, hrank]
  let bY := bY₀.reindex (Fintype.equivOfCardEq hcard)
  rw [natCard_monodromyCokernel_eq_det_natAbs bX bY (baseChangeMonodromy e u),
    natCard_monodromyCokernel_eq_det_natAbs bX bY u,
    monodromyMatrix_baseChange bX bY e u, Matrix.det_smul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast, ← Module.finrank_eq_card_basis bX]

theorem baseChangeComponentMap_comp (e₁ e₂ : ℕ) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (φ : Module.Dual ℤ X) :
    baseChangeComponentMap e₂ (baseChangeMonodromy e₁ u)
      (baseChangeComponentMap e₁ u (monodromyCokernelMk u φ)) =
      monodromyCokernelMk (baseChangeMonodromy e₂ (baseChangeMonodromy e₁ u))
        (((e₁ * e₂ : ℕ) : ℤ) • φ) := by
  rw [baseChangeComponentMap_mk, baseChangeComponentMap_mk, smul_smul, Nat.cast_mul, mul_comm]

end RamifiedBaseChange

/-! ### 6. Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Rank-1 monodromy pairing `u_n(x, y) = n · x₀ · y₀` of a multiplicative Tate curve `I_n`. -/
@[expose] def tateCurvePairing (n : ℕ) : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) →ₗ[ℤ] ℤ :=
  pairingOfMatrix !![(n : ℤ)]

/-- Explicit isomorphism `coker(u_n) ≃+ ZMod n` for the rank-1 multiplicative Tate curve pairing.
-/
@[expose] def tateCurvePairingEquivZMod (n : ℕ) :
    monodromyCokernel (tateCurvePairing n) ≃+ ZMod n := by
  let b := Pi.basisFun ℤ (Fin 1)
  let δ : Module.Dual ℤ (Fin 1 → ℤ) →+ ZMod n :=
    { toFun := fun φ ↦ (φ (b 0) : ZMod n), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  refine monodromyPresentationEquiv (tateCurvePairing n) δ ⟨fun a ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective a; refine ⟨b.constr ℤ (fun _ ↦ k), ?_⟩
    change ((b.constr ℤ (fun _ ↦ k) (b 0) : ℤ) : ZMod n) = a; rw [Module.Basis.constr_basis, hk]
  · ext φ; simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    refine ⟨fun h0 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (φ (b 0)) n).mp h0
      refine ⟨fun _ ↦ k, b.ext fun i ↦ ?_⟩; fin_cases i
      change (tateCurvePairing n) (b 0) (fun _ ↦ k) = φ (b 0)
      rw [hk]; simp [tateCurvePairing, pairingOfMatrix, b, Matrix.mulVec, dotProduct]
    · rw [← hy]; change ((tateCurvePairing n (b 0) y : ℤ) : ZMod n) = 0
      simp [tateCurvePairing, pairingOfMatrix, b, Matrix.mulVec, dotProduct]

/-- **Concrete Ground Realization 1 (Multiplicative Tate Curve `I₅`)**: `u₅(x, y) = 5 x y` is
symmetric positive-definite and nondegenerate, `Φ_v ≃+ ℤ/5ℤ` has order `5`, Grothendieck's duality
pairing evaluates to `[1/5] ∈ ℚ/ℤ` on generators, and ramified base change `e = 3` gives `15`. -/
theorem tateCurveFive_componentGroup_invariants :
    let b := Pi.basisFun ℤ (Fin 1)
    IsSymmetricPolarizedMonodromy (tateCurvePairing 5) LinearMap.id ∧
      IsNondegenerateMonodromy (tateCurvePairing 5) ∧
      Nonempty (monodromyCokernel (tateCurvePairing 5) ≃+ ZMod 5) ∧
      Nat.card (monodromyCokernel (tateCurvePairing 5)) = 5 ∧
      Nat.card (monodromyCokernel (baseChangeMonodromy 3 (tateCurvePairing 5))) = 15 ∧
      grothendieckDualityPairing b b (tateCurvePairing 5)
          (by rw [tateCurvePairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_one]; decide)
          (monodromyCokernelMk _ (b.dualBasis 0)) (monodromyCokernelMk _ (b.dualBasis 0)) =
        QuotientAddGroup.mk ((1 : ℚ) / 5) := by
  let b := Pi.basisFun ℤ (Fin 1)
  have hpol : IsSymmetricPolarizedMonodromy (tateCurvePairing 5) LinearMap.id :=
    ⟨Function.injective_id, fun y₁ y₂ ↦ by
        simp [tateCurvePairing, pairingOfMatrix, Matrix.mulVec, dotProduct]; ring,
      fun y hy ↦ by
        have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by ext i; fin_cases i; exact h0)
        have hval : tateCurvePairing 5 y y = 5 * (y 0) ^ 2 := by
          simp [tateCurvePairing, pairingOfMatrix, Matrix.mulVec, dotProduct]; ring
        rw [LinearMap.id_apply, hval]; nlinarith [sq_pos_of_ne_zero hy0]⟩
  have hcard5 : Nat.card (monodromyCokernel (tateCurvePairing 5)) = 5 := by
    rw [natCard_monodromyCokernel_eq_det_natAbs b b (tateCurvePairing 5),
      tateCurvePairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_one]; decide
  have hcard15 :
      Nat.card (monodromyCokernel (baseChangeMonodromy 3 (tateCurvePairing 5))) = 15 := by
    rw [natCard_baseChangeMonodromyCokernel 3 (tateCurvePairing 5) rfl, hcard5,
      Module.finrank_fin_fun]; norm_num
  have hdual : grothendieckDualityPairing b b (tateCurvePairing 5)
      (by rw [tateCurvePairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_one]; decide)
      (monodromyCokernelMk _ (b.dualBasis 0)) (monodromyCokernelMk _ (b.dualBasis 0)) =
      QuotientAddGroup.mk ((1 : ℚ) / 5) := by
    rw [grothendieckDualityPairing_mk, tateCurvePairing, monodromyMatrix_pairingOfMatrix]
    simp [Matrix.adjugate_fin_one]
  exact ⟨hpol, hpol.isNondegenerateMonodromy rfl, ⟨tateCurvePairingEquivZMod 5⟩, hcard5,
    hcard15, hdual⟩

/-- Non-diagonal rank-2 monodromy pairing `U = [[4, 2], [2, 4]]` (det `12`). -/
@[expose] def abelianSurfacePairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  pairingOfMatrix !![(4 : ℤ), 2; 2, 4]

/-- Isogenous rank-2 monodromy pairing `U₁ = [[2, 1], [1, 2]]` (det `3`). -/
@[expose] def abelianSurfaceSubPairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  pairingOfMatrix !![(2 : ℤ), 1; 1, 2]

/-- **Concrete Ground Realization 2 (Rank-2 Abelian Surface Degeneration, Isogeny, and Base
Change)**: `U = [[4, 2], [2, 4]]` is symmetric positive-definite and nondegenerate with
`|Φ_v| = 12`, base change of index `e = 2` gives `|Φ_{v'}| = 48`, and the compatible isogeny
`(2·id, id)` from `U₁ = [[2, 1], [1, 2]]` (`|Φ_{v,1}| = 3`) induces an injective map on component
groups. -/
theorem abelianSurfaceRankTwo_componentGroup_invariants :
    IsSymmetricPolarizedMonodromy abelianSurfacePairing LinearMap.id ∧
      IsNondegenerateMonodromy abelianSurfacePairing ∧
      Nat.card (monodromyCokernel abelianSurfacePairing) = 12 ∧
      Nat.card (monodromyCokernel (baseChangeMonodromy 2 abelianSurfacePairing)) = 48 ∧
      Nat.card (monodromyCokernel abelianSurfaceSubPairing) = 3 ∧
      IsIsogenyMonodromyCompat abelianSurfaceSubPairing abelianSurfacePairing
        ((2 : ℤ) • LinearMap.id) LinearMap.id ∧
      Function.Injective
        (isogenyComponentMap abelianSurfaceSubPairing abelianSurfacePairing
          ((2 : ℤ) • LinearMap.id) LinearMap.id (fun x y ↦ by
            simp [abelianSurfaceSubPairing, abelianSurfacePairing, pairingOfMatrix, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two]; ring)) := by
  let b := Pi.basisFun ℤ (Fin 2)
  have hpol : IsSymmetricPolarizedMonodromy abelianSurfacePairing LinearMap.id :=
    ⟨Function.injective_id, fun y₁ y₂ ↦ by
        simp [abelianSurfacePairing, pairingOfMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring,
      fun y hy ↦ by
        have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hy (by ext i; fin_cases i <;> simp [hall.1, hall.2])
        have hsq : abelianSurfacePairing y y = (2 * y 0 + y 1) ^ 2 + 3 * (y 1) ^ 2 := by
          simp [abelianSurfacePairing, pairingOfMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        rw [LinearMap.id_apply, hsq]
        rcases hne with h0 | h1
        · by_cases hy1 : y 1 = 0
          · rw [hy1]; nlinarith [sq_pos_of_ne_zero h0]
          · nlinarith [sq_nonneg (2 * y 0 + y 1), sq_pos_of_ne_zero hy1]
        · nlinarith [sq_nonneg (2 * y 0 + y 1), sq_pos_of_ne_zero h1]⟩
  have hnd := hpol.isNondegenerateMonodromy rfl
  have hcard12 : Nat.card (monodromyCokernel abelianSurfacePairing) = 12 := by
    rw [natCard_monodromyCokernel_eq_det_natAbs b b abelianSurfacePairing,
      abelianSurfacePairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_two]; decide
  have hcompat : IsIsogenyMonodromyCompat abelianSurfaceSubPairing abelianSurfacePairing
      ((2 : ℤ) • LinearMap.id) LinearMap.id := fun x y ↦ by
    simp [abelianSurfaceSubPairing, abelianSurfacePairing, pairingOfMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]; ring
  have hfXDual : Function.Injective (((2 : ℤ) • (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] _)).dualMap) :=
    (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ LinearMap.ext fun x ↦ by
      have h1 := LinearMap.congr_fun hφ x
      rw [LinearMap.dualMap_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
        smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by decide)
  exact ⟨hpol, hnd, hcard12,
    by rw [natCard_baseChangeMonodromyCokernel 2 abelianSurfacePairing rfl, hcard12,
         Module.finrank_fin_fun]; norm_num,
    by rw [natCard_monodromyCokernel_eq_det_natAbs b b abelianSurfaceSubPairing,
         abelianSurfaceSubPairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_two]; decide,
    hcompat,
    isogenyComponentMap_injective_of_surjective_fY _ _ _ _ hcompat Function.surjective_id
      hnd.2.2.1 hfXDual⟩

/-- Singular positive-semidefinite rank-2 pairing `[[1, 0], [0, 0]]`. -/
@[expose] def degenerateRankTwoPairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  pairingOfMatrix !![(1 : ℤ), 0; 0, 0]

/-- **Sharpness Counterexample 1**: singular `[[1, 0], [0, 0]]` fails nondegeneracy and has an
infinite cokernel (`Nat.card = 0`). -/
theorem degenerateRankTwoPairing_not_finite :
    ¬ IsNondegenerateMonodromy degenerateRankTwoPairing ∧
      ¬ Finite (monodromyCokernel degenerateRankTwoPairing) ∧
      Nat.card (monodromyCokernel degenerateRankTwoPairing) = 0 := by
  let b := Pi.basisFun ℤ (Fin 2)
  have hdet0 : (monodromyMatrix b b degenerateRankTwoPairing).det = 0 := by
    rw [degenerateRankTwoPairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_two]; decide
  have hnotNd : ¬ IsNondegenerateMonodromy degenerateRankTwoPairing := by
    rw [isNondegenerateMonodromy_iff_det_ne_zero b b degenerateRankTwoPairing]
    exact not_not.mpr hdet0
  exact ⟨hnotNd, by rwa [finite_monodromyCokernel_iff degenerateRankTwoPairing rfl],
    by rw [natCard_monodromyCokernel_eq_det_natAbs b b degenerateRankTwoPairing, hdet0]; rfl⟩

/-- Unimodular indefinite rank-2 pairing `[[1, 0], [0, -1]]`. -/
@[expose] def indefiniteRankTwoPairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  pairingOfMatrix !![(1 : ℤ), 0; 0, -1]

/-- **Sharpness Counterexample 2**: `[[1, 0], [0, -1]]` is nondegenerate (`|Φ_v| = 1`), yet fails
`IsSymmetricPolarizedMonodromy` with respect to the identity polarization `LinearMap.id`. -/
theorem indefiniteRankTwoPairing_nondegenerate_not_polarized :
    IsNondegenerateMonodromy indefiniteRankTwoPairing ∧
      Nat.card (monodromyCokernel indefiniteRankTwoPairing) = 1 ∧
      ¬ IsSymmetricPolarizedMonodromy indefiniteRankTwoPairing LinearMap.id := by
  let b := Pi.basisFun ℤ (Fin 2)
  have hdet : (monodromyMatrix b b indefiniteRankTwoPairing).det = -1 := by
    rw [indefiniteRankTwoPairing, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_two]; decide
  refine ⟨(isNondegenerateMonodromy_iff_det_ne_zero b b _).mpr (by rw [hdet]; decide),
    by rw [natCard_monodromyCokernel_eq_det_natAbs b b _, hdet]; decide, fun hpol ↦ ?_⟩
  have hpos : 0 < indefiniteRankTwoPairing (b 1) (b 1) := hpol.2.2 (b 1) (b.ne_zero 1)
  have hneg : indefiniteRankTwoPairing (b 1) (b 1) = -1 := by
    simp [indefiniteRankTwoPairing, pairingOfMatrix, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  omega

/-- **Sharpness Counterexample 3**: `e = 0` on `u₅` breaks injectivity of `β_0` and makes
`coker(0 · u₅)` infinite. -/
theorem baseChangeComponentMap_zero_not_injective_tate :
    ¬ Function.Injective (baseChangeComponentMap 0 (tateCurvePairing 5)) ∧
      ¬ Finite (monodromyCokernel (baseChangeMonodromy 0 (tateCurvePairing 5))) := by
  let b := Pi.basisFun ℤ (Fin 1)
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · let φ : Module.Dual ℤ (Fin 1 → ℤ) := b.dualBasis 0
    have h0 : baseChangeComponentMap 0 (tateCurvePairing 5)
        (monodromyCokernelMk (tateCurvePairing 5) φ) =
        baseChangeComponentMap 0 (tateCurvePairing 5) 0 := by
      rw [baseChangeComponentMap_mk, map_zero, Nat.cast_zero, zero_smul]; rfl
    have hZ : tateCurvePairingEquivZMod 5 (monodromyCokernelMk (tateCurvePairing 5) φ) = 0 := by
      rw [hinj h0, map_zero]
    change (φ (b 0) : ZMod 5) = 0 at hZ
    have h1 : φ (b 0) = 1 := by simp [φ]
    rw [h1] at hZ; exact (by decide : (1 : ZMod 5) ≠ 0) hZ
  · rw [finite_monodromyCokernel_iff (baseChangeMonodromy 0 (tateCurvePairing 5)) rfl,
      isNondegenerateMonodromy_iff_det_ne_zero b b (baseChangeMonodromy 0 (tateCurvePairing 5)),
      monodromyMatrix_baseChange, Nat.cast_zero, zero_smul, Matrix.det_zero]
    exact not_not.mpr rfl

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.AbelianVariety
