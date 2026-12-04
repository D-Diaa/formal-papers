/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlChernBundle
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlChernChar
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTorus
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Künneth Slice Chern Classes of Finite-Group Complex Representations

Building on `GlChernBundle`, `GlChernChar`, `GlCohomCompare`, `GlCohomTorus`, and
`AlgebraicTopology.CharacteristicClass.ChernPolynomial`, this module constructs all mod-`ℓ`
Chern classes `repChernRing` / `repChernClass` of finite-group complex representations via the
natural Künneth slice dual to `c_1(χ_ℓ)^{N - j}` and proves exact Whitney splitting into
`AlgebraicTopology.chernClass` on every finite-order diagonal representation `diagCharRep`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958),
  137–154.
-/

public noncomputable section

open CategoryTheory ContinuousLinearMap Limits MonoidalCategory Module Polynomial TauCeti
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Künneth Even Slice and Representation Chern Classes -/

section KunnethChern

/-- Raw `ZMod ℓ`-linear functional on `CohomologyRing (ZMod ℓ) (CyclicGrp ℓ)` extracting the
coefficient of `(cyclicRingX ℓ ℓ) ^ a`, uniformly for both `ℓ = 2` and odd primes `ℓ`. -/
private def cyclicEvenRawDual (ℓ a : ℕ) [Fact ℓ.Prime] :
    groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
  if h2 : ℓ = 2 then
    h2 ▸ ((Polynomial.lcoeff (ZMod 2) (2 * a)).comp
      cyclicTwoCohomologyRingEquivPoly.symm.toLinearMap)
  else
    let e := cyclicCohomologyRingEquivPolyExt ℓ ℓ (dvd_refl ℓ) (Or.inl h2)
    { toFun := fun z ↦ ((e.symm z).coeff ∅).coeff (Finsupp.single 0 a)
      map_add' := fun x y ↦ by
        rw [map_add, PolyExtAlg.add_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun c x ↦ by
        rw [map_smul, PolyExtAlg.smul_coeff, MvPolynomial.coeff_smul]; rfl }

private lemma cyclicEvenRawDual_cyclicRingX_pow (ℓ a b : ℕ) [Fact ℓ.Prime] :
    cyclicEvenRawDual ℓ a ((cyclicRingX ℓ ℓ) ^ b) = if b = a then 1 else 0 := by
  unfold cyclicEvenRawDual
  by_cases h2 : ℓ = 2
  · subst h2
    rw [dite_eq_left rfl]
    have hx : cyclicRingX 2 2 =
        cyclicTwoCohomologyRingEquivPoly ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) := by
      rw [map_pow, cyclicTwoCohomologyRingEquivPoly_X, sq, cyclicRingY_sq_modTwo_cyclicTwo]
    rw [hx, ← map_pow, ← pow_mul]
    change (cyclicTwoCohomologyRingEquivPoly.symm
      (cyclicTwoCohomologyRingEquivPoly ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * b)))).coeff
        (2 * a) = _
    rw [AlgEquiv.symm_apply_apply, Polynomial.coeff_X_pow]
    by_cases hba : b = a
    · subst hba; simp
    · rw [ite_eq_right (by omega), ite_eq_right hba]
  · rw [dite_eq_right h2]
    let e := cyclicCohomologyRingEquivPolyExt ℓ ℓ (dvd_refl ℓ) (Or.inl h2)
    have hx : (cyclicRingX ℓ ℓ) ^ b = e ((PolyExtAlg.xGen 0) ^ b) := by
      rw [map_pow, cyclicCohomologyRingEquivPolyExt_xGen]
    change ((e.symm ((cyclicRingX ℓ ℓ) ^ b)).coeff ∅).coeff (Finsupp.single 0 a) = _
    rw [hx, AlgEquiv.symm_apply_apply, PolyExtAlg.xGen_eq_polyIncl, ← map_pow,
      PolyExtAlg.polyIncl_coeff, ite_eq_left rfl, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hba : b = a
    · subst hba; simp
    · rw [ite_eq_right hba, ite_eq_right]
      intro h; exact hba (by simpa using DFunLike.congr_fun h 0)

/-- Normalized `ZMod ℓ`-linear functional on `CohomologyRing (ZMod ℓ) (CyclicGrp ℓ)` dual to
`(repTopChern ℓ (CyclicGrp ℓ) L_{χ_ℓ}) ^ a`. -/
def cyclicEvenDual (ℓ a : ℕ) [Fact ℓ.Prime] :
    groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
  (((repChernUnit ℓ ℓ (dvd_refl ℓ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) ^ a • cyclicEvenRawDual ℓ a

theorem cyclicEvenDual_repTopChern_pow (ℓ a b : ℕ) [Fact ℓ.Prime] :
    cyclicEvenDual ℓ a
        ((repTopChern ℓ (CyclicGrp ℓ) (Bundle.characterRep (primitiveCyclicChar ℓ))) ^ b) =
      if b = a then 1 else 0 := by
  rw [repTopChern_primitiveCyclicChar_eq ℓ ℓ (dvd_refl ℓ), smul_pow, cyclicEvenDual,
    LinearMap.smul_apply, map_smul, cyclicEvenRawDual_cyclicRingX_pow, smul_eq_mul, smul_eq_mul]
  by_cases hba : b = a
  · subst hba
    rw [ite_eq_left rfl, mul_one, ← mul_pow, Units.inv_mul, one_pow]
  · rw [ite_eq_right hba, mul_zero, mul_zero]

/-- Natural Künneth slice `H^*(G × C_ℓ; ZMod ℓ) →ₗ[ZMod ℓ] H^*(G; ZMod ℓ)` extracting the
coefficient of `c_1(χ_ℓ) ^ a`. -/
def kunnethEvenSlice (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G] (a : ℕ) :
    groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ) →ₗ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) G :=
  (TensorProduct.rid (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) G)).toLinearMap.comp
    ((LinearMap.lTensor (groupCohomology.CohomologyRing (ZMod ℓ) G)
      (cyclicEvenDual ℓ a)).comp
      (groupCohomologyKunnethEquiv (ZMod ℓ) G (CyclicGrp ℓ)).symm.toLinearMap)

theorem kunnethEvenSlice_mul_pullback (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G]
    (a : ℕ) (α : groupCohomology.CohomologyRing (ZMod ℓ) G)
    (β : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp ℓ)) :
    kunnethEvenSlice ℓ G a
        (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst G (CyclicGrp ℓ)) α *
          groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.snd G (CyclicGrp ℓ)) β) =
      cyclicEvenDual ℓ a β • α := by
  have htmul :
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst G (CyclicGrp ℓ)) α *
        groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.snd G (CyclicGrp ℓ)) β =
      groupCohomologyKunnethEquiv (ZMod ℓ) G (CyclicGrp ℓ) (α ⊗ₜ[ZMod ℓ] β) := by
    rw [groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethMap_tmul]
  rw [htmul]
  dsimp only [kunnethEvenSlice, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

theorem kunnethEvenSlice_naturality (ℓ : ℕ) [Fact ℓ.Prime] {G H : Type} [Group G] [Finite G]
    [Group H] [Finite H] (φ : H →* G) (a : ℕ)
    (z : groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ)) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ (kunnethEvenSlice ℓ G a z) =
      kunnethEvenSlice ℓ H a
        (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (φ.prodMap (MonoidHom.id (CyclicGrp ℓ)))
          z) := by
  obtain ⟨u, rfl⟩ := (groupCohomologyKunnethEquiv (ZMod ℓ) G (CyclicGrp ℓ)).surjective z
  have hnat := groupCohomologyKunnethMap_naturality (ZMod ℓ) φ (MonoidHom.id (CyclicGrp ℓ)) u
  rw [groupCohomology.cohomologyRingMap_id] at hnat
  conv_rhs =>
    rw [groupCohomologyKunnethEquiv_apply, hnat, ← groupCohomologyKunnethEquiv_apply]
  dsimp only [kunnethEvenSlice, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  clear hnat
  induction u using TensorProduct.inductionOn with
  | tmul α β =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- External tensor twist `ρ ⊠ χ_ℓ : G × C_ℓ →* GL_N(ℂ)` scaling `ρ g` by `χ_ℓ(c)`. -/
def twistRep (ℓ : ℕ) [NeZero ℓ] {G : Type} [Group G] {N : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) :
    G × CyclicGrp ℓ →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ where
  toFun p :=
    { val := ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) • (ρ p.1).val
      inv := (((primitiveCyclicChar ℓ p.2)⁻¹ : ℂˣ) : ℂ) • (ρ p.1)⁻¹.val
      val_inv := by
        ext v : 1
        simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul]
        have h1 : (((primitiveCyclicChar ℓ p.2)⁻¹ : ℂˣ) : ℂ) *
            ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [h1, one_smul]
        exact congrArg (fun T : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ T v)
          (congrArg Units.val (mul_inv_cancel (ρ p.1)))
      inv_val := by
        ext v : 1
        simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul]
        have h1 : ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) *
            (((primitiveCyclicChar ℓ p.2)⁻¹ : ℂˣ) : ℂ) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, one_smul]
        exact congrArg (fun T : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ T v)
          (congrArg Units.val (inv_mul_cancel (ρ p.1))) }
  map_one' := by
    apply Units.ext; ext v : 1
    simp
  map_mul' p q := by
    apply Units.ext; ext v : 1
    simp only [Units.val_mul, mul_apply_eq_comp, smul_apply, map_smul, smul_smul]
    change ((primitiveCyclicChar ℓ (p.2 * q.2) : ℂˣ) : ℂ) • (ρ (p.1 * q.1)).val v = _
    rw [map_mul (primitiveCyclicChar ℓ), Units.val_mul, map_mul ρ, Units.val_mul, mul_comm]
    rfl

/-- **Mod-`ℓ` Representation Chern Class in `CohomologyRing (ZMod ℓ) G`**: extracted from
`repTopChern ℓ (G × C_ℓ) (twistRep ℓ ρ)` via `kunnethEvenSlice ℓ G (N - j)`. -/
def repChernRing (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G] {N : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (j : ℕ) :
    groupCohomology.CohomologyRing (ZMod ℓ) G :=
  if j ≤ N then
    kunnethEvenSlice ℓ G (N - j) (repTopChern ℓ (G × CyclicGrp ℓ) (twistRep ℓ ρ))
  else 0

/-- **Degree-`2j` Mod-`ℓ` Representation Chern Class** in `H^{2j}(G; ZMod ℓ)`. -/
def repChernClass (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G] {N : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (j : ℕ) :
    groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (2 * j) :=
  (repChernRing ℓ G ρ j) (2 * j)

@[simp]
theorem repChernRing_gt (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G] {N j : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (hj : N < j) :
    repChernRing ℓ G ρ j = 0 := by
  unfold repChernRing; exact ite_eq_right (by omega)

@[simp]
theorem repChernClass_gt (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G] {N j : ℕ}
    (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (hj : N < j) :
    repChernClass ℓ G ρ j = 0 := by
  unfold repChernClass; rw [repChernRing_gt ℓ G ρ hj]; rfl

theorem repChernRing_eq_of_equiv (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G]
    {N₁ N₂ : ℕ} {ρ₁ : G →* ((Fin N₁ → ℂ) →L[ℂ] (Fin N₁ → ℂ))ˣ}
    {ρ₂ : G →* ((Fin N₂ → ℂ) →L[ℂ] (Fin N₂ → ℂ))ˣ}
    (e : (Fin N₁ → ℂ) ≃L[ℂ] (Fin N₂ → ℂ))
    (he : ∀ g : G, e.toContinuousLinearMap.comp (ρ₁ g).val =
      (ρ₂ g).val.comp e.toContinuousLinearMap) (j : ℕ) :
    repChernRing ℓ G ρ₁ j = repChernRing ℓ G ρ₂ j := by
  have hN : N₁ = N₂ := by
    simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq
  subst hN
  unfold repChernRing
  split_ifs with hj
  · congr 1
    refine repTopChern_eq_of_equiv ℓ (G × CyclicGrp ℓ) e fun p ↦ ?_
    ext v : 1
    change e (((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) • (ρ₁ p.1).val v) =
      ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) • (ρ₂ p.1).val (e v)
    rw [map_smul]
    congr 1
    exact congrArg (fun T : (Fin N₁ → ℂ) →L[ℂ] (Fin N₁ → ℂ) ↦ T v) (he p.1)
  · rfl

theorem repChernClass_eq_of_equiv (ℓ : ℕ) [Fact ℓ.Prime] (G : Type) [Group G] [Finite G]
    {N₁ N₂ : ℕ} {ρ₁ : G →* ((Fin N₁ → ℂ) →L[ℂ] (Fin N₁ → ℂ))ˣ}
    {ρ₂ : G →* ((Fin N₂ → ℂ) →L[ℂ] (Fin N₂ → ℂ))ˣ}
    (e : (Fin N₁ → ℂ) ≃L[ℂ] (Fin N₂ → ℂ))
    (he : ∀ g : G, e.toContinuousLinearMap.comp (ρ₁ g).val =
      (ρ₂ g).val.comp e.toContinuousLinearMap) (j : ℕ) :
    repChernClass ℓ G ρ₁ j = repChernClass ℓ G ρ₂ j :=
  congrArg (fun z ↦ z (2 * j)) (repChernRing_eq_of_equiv ℓ G e he j)

theorem repChernRing_comp (ℓ : ℕ) [Fact ℓ.Prime] {G H : Type} [Group G] [Finite G] [Group H]
    [Finite H] (φ : H →* G) {N : ℕ} (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (j : ℕ) :
    repChernRing ℓ H (ρ.comp φ) j =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ (repChernRing ℓ G ρ j) := by
  unfold repChernRing
  split_ifs with hj
  · rw [kunnethEvenSlice_naturality, ← repTopChern_comp]
    rfl
  · exact (map_zero _).symm

private lemma cohomologyRingMap_apply_degree {ℓ : ℕ} [Fact ℓ.Prime] {G H : Type} [Group G]
    [Group H] (φ : H →* G) (x : groupCohomology.CohomologyRing (ZMod ℓ) G) (d : ℕ) :
    (groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ x) d =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) φ
        (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) d (x d) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m α =>
    rw [groupCohomology.cohomologyRingMap_of]
    by_cases h : m = d
    · subst h; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

theorem repChernClass_comp (ℓ : ℕ) [Fact ℓ.Prime] {G H : Type} [Group G] [Finite G] [Group H]
    [Finite H] (φ : H →* G) {N : ℕ} (ρ : G →* ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))ˣ) (j : ℕ) :
    repChernClass ℓ H (ρ.comp φ) j =
      groupCohomology.map φ (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) (2 * j)
        (repChernClass ℓ G ρ j) := by
  unfold repChernClass
  rw [repChernRing_comp ℓ φ ρ j]
  exact cohomologyRingMap_apply_degree φ (repChernRing ℓ G ρ j) (2 * j)

/-- Canonical embedding `C_ℓ ↪ C_M` sending `g_ℓ ↦ g_M ^ (M / ℓ)` when `ℓ ∣ M`, intertwining
`primitiveCyclicChar M` with `primitiveCyclicChar ℓ`. -/
private def cyclicInclOfDvd (ℓ M : ℕ) [NeZero ℓ] (hdvd : ℓ ∣ M) :
    CyclicGrp ℓ →* CyclicGrp M where
  toFun x :=
    Multiplicative.ofAdd (((ZMod.val (Multiplicative.toAdd x) * (M / ℓ) : ℕ) : ZMod M))
  map_one' := by simp [toAdd_one]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, ← Nat.cast_add]
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (ZMod.val (Multiplicative.toAdd x) +
      ZMod.val (Multiplicative.toAdd y)) ℓ
    have hmul : ℓ * (M / ℓ) = M := Nat.mul_div_cancel' hdvd
    have heq : (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) * (M / ℓ) =
        ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) % ℓ) * (M / ℓ) +
        ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) / ℓ) * M := by
      calc (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) * (M / ℓ)
          = (ℓ * ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) / ℓ) +
              (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) % ℓ) *
              (M / ℓ) := by rw [hdiv]
        _ = ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) % ℓ) *
              (M / ℓ) +
            ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) / ℓ) *
              (ℓ * (M / ℓ)) := by ring
        _ = _ := by rw [hmul]
    rw [← add_mul, heq, Nat.cast_add,
      Nat.cast_mul ((ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) / ℓ) M,
      ZMod.natCast_self, mul_zero, add_zero]

private lemma primitiveCyclicChar_comp_inclOfDvd (ℓ M : ℕ) [NeZero ℓ] [NeZero M] (hdvd : ℓ ∣ M) :
    (primitiveCyclicChar M).comp (cyclicInclOfDvd ℓ M hdvd) = primitiveCyclicChar ℓ := by
  apply MonoidHom.ext; intro x; apply Units.ext
  change ((primitiveCyclicChar M (cyclicInclOfDvd ℓ M hdvd x) : ℂˣ) : ℂ) =
    ((primitiveCyclicChar ℓ x : ℂˣ) : ℂ)
  rw [primitiveCyclicChar_val, primitiveCyclicChar_val]
  have hx : ZMod.val (Multiplicative.toAdd x) < ℓ := ZMod.val_lt _
  have hlt : ZMod.val (Multiplicative.toAdd x) * (M / ℓ) < M := by
    calc ZMod.val (Multiplicative.toAdd x) * (M / ℓ)
        < ℓ * (M / ℓ) := Nat.mul_lt_mul_of_pos_right hx
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hdvd)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)))
      _ = M := Nat.mul_div_cancel' hdvd
  have hval : ZMod.val (Multiplicative.toAdd (cyclicInclOfDvd ℓ M hdvd x)) =
      ZMod.val (Multiplicative.toAdd x) * (M / ℓ) := by
    change ZMod.val (((ZMod.val (Multiplicative.toAdd x) * (M / ℓ) : ℕ) : ZMod M)) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval]
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have _hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hq : ((M / ℓ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hdvd)
    (Nat.pos_of_ne_zero (NeZero.ne ℓ))).ne'
  have hmulC : (ℓ : ℂ) * ((M / ℓ : ℕ) : ℂ) = (M : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  congr 1
  rw [← hmulC]
  push_cast
  field_simp [hℓ, hq]

private lemma twistRep_diagCharRep (ℓ : ℕ) [NeZero ℓ] {G : Type} [Group G] :
    ∀ {k : ℕ} (χ : Fin k → (G →* ℂˣ)),
      twistRep ℓ (diagCharRep χ) =
        diagCharRep (fun i ↦ (χ i).comp (MonoidHom.fst G (CyclicGrp ℓ)) *
          (primitiveCyclicChar ℓ).comp (MonoidHom.snd G (CyclicGrp ℓ)))
  | 0, _ => by
    ext p : 1; apply Units.ext; ext v i; exact Fin.elim0 i
  | k + 1, χ => by
    have ih := twistRep_diagCharRep ℓ (fun i : Fin k ↦ χ i.castSucc)
    ext p : 1; apply Units.ext; ext v : 1
    apply (TauCeti.splitCoords (𝕜 := ℂ) k 1).injective
    have hv1 : (TauCeti.splitCoords (𝕜 := ℂ) k 1)
        ((twistRep ℓ (diagCharRep χ) p).val v) =
        (((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) •
            (diagCharRep (fun i : Fin k ↦ χ i.castSucc) p.1).val
              ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).1),
          ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) •
            (Bundle.characterRep (χ (Fin.last k)) p.1).val
              ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).2)) := by
      change (TauCeti.splitCoords (𝕜 := ℂ) k 1)
        (((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) • (diagCharRep χ p.1).val v) = _
      rw [diagCharRep_succ, map_smul, Bundle.val_repDirectSum, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hv2 : (TauCeti.splitCoords (𝕜 := ℂ) k 1)
        ((diagCharRep (fun i : Fin (k + 1) ↦ (χ i).comp (MonoidHom.fst G (CyclicGrp ℓ)) *
          (primitiveCyclicChar ℓ).comp (MonoidHom.snd G (CyclicGrp ℓ))) p).val v) =
        ((twistRep ℓ (diagCharRep (fun i : Fin k ↦ χ i.castSucc)) p).val
            ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).1),
          (Bundle.characterRep ((χ (Fin.last k)).comp (MonoidHom.fst G (CyclicGrp ℓ)) *
            (primitiveCyclicChar ℓ).comp (MonoidHom.snd G (CyclicGrp ℓ))) p).val
            ((TauCeti.splitCoords (𝕜 := ℂ) k 1 v).2)) := by
      rw [diagCharRep_succ, Bundle.val_repDirectSum, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ← ih]
      rfl
    rw [hv1, hv2]
    refine Prod.ext rfl ?_
    ext j
    change ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) *
        (((χ (Fin.last k) p.1 : ℂˣ) : ℂ) * (TauCeti.splitCoords (𝕜 := ℂ) k 1 v).2 j) =
      (((χ (Fin.last k) p.1 : ℂˣ) : ℂ) * ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ)) *
        (TauCeti.splitCoords (𝕜 := ℂ) k 1 v).2 j
    ring

/-- **Exact Chern Splitting on Finite-Order Diagonal Representations**: for any finite group `G`,
any `M` divisible by `ℓ`, and any `φ : Fin N → (G →* CyclicGrp M)`, setting
`χ i = (primitiveCyclicChar M).comp (φ i)` and `r i = repTopChern ℓ G (characterRep (χ i))` (lying
in `Subalgebra.center (ZMod ℓ) (CohomologyRing (ZMod ℓ) G)`), we have:
`repChernRing ℓ G (diagCharRep χ) j = (AlgebraicTopology.chernClass r j).val` and
`DirectSum.of _ (2 * j) (repChernClass ℓ G (diagCharRep χ) j) =
  (AlgebraicTopology.chernClass r j).val`. -/
theorem repChernRing_diagCharRep (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] (hdvd : ℓ ∣ M)
    (G : Type) [Group G] [Finite G] {N : ℕ} (φ : Fin N → (G →* CyclicGrp M)) (j : ℕ) :
    let χ : Fin N → (G →* ℂˣ) := fun i ↦ (primitiveCyclicChar M).comp (φ i)
    let r : Fin N → Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) G) :=
      fun i ↦ ⟨repTopChern ℓ G (Bundle.characterRep (χ i)),
        Subalgebra.mem_center_iff.mpr fun y ↦ (repTopChern_comm ℓ G _ y).symm⟩
    repChernRing ℓ G (diagCharRep χ) j = (AlgebraicTopology.chernClass r j).val := by
  intro χ r
  by_cases hj : j ≤ N
  · unfold repChernRing
    rw [ite_eq_left hj, twistRep_diagCharRep ℓ χ, repTopChern_diagCharRep ℓ (G × CyclicGrp ℓ)]
    let t := repTopChern ℓ (CyclicGrp ℓ) (Bundle.characterRep (primitiveCyclicChar ℓ))
    let fstM := MonoidHom.fst G (CyclicGrp ℓ)
    let sndM := MonoidHom.snd G (CyclicGrp ℓ)
    let a : Fin N →
        Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ)) :=
      fun i ↦ ⟨groupCohomology.cohomologyRingMap (k := ZMod ℓ) fstM (r i).val,
        Subalgebra.mem_center_iff.mpr fun y ↦ by
          rw [← repTopChern_comp ℓ fstM]; exact (repTopChern_comm ℓ _ _ y).symm⟩
    let b : Subalgebra.center (ZMod ℓ)
        (groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ)) :=
      ⟨groupCohomology.cohomologyRingMap (k := ZMod ℓ) sndM t,
        Subalgebra.mem_center_iff.mpr fun y ↦ by
          rw [← repTopChern_comp ℓ sndM]; exact (repTopChern_comm ℓ _ _ y).symm⟩
    have hfactor : ∀ i : Fin N,
        repTopChern ℓ (G × CyclicGrp ℓ)
          (Bundle.characterRep ((χ i).comp fstM * (primitiveCyclicChar ℓ).comp sndM)) =
        (a i + b).val := fun i ↦ by
      have hmul : (χ i).comp fstM * (primitiveCyclicChar ℓ).comp sndM =
          (primitiveCyclicChar M).comp
            ((φ i).comp fstM * (cyclicInclOfDvd ℓ M hdvd).comp sndM) := by
        ext p
        change ((primitiveCyclicChar M (φ i p.1) : ℂˣ) : ℂ) *
            ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) =
          ((primitiveCyclicChar M (φ i p.1 * cyclicInclOfDvd ℓ M hdvd p.2) : ℂˣ) : ℂ)
        have hp2 := congrArg (fun f : CyclicGrp ℓ →* ℂˣ ↦ (f p.2 : ℂ))
          (primitiveCyclicChar_comp_inclOfDvd ℓ M hdvd)
        rw [map_mul, Units.val_mul, ← hp2]; rfl
      rw [hmul, repTopChern_characterRep_mul ℓ M hdvd]
      have h1 : Bundle.characterRep ((primitiveCyclicChar M).comp ((φ i).comp fstM)) =
          (Bundle.characterRep (χ i)).comp fstM := rfl
      have h2 : Bundle.characterRep
          ((primitiveCyclicChar M).comp ((cyclicInclOfDvd ℓ M hdvd).comp sndM)) =
          (Bundle.characterRep (primitiveCyclicChar ℓ)).comp sndM := by
        ext p : 1; apply Units.ext; ext v k
        change ((primitiveCyclicChar M (cyclicInclOfDvd ℓ M hdvd p.2) : ℂˣ) : ℂ) * v k =
          ((primitiveCyclicChar ℓ p.2 : ℂˣ) : ℂ) * v k
        have hp2 := congrArg (fun f : CyclicGrp ℓ →* ℂˣ ↦ (f p.2 : ℂ))
          (primitiveCyclicChar_comp_inclOfDvd ℓ M hdvd)
        rw [← hp2]; rfl
      rw [h1, h2, repTopChern_comp ℓ fstM, repTopChern_comp ℓ sndM]
      rfl
    have hlist_prod :
        ((List.finRange N).map fun i ↦ repTopChern ℓ (G × CyclicGrp ℓ)
          (Bundle.characterRep ((χ i).comp fstM * (primitiveCyclicChar ℓ).comp sndM))).prod =
        (∏ i : Fin N, (a i + b)).val := by
      let valHom := Subalgebra.val
        (Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) (G × CyclicGrp ℓ)))
      have hmap : ((List.finRange N).map fun i ↦ repTopChern ℓ (G × CyclicGrp ℓ)
          (Bundle.characterRep ((χ i).comp fstM * (primitiveCyclicChar ℓ).comp sndM))) =
          ((List.finRange N).map fun i ↦ (a i + b)).map valHom := by
        rw [List.map_map]; exact List.map_congr_left fun i _ ↦ hfactor i
      rw [hmap, ← map_list_prod valHom, ← Fin.prod_univ_def]; rfl
    rw [hlist_prod, Finset.prod_add]
    have hgroup : ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        (∏ i ∈ s, a i) * ∏ _ ∈ Finset.univ \ s, b =
        ∑ k ∈ Finset.range (N + 1),
          (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ s, a i) * b ^ (N - k) := by
      have hcard : ∀ s ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∏ _ ∈ Finset.univ \ s, b = b ^ (N - s.card) := fun s _ ↦ by
        rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin]
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hcard s hs]]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
        fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa using Finset.card_le_univ s))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.powersetCard_eq_filter]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_filter.mp hs).2]
    rw [hgroup, AddSubmonoidClass.coe_finsetSum, map_sum]
    have hpull_gen : ∀ k : ℕ,
        ((∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ s, a i) *
          b ^ (N - k)).val =
          groupCohomology.cohomologyRingMap (k := ZMod ℓ) fstM
            (AlgebraicTopology.chernClass r k).val *
          groupCohomology.cohomologyRingMap (k := ZMod ℓ) sndM (t ^ (N - k)) := fun k ↦ by
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, map_pow]
      congr 1
      rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      clear hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ihs =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Subalgebra.coe_mul, Subalgebra.coe_mul,
          map_mul, ihs]
    rw [Finset.sum_eq_single j]
    · rw [hpull_gen j, kunnethEvenSlice_mul_pullback, cyclicEvenDual_repTopChern_pow,
        ite_eq_left rfl, one_smul]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [hpull_gen k, kunnethEvenSlice_mul_pullback, cyclicEvenDual_repTopChern_pow,
        ite_eq_right (by omega), zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [repChernRing_gt ℓ G _ (by omega),
      AlgebraicTopology.chernClass_eq_zero_of_card_lt r (by simp; omega)]
    rfl

theorem repChernClass_diagCharRep (ℓ M : ℕ) [Fact ℓ.Prime] [NeZero M] (hdvd : ℓ ∣ M)
    (G : Type) [Group G] [Finite G] {N : ℕ} (φ : Fin N → (G →* CyclicGrp M)) (j : ℕ) :
    let χ : Fin N → (G →* ℂˣ) := fun i ↦ (primitiveCyclicChar M).comp (φ i)
    let r : Fin N → Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) G) :=
      fun i ↦ ⟨repTopChern ℓ G (Bundle.characterRep (χ i)),
        Subalgebra.mem_center_iff.mpr fun y ↦ (repTopChern_comm ℓ G _ y).symm⟩
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type)) (2 * j)
        (repChernClass ℓ G (diagCharRep χ) j) =
      (AlgebraicTopology.chernClass r j).val := by
  intro χ r
  let H := fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) m : Type)
  have hring := repChernRing_diagCharRep ℓ M hdvd G φ j
  have hhom : ∀ s : Finset (Fin N),
      (∏ i ∈ s, r i).val = DirectSum.of H (2 * s.card) (((∏ i ∈ s, r i).val) (2 * s.card)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      change (1 : groupCohomology.CohomologyRing (ZMod ℓ) G) =
        DirectSum.of H 0 ((1 : groupCohomology.CohomologyRing (ZMod ℓ) G) 0)
      change DirectSum.of H 0 _ = DirectSum.of H 0 ((DirectSum.of H 0 _) 0)
      rw [DirectSum.of_eq_same]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Subalgebra.coe_mul, Finset.card_insert_of_notMem ha]
      have ha2 : (r a).val = DirectSum.of H 2 (((r a).val) 2) := repTopChern_homogeneous ℓ G _
      have hprod : (r a).val * (∏ i ∈ s, r i).val =
          DirectSum.of H (2 + 2 * s.card)
            (GradedMonoid.GMul.mul (((r a).val) 2) (((∏ i ∈ s, r i).val) (2 * s.card))) := by
        conv_lhs => rw [ha2, ih]
        rw [DirectSum.of_mul_of]
      rw [hprod]
      have hdeg : 2 + 2 * s.card = 2 * (s.card + 1) := by ring
      have hc : ∀ {u v : ℕ} (_h : u = v) (z : H u),
          DirectSum.of H u z = DirectSum.of H v ((DirectSum.of H u z) v) := by
        rintro _ _ rfl z; rw [DirectSum.of_eq_same]
      exact hc hdeg _
  have hch_hom : (AlgebraicTopology.chernClass r j).val =
      DirectSum.of H (2 * j) (((AlgebraicTopology.chernClass r j).val) (2 * j)) := by
    rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, AddSubmonoidClass.coe_finsetSum]
    have hsum : ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard j, (∏ i ∈ s, r i).val =
        DirectSum.of H (2 * j)
          (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ((∏ i ∈ s, r i).val) (2 * j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcard := (Finset.mem_powersetCard.mp hs).2
      rw [← hcard]
      exact hhom s
    rw [hsum, DirectSum.of_eq_same]
  unfold repChernClass
  rw [hring]
  exact hch_hom.symm

end KunnethChern


end PaperLib.Algebra.KTheory.QuillenFiniteField
