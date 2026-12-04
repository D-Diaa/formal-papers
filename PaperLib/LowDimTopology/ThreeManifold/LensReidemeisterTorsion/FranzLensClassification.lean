module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Lens Space Linking Form, Franz Independence Lemma, and Reidemeister Torsion Classification

Homotopy and homeomorphism classification of 3D lens spaces `L(p, q)` via the torsion linking
form, the twisted cellular chain complex and Reidemeister torsion, and Franz's independence lemma
for cyclotomic units (Turaev, *Introduction to Combinatorial Torsions*, Ch. II), under standard
Lean axioms:
1. Linking form and homotopy classification (`lensLinkingForm`, `HasIsometricLensLinkingForm`,
   `lensSpace_linkingForm_homotopyEquiv_iff`, `lensSpace_linkingForm_homotopyEquiv_zmod_iff`,
   `hasIsometricLensLinkingForm_seven_one_two`, `not_hasIsometricLensLinkingForm_five_one_two`).
2. Twisted cellular chain complex and Reidemeister torsion (`lensCellCount`,
   `lensTwistedChainComplex`, `lensCellularBasis`, `lensTwistedChainComplex_acyclic`,
   `lensReidemeisterTorsion`, `lensTwistedChainComplex_reidemeisterTorsion`,
   `lensTwistedChainComplex_reidemeisterTorsion_eq`).
3. Franz's independence lemma (`franzIndependence_cyclotomicUnits_lemma`,
   `franzIndependence_cyclotomicUnits_int_mul`).
4. Reidemeister torsion classification (`HasEquivalentLensTorsion`,
   `lensSpace_reidemeisterTorsion_classify`, `lens71_homotopyEquiv_not_homeomorph_lens72`).
-/

public section

noncomputable section

namespace LowDimTopology.FennVerlindeLens

open CategoryTheory Module
open scoped Topology

/-! ### 1. Lens Space Linking Form and Homotopy Classification -/

private def zmodToRatCircle (p : ℕ) [NeZero p] : ZMod p →+ AddCircle (1 : ℚ) :=
  ZMod.lift p
    ⟨{ toFun := fun k ↦ (((k : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ))
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; rw [add_div, AddCircle.coe_add] },
     by simp [AddCircle.coe_period]⟩

private lemma zmodToRatCircle_apply (p : ℕ) [NeZero p] (x : ZMod p) :
    zmodToRatCircle p x = (((x.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  have hk (k : ℤ) : zmodToRatCircle p (k : ZMod p) =
      (((k : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by simp [zmodToRatCircle]
  have hx : ((x.val : ℤ) : ZMod p) = x := by simp
  conv_lhs => rw [← hx]
  rw [hk, Int.cast_natCast]

private lemma zmodToRatCircle_injective (p : ℕ) [NeZero p] :
    Function.Injective (zmodToRatCircle p) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  rw [zmodToRatCircle_apply, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx; rw [zsmul_eq_mul, mul_one] at hn
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hx_lt : (x.val : ℚ) < p := by exact_mod_cast x.val_lt
  have hnonneg : 0 ≤ n := by exact_mod_cast (show (0 : ℚ) ≤ n by rw [hn]; positivity)
  have hlt : n < 1 := by
    exact_mod_cast (show (n : ℚ) < 1 by rw [hn, div_lt_one hp_pos]; exact hx_lt)
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, eq_comm, div_eq_zero_iff] at hn
  exact (ZMod.val_eq_zero x).mp (by exact_mod_cast hn.resolve_right hp_pos.ne')

/-- The torsion linking form `H₁(L(p, q); ℤ) × H₁(L(p, q); ℤ) → ℚ / ℤ` on `ZMod p` associated
with the lens space `L(p, q)`, sending `(x, y)` to `(q * x * y).val / p mod 1`. -/
def lensLinkingForm (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) :
    ZMod p →+ ZMod p →+ AddCircle (1 : ℚ) where
  toFun x := (zmodToRatCircle p).comp (AddMonoidHom.mulLeft ((q : ZMod p) * x))
  map_zero' := by ext y; simp
  map_add' x₁ x₂ := by ext y; simp [mul_add, add_mul]

@[simp]
theorem lensLinkingForm_apply (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (x y : ZMod p) :
    lensLinkingForm p q x y =
      (((((q : ZMod p) * x * y).val : ℕ) : ℚ) / (p : ℚ) : AddCircle (1 : ℚ)) := by
  change zmodToRatCircle p ((q : ZMod p) * x * y) = _; rw [zmodToRatCircle_apply]

private lemma lensLinkingForm_eq_zmodToRatCircle (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (x y : ZMod p) : lensLinkingForm p q x y = zmodToRatCircle p ((q : ZMod p) * x * y) := rfl

/-- Two lens spaces `L(p, q₁)` and `L(p, q₂)` have isometric linking forms up to sign when there
exist an additive automorphism `e : ZMod p ≃+ ZMod p` and a sign `ε : ℤˣ` satisfying
`lensLinkingForm p q₂ (e x) (e y) = ε • lensLinkingForm p q₁ x y` for all `x, y`. -/
def HasIsometricLensLinkingForm (p : ℕ) [NeZero p] (q₁ q₂ : (ZMod p)ˣ) : Prop :=
  ∃ (e : ZMod p ≃+ ZMod p) (ε : ℤˣ),
    ∀ x y : ZMod p, lensLinkingForm p q₂ (e x) (e y) = (ε : ℤ) • lensLinkingForm p q₁ x y

theorem hasIsometricLensLinkingForm_def (p : ℕ) [NeZero p] (q₁ q₂ : (ZMod p)ˣ) :
    HasIsometricLensLinkingForm p q₁ q₂ ↔
      ∃ (e : ZMod p ≃+ ZMod p) (ε : ℤˣ),
        ∀ x y : ZMod p, lensLinkingForm p q₂ (e x) (e y) = (ε : ℤ) • lensLinkingForm p q₁ x y :=
  Iff.rfl

private lemma zmod_addEquiv_eq_mul_unit {p : ℕ} [NeZero p] (e : ZMod p ≃+ ZMod p) :
    ∃ m₀ : (ZMod p)ˣ, ∀ x : ZMod p, e x = (m₀ : ZMod p) * x := by
  have he_mul : ∀ x : ZMod p, e x = x * e 1 := fun x ↦ by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    calc e (k : ZMod p) = e (k • (1 : ZMod p)) := by simp
      _ = k • e 1 := map_nsmul e k 1
      _ = (k : ZMod p) * e 1 := nsmul_eq_mul k (e 1)
  obtain ⟨b, hb⟩ := e.surjective 1
  have hba : b * e 1 = 1 := (he_mul b).symm.trans hb
  exact ⟨⟨e 1, b, mul_comm (e 1) b ▸ hba, hba⟩, fun x ↦ (he_mul x).trans (mul_comm x (e 1))⟩

/-- **Homotopy classification of lens spaces via the torsion linking form**: `L(p, q₁)` and
`L(p, q₂)` have isometric linking forms up to sign if and only if `q₁ * q₂ = ± m ^ 2` for some
unit `m : (ZMod p)ˣ`. -/
theorem lensSpace_linkingForm_homotopyEquiv_iff (p : ℕ) [NeZero p] (q₁ q₂ : (ZMod p)ˣ) :
    HasIsometricLensLinkingForm p q₁ q₂ ↔
      ∃ m : (ZMod p)ˣ, q₁ * q₂ = m ^ 2 ∨ q₁ * q₂ = -(m ^ 2) := by
  constructor
  · rintro ⟨e, ε, he⟩; obtain ⟨m₀, hm₀⟩ := zmod_addEquiv_eq_mul_unit e
    have h11 := he 1 1
    rw [hm₀ 1, mul_one, lensLinkingForm_eq_zmodToRatCircle, lensLinkingForm_eq_zmodToRatCircle,
      ← map_zsmul, zsmul_eq_mul, mul_one, mul_one] at h11
    have hmul := zmodToRatCircle_injective p h11; refine ⟨q₂ * m₀, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · left; have hunit : q₂ * m₀ ^ 2 = q₁ := Units.ext (by simpa [pow_two, mul_assoc] using hmul)
      rw [← hunit, mul_pow, pow_two, pow_two]; ac_rfl
    · right
      have hval : (q₂ : ZMod p) * (m₀ : ZMod p) ^ 2 = -(q₁ : ZMod p) := by
        simpa [pow_two, mul_assoc] using hmul
      apply Units.ext; simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
      rw [neg_eq_iff_eq_neg.mp hval.symm]; ring
  · rintro ⟨m, hsq⟩; let m₀ : (ZMod p)ˣ := m * q₂⁻¹
    let e : ZMod p ≃+ ZMod p :=
      { toFun := fun x ↦ (m₀ : ZMod p) * x
        invFun := fun y ↦ ((m₀⁻¹ : (ZMod p)ˣ) : ZMod p) * y
        left_inv := fun x ↦ by
          dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun y ↦ by
          dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        map_add' := fun _ _ ↦ mul_add _ _ _ }
    have hval_eq : ∀ x y : ZMod p, (q₂ : ZMod p) * ((m₀ : ZMod p) * x) * ((m₀ : ZMod p) * y) =
        ((q₂ * m₀ ^ 2 : (ZMod p)ˣ) : ZMod p) * x * y := fun x y ↦ by
      simp only [Units.val_mul, pow_two]; ring
    have hm0 : q₂ * m₀ ^ 2 = m ^ 2 * q₂⁻¹ := by
      calc q₂ * (m * q₂⁻¹) ^ 2 = m ^ 2 * (q₂ * q₂⁻¹) * q₂⁻¹ := by simp only [pow_two]; ac_rfl
        _ = m ^ 2 * q₂⁻¹ := by rw [mul_inv_cancel, mul_one]
    have he : ∀ x : ZMod p, e x = (m₀ : ZMod p) * x := fun _ ↦ rfl
    rcases hsq with hpos | hneg
    · refine ⟨e, 1, fun x y ↦ ?_⟩
      have hq : q₂ * m₀ ^ 2 = q₁ := by rw [hm0, ← hpos, mul_assoc, mul_inv_cancel, mul_one]
      simp only [Units.val_one, one_zsmul, lensLinkingForm_eq_zmodToRatCircle]
      rw [he x, he y, hval_eq, hq]
    · refine ⟨e, -1, fun x y ↦ ?_⟩
      have hq : q₂ * m₀ ^ 2 = -q₁ := by
        rw [hm0, neg_eq_iff_eq_neg.mp hneg.symm, neg_mul, mul_assoc, mul_inv_cancel, mul_one]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul,
        lensLinkingForm_eq_zmodToRatCircle, ← map_neg]
      rw [he x, he y, hval_eq, hq, Units.val_neg]; congr 1; ring

/-- Equivalent `ZMod p` formulation of the lens space homotopy equivalence criterion:
`HasIsometricLensLinkingForm p q₁ q₂` holds if and only if `(q₁ : ZMod p) * q₂ = ± m ^ 2`
for some `m : ZMod p`. -/
theorem lensSpace_linkingForm_homotopyEquiv_zmod_iff (p : ℕ) [NeZero p] (q₁ q₂ : (ZMod p)ˣ) :
    HasIsometricLensLinkingForm p q₁ q₂ ↔
      ∃ m : ZMod p, (q₁ : ZMod p) * (q₂ : ZMod p) = m ^ 2 ∨
        (q₁ : ZMod p) * (q₂ : ZMod p) = -(m ^ 2) := by
  rw [lensSpace_linkingForm_homotopyEquiv_iff]; constructor
  · rintro ⟨m, h | h⟩
    · exact ⟨(m : ZMod p), Or.inl (by simpa using congrArg Units.val h)⟩
    · exact ⟨(m : ZMod p), Or.inr (by simpa using congrArg Units.val h)⟩
  · rintro ⟨m, h | h⟩
    · have hm : IsUnit m := (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp
        (by rw [← h]; exact q₁.isUnit.mul q₂.isUnit)
      exact ⟨hm.unit, Or.inl (Units.ext (by simpa using h))⟩
    · have hm : IsUnit m := (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp (by
        rw [neg_eq_iff_eq_neg.mp h.symm]; exact (q₁.isUnit.mul q₂.isUnit).neg)
      exact ⟨hm.unit, Or.inr (Units.ext (by simpa using h))⟩

/-- `L(7, 1)` and `L(7, 2)` are homotopy equivalent (`1 * 2 = 3 ^ 2` mod `7`). -/
theorem hasIsometricLensLinkingForm_seven_one_two :
    HasIsometricLensLinkingForm 7 1 (ZMod.unitOfCoprime 2 (by decide)) := by
  rw [lensSpace_linkingForm_homotopyEquiv_iff]
  exact ⟨ZMod.unitOfCoprime 3 (by decide), Or.inl (by decide)⟩

/-- `L(5, 1)` and `L(5, 2)` are not homotopy equivalent (`± 2` is not a square mod `5`). -/
theorem not_hasIsometricLensLinkingForm_five_one_two :
    ¬ HasIsometricLensLinkingForm 5 1 (ZMod.unitOfCoprime 2 (by decide)) := by
  rw [lensSpace_linkingForm_homotopyEquiv_iff]; decide

/-! ### 2. Exact Twisted Cellular Chain Complex and Reidemeister Torsion of `L(p, q)` -/

/-- Number of cells of the lens space `L(p, q)` in degree `i : ℤ`: `1` in degrees `0, 1, 2, 3`,
and `0` elsewhere. -/
@[expose] def lensCellCount (i : ℤ) : ℕ :=
  if 0 ≤ i ∧ i ≤ 3 then 1 else 0

@[simp]
theorem lensCellCount_of_mem {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) : lensCellCount i = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp]
theorem lensCellCount_of_not_mem {i : ℤ} (hi : ¬ (0 ≤ i ∧ i ≤ 3)) : lensCellCount i = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

private def lensCellSpace (i : ℤ) : ModuleCat ℂ :=
  if 0 ≤ i ∧ i ≤ 3 then ModuleCat.of ℂ ℂ else ModuleCat.of ℂ (PUnit : Type)

private lemma lensCellSpace_of_mem {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) :
    lensCellSpace i = ModuleCat.of ℂ ℂ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma lensCellSpace_of_not_mem {i : ℤ} (hi : ¬ (0 ≤ i ∧ i ≤ 3)) :
    lensCellSpace i = ModuleCat.of ℂ (PUnit : Type) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

private def lensScalarHom {i j : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (hj : 0 ≤ j ∧ j ≤ 3)
    (c : ℂ) : lensCellSpace i ⟶ lensCellSpace j :=
  eqToHom (lensCellSpace_of_mem hi) ≫ ModuleCat.ofHom (c • LinearMap.id) ≫
    eqToHom (lensCellSpace_of_mem hj).symm

private lemma lensScalarHom_comp {i j k : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (hj : 0 ≤ j ∧ j ≤ 3)
    (hk : 0 ≤ k ∧ k ≤ 3) (c₁ c₂ : ℂ) :
    lensScalarHom hi hj c₁ ≫ lensScalarHom hj hk c₂ = lensScalarHom hi hk (c₂ * c₁) := by
  simp only [lensScalarHom, Category.assoc]
  congr 1
  rw [← Category.assoc (eqToHom (lensCellSpace_of_mem hj).symm), eqToHom_trans, eqToHom_refl,
    Category.id_comp, ← Category.assoc, ← ModuleCat.ofHom_comp]
  congr 2; ext; simp

private lemma lensScalarHom_zero {i j : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (hj : 0 ≤ j ∧ j ≤ 3) :
    lensScalarHom hi hj 0 = 0 := by
  simp only [lensScalarHom, zero_smul]
  have h0 : (ModuleCat.ofHom (0 : ℂ →ₗ[ℂ] ℂ)) = 0 := rfl
  rw [h0, Limits.zero_comp, Limits.comp_zero]

private def lensTwistedD (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ) (n : ℤ) :
    lensCellSpace (n + 1) ⟶ lensCellSpace n :=
  if h2 : n = 2 then
    lensScalarHom (by omega) (by omega) (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1)
  else if h1 : n = 1 then
    lensScalarHom (by omega) (by omega) (∑ k ∈ Finset.range p, ζ ^ k)
  else if h0 : n = 0 then
    lensScalarHom (by omega) (by omega) (ζ - 1)
  else
    0

private lemma lensTwistedD_sq (p : ℕ) (q : (ZMod p)ˣ) {ζ : ℂ} (hζ : ζ ^ p = 1)
    (n : ℤ) : lensTwistedD p q ζ (n + 1) ≫ lensTwistedD p q ζ n = 0 := by
  have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ, sub_self]
  by_cases h2 : n = 2
  · subst h2; rw [show lensTwistedD p q ζ (2 + 1) = 0 by simp [lensTwistedD], Limits.zero_comp]
  · by_cases h1 : n = 1
    · subst h1
      rw [show lensTwistedD p q ζ (1 + 1) =
          lensScalarHom (by omega) (by omega) (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1) by
          simp [lensTwistedD],
        show lensTwistedD p q ζ 1 =
          lensScalarHom (by omega) (by omega) (∑ k ∈ Finset.range p, ζ ^ k) by
          simp [lensTwistedD], lensScalarHom_comp]
      have hzero : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1) = 0 := by
        rw [← geom_sum_mul ζ ((q⁻¹ : (ZMod p)ˣ).val.val)]
        linear_combination (∑ i ∈ Finset.range ((q⁻¹ : (ZMod p)ˣ).val.val), ζ ^ i) * hgeom
      rw [hzero, lensScalarHom_zero]
    · by_cases h0 : n = 0
      · subst h0
        rw [show lensTwistedD p q ζ (0 + 1) =
            lensScalarHom (by omega) (by omega) (∑ k ∈ Finset.range p, ζ ^ k) by
            simp [lensTwistedD],
          show lensTwistedD p q ζ 0 = lensScalarHom (by omega) (by omega) (ζ - 1) by
            simp [lensTwistedD], lensScalarHom_comp, mul_comm, hgeom, lensScalarHom_zero]
      · rw [show lensTwistedD p q ζ n = 0 by simp [lensTwistedD, h2, h1, h0], Limits.comp_zero]

/-- The twisted 4-cell cellular chain complex of the lens space `L(p, q)` at a `p`-th root of
unity `ζ` (`ζ ^ p = 1`): `0 → ℂ →(ζ^r - 1) ℂ →(∑ ζ^k) ℂ →(ζ - 1) ℂ → 0`, where `r = (q⁻¹).val`. -/
def lensTwistedChainComplex (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ) (hζ : ζ ^ p = 1) :
    ChainComplex (ModuleCat ℂ) ℤ :=
  ChainComplex.of lensCellSpace (lensTwistedD p q ζ) (lensTwistedD_sq p q hζ)

private noncomputable def lensEquivComplex {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) :
    ℂ ≃ₗ[ℂ] lensCellSpace i :=
  (eqToIso (lensCellSpace_of_mem hi)).symm.toLinearEquiv

private noncomputable def lensEquivPUnit {i : ℤ} (hni : ¬ (0 ≤ i ∧ i ≤ 3)) :
    (PUnit : Type) ≃ₗ[ℂ] lensCellSpace i :=
  (eqToIso (lensCellSpace_of_not_mem hni)).symm.toLinearEquiv

private lemma lensScalarHom_apply_one {i j : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (hj : 0 ≤ j ∧ j ≤ 3)
    (c : ℂ) : (lensScalarHom hi hj c).hom (lensEquivComplex hi 1) = c • lensEquivComplex hj 1 := by
  have h1 : (eqToHom (lensCellSpace_of_mem hi) : lensCellSpace i ⟶ ModuleCat.of ℂ ℂ).hom
      (lensEquivComplex hi 1) = (1 : ℂ) := by
    change (eqToHom (lensCellSpace_of_mem hi)).hom
      ((eqToHom (lensCellSpace_of_mem hi).symm).hom (1 : ℂ)) = (1 : ℂ)
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]; rfl
  change (eqToHom (lensCellSpace_of_mem hj).symm).hom
    ((ModuleCat.ofHom (c • LinearMap.id)).hom
      ((eqToHom (lensCellSpace_of_mem hi)).hom (lensEquivComplex hi 1))) =
    c • (eqToHom (lensCellSpace_of_mem hj).symm).hom (1 : ℂ)
  rw [h1]
  simp only [ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  rw [← map_smul, smul_eq_mul, mul_one]

private noncomputable def lensCellularBasisAux (i : ℤ) :
    Basis (Fin (lensCellCount i)) ℂ (lensCellSpace i) :=
  if hi : 0 ≤ i ∧ i ≤ 3 then
    ((Module.Basis.singleton (Fin 1) ℂ).map (lensEquivComplex hi)).reindex
      (finCongr (lensCellCount_of_mem hi).symm)
  else
    ((Module.Basis.empty (PUnit : Type)).map (lensEquivPUnit hi)).reindex
      (finCongr (lensCellCount_of_not_mem hi).symm)

private lemma lensCellularBasisAux_apply_of_mem {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3)
    (k : Fin (lensCellCount i)) : lensCellularBasisAux i k = lensEquivComplex hi 1 := by
  dsimp only [lensCellularBasisAux]; split_ifs
  rw [Module.Basis.coe_reindex, Function.comp_apply, Module.Basis.coe_map, Function.comp_apply,
    Module.Basis.singleton_apply]

/-- The canonical cellular basis of `lensTwistedChainComplex p q ζ hζ`, consisting of the single
standard cell in degrees `0, 1, 2, 3` and empty basis elsewhere. -/
def lensCellularBasis (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ) (hζ : ζ ^ p = 1) (i : ℤ) :
    Basis (Fin (lensCellCount i)) ℂ ((lensTwistedChainComplex p q ζ hζ).X i) :=
  lensCellularBasisAux i

private lemma lensCellularBasis_apply_of_mem (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζ : ζ ^ p = 1) {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (k : Fin (lensCellCount i)) :
    lensCellularBasis p q ζ hζ i k = lensEquivComplex hi 1 :=
  lensCellularBasisAux_apply_of_mem hi k

private lemma zpow_mod_eq_of_pow_eq_one {ζ : ℂ} {p : ℕ} (hζ : ζ ^ p = 1) (n : ℕ) :
    ζ ^ n = ζ ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma pow_unit_ne_one_of_ne_one {p : ℕ} [NeZero p] {ζ : ℂ} (hζp : ζ ^ p = 1)
    (hζ1 : ζ ≠ 1) (u : (ZMod p)ˣ) : ζ ^ (u : ZMod p).val ≠ 1 := by
  have hp_ne1 : p ≠ 1 := by rintro rfl; rw [pow_one] at hζp; exact hζ1 hζp
  have hp_gt : 1 < p := by have := NeZero.pos p; omega
  intro hpow
  have hmod : ((u : ZMod p).val * (u⁻¹ : (ZMod p)ˣ).val.val) % p = 1 % p := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  have h1 : (1 : ℂ) = ζ := by
    calc (1 : ℂ) = (ζ ^ (u : ZMod p).val) ^ (u⁻¹ : (ZMod p)ˣ).val.val := by rw [hpow, one_pow]
      _ = ζ ^ (((u : ZMod p).val * (u⁻¹ : (ZMod p)ˣ).val.val) % p) := by
          rw [← pow_mul, zpow_mod_eq_of_pow_eq_one hζp _]
      _ = ζ := by rw [hmod, Nat.mod_eq_of_lt hp_gt, pow_one]
  exact hζ1 h1.symm

private lemma sum_range_pow_eq_zero {p : ℕ} {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    ∑ k ∈ Finset.range p, ζ ^ k = 0 :=
  (mul_eq_zero.mp (by rw [geom_sum_mul, hζp, sub_self])).resolve_right (sub_ne_zero.mpr hζ1)

private lemma lensScalarHom_bijective {i j : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) (hj : 0 ≤ j ∧ j ≤ 3)
    {c : ℂ} (hc : c ≠ 0) : Function.Bijective (lensScalarHom hi hj c).hom := by
  have hbij_smul : Function.Bijective (c • LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ hc h, fun y ↦ ⟨c⁻¹ * y, by simp [hc]⟩⟩
  simp only [lensScalarHom, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (eqToHom (lensCellSpace_of_mem hj).symm)).comp
    (hbij_smul.comp (ConcreteCategory.bijective_of_isIso (eqToHom (lensCellSpace_of_mem hi))))

private lemma lensTwistedChainComplex_d_succ (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζ : ζ ^ p = 1) (j : ℤ) :
    (lensTwistedChainComplex p q ζ hζ).d (j + 1) j = lensTwistedD p q ζ j :=
  ChainComplex.of_d lensCellSpace (lensTwistedD p q ζ) j

private lemma lensTwistedChainComplex_d_bijective_three_two {p : ℕ} [NeZero p] (q : (ZMod p)ˣ)
    {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    Function.Bijective ((lensTwistedChainComplex p q ζ hζp).d 3 2).hom := by
  rw [show (3 : ℤ) = 2 + 1 from rfl, lensTwistedChainComplex_d_succ]
  simp only [lensTwistedD, ↓reduceDIte]
  exact lensScalarHom_bijective (by omega) (by omega)
    (sub_ne_zero.mpr (pow_unit_ne_one_of_ne_one hζp hζ1 q⁻¹))

private lemma lensTwistedChainComplex_d_bijective_one_zero {p : ℕ} (q : (ZMod p)ˣ)
    {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    Function.Bijective ((lensTwistedChainComplex p q ζ hζp).d 1 0).hom := by
  rw [show (1 : ℤ) = 0 + 1 from rfl, lensTwistedChainComplex_d_succ]
  simp only [lensTwistedD, show (0 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 1 by decide, ↓reduceDIte]
  exact lensScalarHom_bijective (by omega) (by omega) (sub_ne_zero.mpr hζ1)

private lemma lensTwistedChainComplex_d_two_one_eq_zero {p : ℕ} (q : (ZMod p)ˣ)
    {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    (lensTwistedChainComplex p q ζ hζp).d 2 1 = 0 := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, lensTwistedChainComplex_d_succ]
  simp only [lensTwistedD, show (1 : ℤ) ≠ 2 by decide, ↓reduceDIte,
    sum_range_pow_eq_zero hζp hζ1, lensScalarHom_zero]; rfl

private lemma chainComplex_exactAt_iff (K : ChainComplex (ModuleCat ℂ) ℤ) (i : ℤ) :
    K.ExactAt i ↔ (K.d (i + 1) i).hom.range = (K.d i (i - 1)).hom.ker :=
  HomologicalComplex.exactAt_iff_range_eq_ker K (by simp) (by simp)

/-- For `ζ ^ p = 1` and `ζ ≠ 1`, the twisted cellular chain complex of `L(p, q)` is acyclic. -/
theorem lensTwistedChainComplex_acyclic (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) : (lensTwistedChainComplex p q ζ hζp).Acyclic := by
  rw [HomologicalComplex.acyclic_iff]; intro i; rw [chainComplex_exactAt_iff]
  by_cases hi : 0 ≤ i ∧ i ≤ 3
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · have h0 : ((lensTwistedChainComplex p q ζ hζp).d 0 (0 - 1)).hom = 0 := by
        have : Subsingleton ((lensTwistedChainComplex p q ζ hζp).X (0 - 1)) := by
          change Subsingleton (lensCellSpace (-1)); rw [lensCellSpace_of_not_mem (by omega)]
          exact inferInstanceAs (Subsingleton (ModuleCat.of ℂ PUnit))
        ext; exact Subsingleton.elim _ _
      rw [show (0 + 1 : ℤ) = 1 from rfl,
        LinearMap.range_eq_top.mpr (lensTwistedChainComplex_d_bijective_one_zero q hζp hζ1).2,
        h0, LinearMap.ker_zero]
    · have h21 : ((lensTwistedChainComplex p q ζ hζp).d (1 + 1) 1).hom = 0 := by
        rw [show (1 + 1 : ℤ) = 2 from rfl, lensTwistedChainComplex_d_two_one_eq_zero q hζp hζ1]; rfl
      rw [show (1 - 1 : ℤ) = 0 from rfl, h21,
        LinearMap.ker_eq_bot.mpr (lensTwistedChainComplex_d_bijective_one_zero q hζp hζ1).1,
        LinearMap.range_zero]
    · have h21 : ((lensTwistedChainComplex p q ζ hζp).d 2 (2 - 1)).hom = 0 := by
        rw [show (2 - 1 : ℤ) = 1 from rfl, lensTwistedChainComplex_d_two_one_eq_zero q hζp hζ1]; rfl
      rw [show (2 + 1 : ℤ) = 3 from rfl,
        LinearMap.range_eq_top.mpr (lensTwistedChainComplex_d_bijective_three_two q hζp hζ1).2,
        h21, LinearMap.ker_zero]
    · have h43 : ((lensTwistedChainComplex p q ζ hζp).d (3 + 1) 3).hom = 0 := by
        rw [lensTwistedChainComplex_d_succ]; simp [lensTwistedD]; rfl
      rw [show (3 - 1 : ℤ) = 2 from rfl, h43,
        LinearMap.ker_eq_bot.mpr (lensTwistedChainComplex_d_bijective_three_two q hζp hζ1).1,
        LinearMap.range_zero]
  · have : Subsingleton ((lensTwistedChainComplex p q ζ hζp).X i) := by
      change Subsingleton (lensCellSpace i); rw [lensCellSpace_of_not_mem hi]
      exact inferInstanceAs (Subsingleton (ModuleCat.of ℂ PUnit))
    ext x; simp [Subsingleton.elim x 0]

/-- Closed-form Reidemeister torsion invariant of the lens space `L(p, q)` at `ζ`:
`τ(L(p, q); ζ) = (ζ - 1)⁻¹ * (ζ ^ r - 1)⁻¹` where `r = (q⁻¹ : (ZMod p)ˣ).val.val`. -/
@[expose] def lensReidemeisterTorsion (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ) : ℂ :=
  (ζ - 1)⁻¹ * (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1)⁻¹

@[simp]
theorem lensReidemeisterTorsion_apply (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ) :
    lensReidemeisterTorsion p q ζ = (ζ - 1)⁻¹ * (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1)⁻¹ :=
  rfl

private def lensBoundaryRank (j : ℤ) : ℕ :=
  if j = 2 ∨ j = 0 then 1 else 0

private lemma lensTwistedChainComplex_d_range_subsingleton {p : ℕ} (q : (ZMod p)ˣ)
    {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {j : ℤ} (hj : ¬ (j = 2 ∨ j = 0)) :
    Subsingleton (LinearMap.range ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom) := by
  have hd : (lensTwistedChainComplex p q ζ hζp).d (j + 1) j = 0 := by
    by_cases h1 : j = 1
    · subst h1; exact lensTwistedChainComplex_d_two_one_eq_zero q hζp hζ1
    · simp only [lensTwistedChainComplex_d_succ, lensTwistedD,
        show j ≠ 2 from fun h ↦ hj (Or.inl h), h1,
        show j ≠ 0 from fun h ↦ hj (Or.inr h), ↓reduceDIte]; rfl
  rw [hd]; change Subsingleton (LinearMap.range (0 : _ →ₗ[ℂ] _))
  rw [LinearMap.range_zero]; infer_instance

private lemma det_fin_one_smul {n : ℕ} (hn : n = 1) {M : Type*} [AddCommGroup M]
    [Module ℂ M] (b : Basis (Fin n) ℂ M) (α : ℂ) :
    b.det (fun _ ↦ α • b ⟨0, by omega⟩) = α := by
  subst hn; rw [b.det_apply, Matrix.det_unique]; simp [Module.Basis.toMatrix_apply]

private lemma lensTwistedChainComplex_d_bijective_of_mem {p : ℕ} [NeZero p] (q : (ZMod p)ˣ)
    {ζ : ℂ} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {j : ℤ} (hj : j = 2 ∨ j = 0) :
    Function.Bijective ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom := by
  rcases hj with rfl | rfl
  · exact lensTwistedChainComplex_d_bijective_three_two q hζp hζ1
  · exact lensTwistedChainComplex_d_bijective_one_zero q hζp hζ1

private noncomputable def lensBoundaryEquiv {p : ℕ} [NeZero p] (q : (ZMod p)ˣ) {ζ : ℂ}
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {j : ℤ} (hj : j = 2 ∨ j = 0) :
    ((lensTwistedChainComplex p q ζ hζp).X (j + 1)) ≃ₗ[ℂ]
      LinearMap.range ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom :=
  LinearEquiv.ofBijective ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom.rangeRestrict
    ⟨fun _ _ h ↦ (lensTwistedChainComplex_d_bijective_of_mem q hζp hζ1 hj).1
      (congrArg Subtype.val h),
      ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom.surjective_rangeRestrict⟩

private noncomputable def lensBoundaryBasis (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (j : ℤ) :
    Basis (Fin (lensBoundaryRank j)) ℂ
      (LinearMap.range ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom) :=
  if hj : j = 2 ∨ j = 0 then
    ((lensCellularBasis p q ζ hζp (j + 1)).map (lensBoundaryEquiv q hζp hζ1 hj)).reindex
      (finCongr (by rw [lensCellCount_of_mem (by omega)]; simp [lensBoundaryRank, hj]))
  else by
    have := lensTwistedChainComplex_d_range_subsingleton q hζp hζ1 hj
    have : IsEmpty (Fin (lensBoundaryRank j)) :=
      ⟨fun k ↦ by have hk := k.isLt; simp [lensBoundaryRank, hj] at hk⟩
    exact Module.Basis.empty _

private noncomputable def lensBoundarySection (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) (j : ℤ) (k : Fin (lensBoundaryRank j)) :
    (lensTwistedChainComplex p q ζ hζp).X (j + 1) :=
  if hj : j = 2 ∨ j = 0 then
    lensCellularBasis p q ζ hζp (j + 1) ⟨0, by rw [lensCellCount_of_mem (by omega)]; omega⟩
  else Fin.elim0 (k.cast (ite_eq_right_iff.mpr fun h ↦ absurd h hj))

private lemma lensBoundarySection_spec (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (j : ℤ) (k : Fin (lensBoundaryRank j)) :
    ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom
      (lensBoundarySection p q ζ hζp j k) = lensBoundaryBasis p q ζ hζp hζ1 j k := by
  by_cases hj : j = 2 ∨ j = 0
  · simp only [lensBoundarySection, lensBoundaryBasis, hj, ↓reduceDIte,
      Module.Basis.coe_reindex, Function.comp_apply, Module.Basis.coe_map]
    change ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom _ =
      ((lensTwistedChainComplex p q ζ hζp).d (j + 1) j).hom _
    have : Subsingleton (Fin (lensCellCount (j + 1))) := by
      rw [lensCellCount_of_mem (by omega)]; infer_instance
    congr 2; exact Subsingleton.elim _ _
  · exact Fin.elim0 (k.cast (ite_eq_right_iff.mpr fun h ↦ absurd h hj))

private lemma lensBoundarySection_cast_eq (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) {j : ℤ} (hj : j = 2 ∨ j = 0)
    (hcount : lensCellCount (j + 1) = lensBoundaryRank j) :
    (lensBoundarySection p q ζ hζp j ∘ Fin.cast hcount) =
      (lensCellularBasis p q ζ hζp (j + 1) :
        Fin (lensCellCount (j + 1)) → (lensTwistedChainComplex p q ζ hζp).X (j + 1)) := by
  ext k; simp only [Function.comp_apply, lensBoundarySection, hj, ↓reduceDIte]
  have : Subsingleton (Fin (lensCellCount (j + 1))) := by
    rw [lensCellCount_of_mem (by omega)]; infer_instance
  congr 1; exact Subsingleton.elim _ _

private lemma lensBoundarySection_apply_of_mem (p : ℕ) (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) {j : ℤ} (hj : j = 2 ∨ j = 0) (k : Fin (lensBoundaryRank j)) :
    lensBoundarySection p q ζ hζp j k = lensEquivComplex (by omega) 1 := by
  dsimp only [lensBoundarySection]; split_ifs
  exact lensCellularBasis_apply_of_mem p q ζ hζp (by omega) _

/-- **Canonical Reidemeister torsion evaluation for `L(p, q)`**: with respect to the canonical
cellular basis `lensCellularBasis`, the `HomologicalComplex.reidemeisterTorsion` of
`lensTwistedChainComplex p q ζ hζp` equals `(ζ - 1)⁻¹ * (ζ ^ r - 1)⁻¹` for `ζ ^ p = 1, ζ ≠ 1`. -/
theorem lensTwistedChainComplex_reidemeisterTorsion (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (ζ : ℂ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    (lensTwistedChainComplex p q ζ hζp).reidemeisterTorsion (lensCellularBasis p q ζ hζp) =
      (ζ - 1)⁻¹ * (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1)⁻¹ := by
  let C := lensTwistedChainComplex p q ζ hζp
  let c := lensCellularBasis p q ζ hζp
  let b := lensBoundaryBasis p q ζ hζp hζ1
  let s := lensBoundarySection p q ζ hζp
  let hs := lensBoundarySection_spec p q ζ hζp hζ1
  have hacyc : C.Acyclic := lensTwistedChainComplex_acyclic p q ζ hζp hζ1
  have hfin : {i : ℤ | lensCellCount i ≠ 0}.Finite :=
    (Set.toFinite ({0, 1, 2, 3} : Set ℤ)).subset fun i hi ↦ by
      by_contra hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      exact hi (lensCellCount_of_not_mem (by omega))
  rw [HomologicalComplex.reidemeisterTorsion_eq_finprod hfin hacyc b s hs]
  have hmul_supp : Function.mulSupport (fun j : ℤ ↦
      HomologicalComplex.torsionBracket c (by simp) (by simp) (hacyc (j + 1)) (b (j + 1)) (b j)
        (s j) (hs j) ^ (j.negOnePow : ℤ)) ⊆ ({-1, 0, 1, 2} : Finset ℤ) := by
    intro j hj; by_contra hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    refine hj ?_; beta_reduce
    rw [HomologicalComplex.torsionBracket_eq_one c _ _ (hacyc (j + 1)) _ _ _ _
      (lensCellCount_of_not_mem (by omega)), one_zpow]
  rw [finprod_eq_prod_of_mulSupport_subset _ hmul_supp,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have hbr3 : HomologicalComplex.torsionBracket c (by simp) (by simp) (hacyc (2 + 1)) (b (2 + 1))
      (b 2) (s 2) (hs 2) = 1 := by
    rw [HomologicalComplex.torsionBracket_eq_det_right c _ _ (hacyc (2 + 1)) _ _ _ _
      (by simp [lensBoundaryRank]), lensBoundarySection_cast_eq p q ζ hζp (Or.inl rfl) _]
    exact Module.Basis.det_self _
  have hbr1 : HomologicalComplex.torsionBracket c (by simp) (by simp) (hacyc (0 + 1)) (b (0 + 1))
      (b 0) (s 0) (hs 0) = 1 := by
    rw [HomologicalComplex.torsionBracket_eq_det_right c _ _ (hacyc (0 + 1)) _ _ _ _
      (by simp [lensBoundaryRank]), lensBoundarySection_cast_eq p q ζ hζp (Or.inr rfl) _]
    exact Module.Basis.det_self _
  have hbr2 : HomologicalComplex.torsionBracket c (by simp) (by simp) (hacyc (1 + 1)) (b (1 + 1))
      (b 1) (s 1) (hs 1) = ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1 := by
    rw [HomologicalComplex.torsionBracket_eq_det_left c _ _ (hacyc (1 + 1)) _ _ _ _
      (by simp [lensBoundaryRank])]
    have hvec : (fun l : Fin (lensCellCount (1 + 1)) ↦
        (b (1 + 1) (Fin.cast (by simp [lensBoundaryRank] :
          lensCellCount (1 + 1) = lensBoundaryRank (1 + 1)) l) : C.X (1 + 1))) = fun _ ↦
        (ζ ^ ((q⁻¹ : (ZMod p)ˣ).val.val) - 1) • c (1 + 1) ⟨0, by simp⟩ := by
      ext l
      rw [← hs (1 + 1) _, lensBoundarySection_apply_of_mem p q ζ hζp (Or.inl (by omega)) _,
        lensCellularBasis_apply_of_mem p q ζ hζp (by omega) _]
      change (C.d ((1 + 1) + 1) (1 + 1)).hom (lensEquivComplex (by omega) 1) = _
      rw [lensTwistedChainComplex_d_succ]
      dsimp only [lensTwistedD]; rw [dite_eq_left (by omega)]
      exact lensScalarHom_apply_one (by omega) (by omega) _
    rw [hvec]; exact det_fin_one_smul (lensCellCount_of_mem (by omega)) (c (1 + 1)) _
  have hbr0 : HomologicalComplex.torsionBracket c (by simp) (by simp) (hacyc (-1 + 1))
      (b (-1 + 1)) (b (-1)) (s (-1)) (hs (-1)) = ζ - 1 := by
    rw [HomologicalComplex.torsionBracket_eq_det_left c _ _ (hacyc (-1 + 1)) _ _ _ _
      (by simp [lensBoundaryRank])]
    have hvec : (fun l : Fin (lensCellCount (-1 + 1)) ↦
        (b (-1 + 1) (Fin.cast (by simp [lensBoundaryRank] :
          lensCellCount (-1 + 1) = lensBoundaryRank (-1 + 1)) l) : C.X (-1 + 1))) = fun _ ↦
        (ζ - 1) • c (-1 + 1) ⟨0, by simp⟩ := by
      ext l
      rw [← hs (-1 + 1) _, lensBoundarySection_apply_of_mem p q ζ hζp (Or.inr (by omega)) _,
        lensCellularBasis_apply_of_mem p q ζ hζp (by omega) _]
      change (C.d ((-1 + 1) + 1) (-1 + 1)).hom (lensEquivComplex (by omega) 1) = _
      rw [lensTwistedChainComplex_d_succ]; dsimp only [lensTwistedD]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact lensScalarHom_apply_one (by omega) (by omega) _
    rw [hvec]; exact det_fin_one_smul (lensCellCount_of_mem (by omega)) (c (-1 + 1)) _
  rw [hbr0, hbr1, hbr2, hbr3]; simp [Int.negOnePow, mul_comm]

/-- Agreement of the canonical `HomologicalComplex.reidemeisterTorsion` with the closed-form
invariant `lensReidemeisterTorsion p q ζ`. -/
theorem lensTwistedChainComplex_reidemeisterTorsion_eq (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (ζ : ℂ) (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    (lensTwistedChainComplex p q ζ hζp).reidemeisterTorsion (lensCellularBasis p q ζ hζp) =
      lensReidemeisterTorsion p q ζ :=
  (lensTwistedChainComplex_reidemeisterTorsion p q ζ hζp hζ1).trans
    (lensReidemeisterTorsion_apply p q ζ).symm

/-! ### 3. Franz's Independence Lemma via `DirichletCharacter.LFunction_apply_one_ne_zero` -/

private lemma sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ℕ) [NeZero f] (g : ZMod f → M) :
    (∑ i ∈ Finset.range f, g i) = ∑ x : ZMod f, g x :=
  Finset.sum_bij' (fun i _ ↦ (i : ZMod f)) (fun x _ ↦ x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)

private lemma dirichletChar_norm_sum_range_le {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f}
    (hψ : ψ ≠ 1) (n : ℕ) : ‖∑ i ∈ Finset.range n, ψ i‖ ≤ f := by
  have hf_pos : 0 < f := NeZero.pos f
  have hblock : ∀ m : ℕ, (∑ i ∈ Finset.range (m * f), ψ i) = 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (m * f) f), ih,
        zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simp_rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      rw [sum_range_zmod, ψ.sum_eq_zero_of_ne_one hψ]
  rw [show n = (n / f) * f + n % f by rw [mul_comm, Nat.div_add_mod],
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right ((n / f) * f) (n % f)), hblock, zero_add]
  calc ‖∑ i ∈ Finset.Ico ((n / f) * f) ((n / f) * f + n % f), ψ i‖
      ≤ ∑ i ∈ Finset.Ico ((n / f) * f) ((n / f) * f + n % f), ‖ψ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ico ((n / f) * f) ((n / f) * f + n % f), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ ψ.norm_le_one i
    _ = ((n % f : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    _ ≤ (f : ℝ) := Nat.cast_le.mpr (Nat.mod_lt n hf_pos).le

private lemma dirichletChar_tendsto_sum_range_div {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1) (hf_gt : 1 < f) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ψ i / (i : ℂ)) Filter.atTop
      (𝓝 (DirichletCharacter.LFunction ψ 1)) := by
  have hψ0 : ψ 0 = 0 := ψ.map_zero' hf_gt.ne'
  set S : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range n, ψ i
  let g : ℝ → ℕ → ℂ := fun δ i ↦ if i = 0 then 1 else (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ)
  have hg_pos : ∀ δ {i : ℕ}, 1 ≤ i → g δ i = (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ) :=
    fun _ {_} hi ↦ ite_eq_right (by omega)
  have hterm_eq : ∀ (δ : ℝ) (n : ℕ), ψ n * g δ n = ψ n / (n : ℂ) ^ (1 + (δ : ℂ)) := fun δ n ↦ by
    rcases n with _ | n
    · rw [Nat.cast_zero, hψ0, zero_mul, zero_div]
    · rw [hg_pos δ (by omega), Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
      push_cast; rw [show (-(1 : ℂ) - (δ : ℂ)) = -(1 + (δ : ℂ)) by ring,
        Complex.cpow_neg, div_eq_mul_inv]
  have hg_diff_le : ∀ (δ : ℝ) (_ : 0 ≤ δ) (_ : δ ≤ 1) (i : ℕ) (_ : 1 ≤ i),
      ((i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ)) ≤ 2 / (i : ℝ) ^ 2 := by
    intro δ hδ0 hδ1 i hi
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
    have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ (-1 - δ))) (Set.Icc (i : ℝ) (i + 1)) :=
      (ContinuousOn.rpow_const continuousOn_id
        (fun x hx ↦ Or.inl (by dsimp only [id_eq]; linarith [hx.1]))).neg
    have hderiv : ∀ x ∈ Set.Ioo (i : ℝ) (i + 1),
        HasDerivAt (fun t : ℝ ↦ -(t ^ (-1 - δ))) ((1 + δ) * x ^ (-2 - δ)) x := fun x hx ↦ by
      have h1 := (Real.hasDerivAt_rpow_const (p := -1 - δ)
        (Or.inl (by linarith [hx.1] : x ≠ 0))).neg
      convert h1 using 1; rw [show (-1 - δ - 1 : ℝ) = -2 - δ by ring]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(t ^ (-1 - δ)))
      (fun t : ℝ ↦ (1 + δ) * t ^ (-2 - δ)) (by linarith : (i : ℝ) < i + 1) hcont hderiv
    have hc_ge : (1 : ℝ) ≤ c := by linarith [hc_mem.1, (by exact_mod_cast hi : (1 : ℝ) ≤ i)]
    have hpow1 := Real.rpow_le_rpow_of_exponent_le hc_ge (by linarith : -2 - δ ≤ -2)
    have hpow2 := Real.rpow_le_rpow_of_nonpos hi_pos hc_mem.1.le (by norm_num : (-2 : ℝ) ≤ 0)
    have hi_inv : (i : ℝ) ^ (-2 : ℝ) = 1 / (i : ℝ) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hi_pos.le,
        Real.rpow_natCast, one_div]
    calc (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) = (1 + δ) * c ^ (-2 - δ) := by
          rw [hc_eq]; ring
      _ ≤ 2 * (1 / (i : ℝ) ^ 2) := mul_le_mul (by linarith)
          (hpow1.trans (hpow2.trans_eq hi_inv)) (by positivity) (by norm_num)
      _ = 2 / (i : ℝ) ^ 2 := by ring
  have hbyparts : ∀ (δ : ℝ) (n : ℕ), 1 ≤ n →
      (∑ i ∈ Finset.range n, ψ i * g δ i) =
        S n * g δ (n - 1) - ∑ i ∈ Finset.Ico 1 (n - 1), S (i + 1) * (g δ (i + 1) - g δ i) := by
    intro δ n hn; have hbp := Finset.sum_range_by_parts' (fun i ↦ ψ i) (fun i ↦ g δ i) n
    simp only [smul_eq_mul] at hbp
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [S, hψ0]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n - 1), Finset.sum_range_one,
        show (∑ i ∈ Finset.range (0 + 1), ψ i) = 0 by simp [hψ0], zero_mul, zero_add] at hbp
      exact hbp
  let Fterm : ℝ → ℕ → ℂ := fun δ i ↦ if 1 ≤ i then S (i + 1) * (g δ (i + 1) - g δ i) else 0
  have hdom_bound : ∀ (δ : ℝ) (_ : 0 ≤ δ) (_ : δ ≤ 1) (i : ℕ),
      ‖Fterm δ i‖ ≤ if 1 ≤ i then (f : ℝ) * (2 / (i : ℝ) ^ 2) else 0 := by
    intro δ hδ0 hδ1 i; dsimp only [Fterm]; split_ifs with hi
    · rw [norm_mul, hg_pos δ (by omega : 1 ≤ i + 1), hg_pos δ hi]
      have hdiff_eq : ((((i + 1 : ℕ) : ℝ) ^ (-1 - δ) : ℝ) : ℂ) -
          (((i : ℝ) ^ (-1 - δ) : ℝ) : ℂ) =
          -((((i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) : ℝ)) : ℂ) := by push_cast; ring
      have hnonneg : 0 ≤ (i : ℝ) ^ (-1 - δ) - (i + 1 : ℝ) ^ (-1 - δ) :=
        sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hi) (by linarith) (by linarith))
      rw [hdiff_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      exact mul_le_mul (dirichletChar_norm_sum_range_le hψ (i + 1))
        (hg_diff_le δ hδ0 hδ1 i hi) hnonneg (Nat.cast_nonneg f)
    · simp
  have hsumm_dom : Summable (fun i : ℕ ↦ if 1 ≤ i then (f : ℝ) * (2 / (i : ℝ) ^ 2) else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) (fun i ↦ by
      split_ifs
      · rw [div_eq_mul_inv]; ring_nf; rfl
      · positivity) ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((f : ℝ) * 2))
  have htend_Ico : ∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
      Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Ico 1 (n - 1), S (i + 1) * (g δ (i + 1) - g δ i))
        Filter.atTop (𝓝 (∑' i : ℕ, Fterm δ i)) := fun δ hδ0 hδ1 ↦ by
    refine ((Summable.of_norm_bounded hsumm_dom (hdom_bound δ hδ0 hδ1)).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn; dsimp only [Function.comp_def]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n - 1), Finset.sum_range_one]
    simp only [Fterm, show ¬ (1 ≤ 0) by decide, ite_false, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_Ico.mp hi).1
  have htend_Sn : ∀ (δ : ℝ) (_ : 0 ≤ δ),
      Filter.Tendsto (fun n : ℕ ↦ S n * g δ (n - 1)) Filter.atTop (𝓝 0) := fun δ hδ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 2 * (f : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [norm_mul, hg_pos δ (by omega : 1 ≤ n - 1), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle1 : ((n - 1 : ℕ) : ℝ) ^ (-1 - δ) ≤ ((n - 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ n - 1) : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ)) (by linarith)
    rw [Real.rpow_neg_one, inv_eq_one_div] at hle1
    have hinv_le : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc ‖S n‖ * ((n - 1 : ℕ) : ℝ) ^ (-1 - δ) ≤ (f : ℝ) * (2 / (n : ℝ)) :=
          mul_le_mul (dirichletChar_norm_sum_range_le hψ n) (hle1.trans hinv_le)
            (by positivity) (Nat.cast_nonneg f)
      _ = 2 * (f : ℝ) / (n : ℝ) := by ring
  have htend_sum : ∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
      Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ψ i * g δ i) Filter.atTop
        (𝓝 (-∑' i : ℕ, Fterm δ i)) := fun δ hδ0 hδ1 ↦
    Filter.Tendsto.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hbyparts δ n hn).symm)
      (by simpa only [zero_sub] using (htend_Sn δ hδ0).sub (htend_Ico δ hδ0 hδ1))
  have hL_eq : ∀ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1),
      DirichletCharacter.LFunction ψ (1 + (δ : ℂ)) = -∑' i : ℕ, Fterm δ i := fun δ hδ0 hδ1 ↦ by
    have hre : 1 < (1 + (δ : ℂ)).re := by simp [hδ0]
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hre]
    refine tendsto_nhds_unique
      ((ZMod.LSeriesSummable_of_one_lt_re ψ hre).hasSum.tendsto_sum_nat.congr
        fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_) (htend_sum δ hδ0.le hδ1)
    rcases i with _ | i
    · rw [LSeries.term_zero, hterm_eq, Nat.cast_zero, hψ0, zero_div]
    · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i), hterm_eq]
  have htend_Fterm : Filter.Tendsto (fun δ : ℝ ↦ ∑' i : ℕ, Fterm δ i) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' i : ℕ, Fterm 0 i)) := by
    refine tendsto_tsum_of_dominated_convergence hsumm_dom (fun i ↦ ?_)
      (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
          exact hdom_bound δ hδ.1.le hδ.2.le)
    dsimp only [Fterm]; split_ifs with hi
    · simp_rw [hg_pos _ (by omega : 1 ≤ i + 1), hg_pos _ hi]
      have hcr : ∀ m : ℕ, 1 ≤ m →
          Continuous (fun δ : ℝ ↦ (((m : ℝ) ^ (-1 - δ) : ℝ) : ℂ)) := fun m hm ↦
        Complex.continuous_ofReal.comp ((continuous_const (y := (m : ℝ))).rpow
          ((continuous_const (y := (-1 : ℝ))).sub continuous_id)
          (fun _ ↦ Or.inl ((by exact_mod_cast hm : (0 : ℝ) < m).ne')))
      exact ((continuous_const.mul ((hcr (i + 1) (by omega)).sub
        (hcr i hi))).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  have htend_L1 : Filter.Tendsto (fun δ : ℝ ↦ DirichletCharacter.LFunction ψ (1 + (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-∑' i : ℕ, Fterm 0 i)) := htend_Fterm.neg.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ; exact (hL_eq δ hδ.1 hδ.2.le).symm)
  have htend_add : Filter.Tendsto (fun δ : ℝ ↦ (1 : ℂ) + (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have htend_L2 : Filter.Tendsto (fun δ : ℝ ↦ DirichletCharacter.LFunction ψ (1 + (δ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (DirichletCharacter.LFunction ψ 1)) :=
    (DirichletCharacter.differentiableAt_LFunction ψ 1 (Or.inr hψ)).continuousAt.tendsto.comp
      htend_add
  rw [← tendsto_nhds_unique htend_L1 htend_L2]
  refine (htend_sum 0 le_rfl zero_le_one).congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm_eq]; simp [Complex.cpow_one]

private lemma one_sub_re_pos_of_norm_eq_one_of_ne_one {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) :
    0 < (1 - w).re := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw_norm, one_pow]
  have hre_lt : w.re < 1 := by
    by_contra hle; push Not at hle; have : 1 ≤ w.re ^ 2 := by nlinarith
    have him0 : w.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg w.im))
    rw [him0, zero_pow two_ne_zero, add_zero] at hsq
    exact hw_ne (Complex.ext (by rw [Complex.one_re]; nlinarith) him0)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma LFunction_apply_one_eq_neg_inv_gaussSum_mul_sum_log {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (hψ_ne : ψ ≠ 1) (hf_gt : 1 < f) :
    DirichletCharacter.LFunction ψ 1 =
      -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)) := by
  have hg_ne : gaussSum ψ⁻¹ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim.inv (ZMod.isPrimitive_stdAddChar f)
  have hfourier : ∀ n : ℕ, ψ n = (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
      ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n := fun n ↦ by
    have hft := hprim.inv.fourierTransform_eq_inv_mul_gaussSum (-n : ZMod f)
    rw [inv_inv, neg_neg, ZMod.dft_apply] at hft
    simp_rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _)] at hft
    have hsum_zmod : (∑ j : ZMod f, ψ⁻¹ j * ZMod.stdAddChar (-(j * (-n : ZMod f)))) =
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n := by
      rw [← sum_range_zmod, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f),
        Finset.sum_range_one, Nat.cast_zero, ψ⁻¹.map_zero' hf_gt.ne', zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1; rw [mul_neg, neg_neg, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [hsum_zmod] at hft; field_simp [hg_ne]; linear_combination -hft
  have hpow_series : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, (ψ n / (n : ℂ)) * (r : ℂ) ^ n) = -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) := by
    intro r hr0 hr1
    have hhas : ∀ a ∈ Finset.Ico 1 f, HasSum (fun n : ℕ ↦ (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ))))
        ((1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          (ψ⁻¹ a * (-Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ))))) := fun a _ ↦
      ((Complex.hasSum_taylorSeries_neg_log (by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]; exact hr1)).mul_left (ψ⁻¹ a)).mul_left _
    have hsum := (hasSum_sum hhas).tsum_eq
    have hterm_eq : ∀ n : ℕ, (∑ a ∈ Finset.Ico 1 f, (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
        (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ)))) =
        (ψ n / (n : ℂ)) * (r : ℂ) ^ n := fun n ↦ by
      have h1 : ∀ a : ℕ, (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
          (ψ⁻¹ a * ((ZMod.stdAddChar (a : ZMod f) * (r : ℂ)) ^ n / (n : ℂ))) =
          (1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
            (ψ⁻¹ a * ZMod.stdAddChar (a : ZMod f) ^ n) * ((r : ℂ) ^ n / (n : ℂ)) :=
        fun a ↦ by rw [mul_pow]; ring
      rw [Finset.sum_congr rfl (fun a _ ↦ h1 a), ← Finset.sum_mul, ← Finset.mul_sum,
        ← hfourier n]; ring
    simp_rw [hterm_eq] at hsum; rw [hsum, ← Finset.mul_sum]
    simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
  have habel : Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (ψ n / (n : ℂ)) * (r : ℂ) ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction ψ 1)) :=
    Filter.tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
      (dirichletChar_tendsto_sum_range_div hψ_ne hf_gt))
  have hterm_lim : ∀ a ∈ Finset.Ico 1 f,
      Filter.Tendsto (fun r : ℝ ↦ ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)))) := by
    intro a ha; obtain ⟨ha1, haf⟩ := Finset.mem_Ico.mp ha
    have hw_ne : ZMod.stdAddChar (a : ZMod f) ≠ 1 := fun heq ↦ by
      have h0 : (a : ZMod f) = 0 :=
        ZMod.injective_stdAddChar (heq.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
      rw [ZMod.natCast_eq_zero_iff] at h0; exact Nat.not_dvd_of_pos_of_lt ha1 haf h0
    have hslit : 1 - ZMod.stdAddChar (a : ZMod f) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_re_pos_of_norm_eq_one_of_ne_one
        (by rw [ZMod.stdAddChar_apply, Circle.norm_coe]) hw_ne))
    have hsub_lim : Filter.Tendsto (fun r : ℝ ↦ (1 : ℂ) - ZMod.stdAddChar (a : ZMod f) * (r : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 (1 - ZMod.stdAddChar (a : ZMod f))) := by
      simpa only [Complex.ofReal_one, mul_one] using (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_const_nhds (x := ZMod.stdAddChar (a : ZMod f))).mul
          ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))))
    exact tendsto_const_nhds.mul ((continuousAt_id.clog hslit).tendsto.comp hsub_lim)
  have hsum_lim : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 f →
      Filter.Tendsto
        (fun r : ℝ ↦ ∑ a ∈ S, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f) * (r : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ a ∈ S, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)))) := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert b T hb ih =>
      simp_rw [Finset.sum_insert hb]; exact (hterm_lim b (hS (Finset.mem_insert_self b T))).add
        (ih (Finset.Subset.trans (Finset.subset_insert b T) hS))
  exact tendsto_nhds_unique (habel.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr; exact hpow_series r hr.1 hr.2))
    (tendsto_const_nhds.mul (hsum_lim _ Finset.Subset.rfl))

private lemma stdAddChar_neg_eq_star (f : ℕ) [NeZero f] (x : ZMod f) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  have hmul : ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow,
      Complex.ofReal_one]
  rw [AddChar.map_neg_eq_inv]; exact inv_eq_of_mul_eq_one_right hmul

private lemma LFunction_apply_one_eq_of_isPrimitive_of_even {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (heven : ψ.Even) (hψ_ne : ψ ≠ 1)
    (hf_gt : 1 < f) :
    DirichletCharacter.LFunction ψ 1 = -(1 / gaussSum ψ⁻¹ ZMod.stdAddChar) *
      ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * ((Real.log ‖(1 : ℂ) -
        ZMod.stdAddChar (a : ZMod f)‖ : ℝ) : ℂ) := by
  rw [LFunction_apply_one_eq_neg_inv_gaussSum_mul_sum_log hprim hψ_ne hf_gt]; congr 1
  have heven_inv : ψ⁻¹.Even := by
    rw [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', heven, inv_one]
  set S₁ := ∑ a ∈ Finset.Ico 1 f, ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f))
  set S₂ := ∑ a ∈ Finset.Ico 1 f,
    ψ⁻¹ a * ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (a : ZMod f)‖ : ℝ) : ℂ)
  have hmem : ∀ a ∈ Finset.Ico 1 f, f - a ∈ Finset.Ico 1 f := fun _ ha ↦
    Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp ha).2; omega,
      by have := (Finset.mem_Ico.mp ha).1; omega⟩
  have hrefl : S₁ = ∑ a ∈ Finset.Ico 1 f,
      ψ⁻¹ ((f - a : ℕ) : ZMod f) * Complex.log (1 - ZMod.stdAddChar ((f - a : ℕ) : ZMod f)) :=
    (Finset.sum_bij' (fun a _ ↦ f - a) (fun a _ ↦ f - a) hmem hmem
      (fun _ ha ↦ by have := (Finset.mem_Ico.mp ha).2; omega)
      (fun _ ha ↦ by have := (Finset.mem_Ico.mp ha).2; omega) (fun _ _ ↦ rfl)).symm
  have h2S₁ : 2 * S₁ = 2 * S₂ := by
    calc 2 * S₁ = S₁ + S₁ := two_mul S₁
      _ = ∑ a ∈ Finset.Ico 1 f, (ψ⁻¹ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod f)) +
            ψ⁻¹ ((f - a : ℕ) : ZMod f) *
              Complex.log (1 - ZMod.stdAddChar ((f - a : ℕ) : ZMod f))) := by
          conv_lhs => rhs; rw [hrefl]
          exact Finset.sum_add_distrib.symm
      _ = ∑ a ∈ Finset.Ico 1 f,
            2 * (ψ⁻¹ a * ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (a : ZMod f)‖ : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          obtain ⟨ha1, haf⟩ := Finset.mem_Ico.mp ha
          have hcast : ((f - a : ℕ) : ZMod f) = -(a : ZMod f) := by
            rw [Nat.cast_sub haf.le, ZMod.natCast_self, zero_sub]
          have hw_ne : ZMod.stdAddChar (a : ZMod f) ≠ 1 := fun heq ↦ by
            have h0 : (a : ZMod f) = 0 := ZMod.injective_stdAddChar
              (heq.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
            rw [ZMod.natCast_eq_zero_iff] at h0; exact Nat.not_dvd_of_pos_of_lt ha1 haf h0
          have hre_pos : 0 < (1 - ZMod.stdAddChar (a : ZMod f)).re :=
            one_sub_re_pos_of_norm_eq_one_of_ne_one
              (by rw [ZMod.stdAddChar_apply, Circle.norm_coe]) hw_ne
          have harg_ne : (1 - ZMod.stdAddChar (a : ZMod f)).arg ≠ Real.pi := by
            rw [ne_eq, Complex.arg_eq_pi_iff]; rintro ⟨hle, _⟩; linarith
          rw [show ψ⁻¹ ((f - a : ℕ) : ZMod f) = ψ⁻¹ (a : ZMod f) by
              rw [hcast, heven_inv.to_fun (a : ZMod f)],
            show 1 - ZMod.stdAddChar ((f - a : ℕ) : ZMod f) =
              starRingEnd ℂ (1 - ZMod.stdAddChar (a : ZMod f)) by
              rw [hcast, stdAddChar_neg_eq_star, map_sub, map_one],
            Complex.log_conj _ harg_ne, ← mul_add, Complex.add_conj, Complex.log_re]
          push_cast; ring
      _ = 2 * S₂ := (Finset.mul_sum _ _ _).symm
  exact mul_left_cancel₀ two_ne_zero h2S₁

private lemma sum_units_primitive_even_mul_log_ne_zero {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (hprim : ψ.IsPrimitive) (heven : ψ.Even) (hψ_ne : ψ ≠ 1)
    (hf_gt : 1 < f) :
    ∑ u : (ZMod f)ˣ, ψ⁻¹ (u : ZMod f) *
      ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (u : ZMod f)‖ : ℝ) : ℂ) ≠ 0 := by
  have hL_ne : DirichletCharacter.LFunction ψ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hψ_ne
  rw [LFunction_apply_one_eq_of_isPrimitive_of_even hprim heven hψ_ne hf_gt] at hL_ne
  have hsum_Ico_ne := right_ne_zero_of_mul hL_ne
  have hsum_eq : (∑ a ∈ Finset.Ico 1 f,
        ψ⁻¹ a * ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (a : ZMod f)‖ : ℝ) : ℂ)) =
      ∑ u : (ZMod f)ˣ, ψ⁻¹ (u : ZMod f) *
        ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (u : ZMod f)‖ : ℝ) : ℂ) := by
    have h1 : (∑ a ∈ Finset.Ico 1 f,
          ψ⁻¹ a * ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (a : ZMod f)‖ : ℝ) : ℂ)) =
        ∑ x : ZMod f, ψ⁻¹ x * ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar x‖ : ℝ) : ℂ) := by
      rw [← sum_range_zmod, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f),
        Finset.sum_range_one, Nat.cast_zero, ψ⁻¹.map_zero' hf_gt.ne', zero_mul, zero_add]
    rw [h1]; symm
    refine Finset.sum_of_injOn (fun u : (ZMod f)ˣ ↦ (u : ZMod f))
      (fun _ _ _ _ h ↦ Units.ext h) (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ ↦ rfl)
    intro x _ hx_not_mem
    exact by rw [MulChar.map_nonunit _ fun hx ↦ hx_not_mem ⟨hx.unit, Finset.mem_univ _, rfl⟩,
      zero_mul]
  rwa [← hsum_eq]

private lemma sum_unitsMap_fiber_mul {f p : ℕ} [NeZero f] [NeZero p] (hf : f ∣ p)
    (F : (ZMod f)ˣ → ℂ) : ∃ c : ℕ, 0 < c ∧
      (∑ w : (ZMod p)ˣ, F (ZMod.unitsMap hf w)) = (c : ℂ) * ∑ y : (ZMod f)ˣ, F y := by
  let g := ZMod.unitsMap hf; let c := (Finset.univ.filter (fun w : (ZMod p)ˣ ↦ g w = 1)).card
  refine ⟨c, Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_one g⟩⟩, ?_⟩
  have hfib : ∀ y : (ZMod f)ˣ, (Finset.univ.filter (fun w : (ZMod p)ˣ ↦ g w = y)).card = c := by
    intro y; obtain ⟨w₀, hw₀⟩ := ZMod.unitsMap_surjective (m := p) hf y
    refine Finset.card_bij (fun w _ ↦ w₀⁻¹ * w) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_mul, map_inv, hw₀, hw, inv_mul_cancel]
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨w₀ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hw₀, hw, mul_one]⟩,
        by simp⟩
  calc ∑ w : (ZMod p)ˣ, F (g w)
      = ∑ w : (ZMod p)ˣ, ∑ y : (ZMod f)ˣ, (if g w = y then F y else 0) :=
        Finset.sum_congr rfl fun w _ ↦ by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ y : (ZMod f)ˣ, ∑ w : (ZMod p)ˣ, (if g w = y then F y else 0) := Finset.sum_comm
    _ = ∑ y : (ZMod f)ˣ, (c : ℂ) * F y := Finset.sum_congr rfl fun y _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, hfib y, nsmul_eq_mul]
    _ = (c : ℂ) * ∑ y : (ZMod f)ˣ, F y := (Finset.mul_sum _ _ _).symm

private lemma pow_stdAddChar_div_eq {f p : ℕ} [NeZero f] [NeZero p] (hf : f ∣ p)
    (w : (ZMod p)ˣ) :
    ZMod.stdAddChar ((p / f : ℕ) : ZMod p) ^ (w : ZMod p).val =
      ZMod.stdAddChar ((ZMod.unitsMap hf w : (ZMod f)ˣ) : ZMod f) := by
  have hcast : ((ZMod.unitsMap hf w : (ZMod f)ˣ) : ZMod f) = (((w : ZMod p).val : ℕ) : ZMod f) := by
    rw [ZMod.unitsMap_val, ← ZMod.natCast_val]
  rw [hcast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Nat.cast_mul,
    ← Int.cast_natCast ((w : ZMod p).val * (p / f)), ZMod.stdAddChar_coe,
    ← Int.cast_natCast (w : ZMod p).val, ZMod.stdAddChar_coe]
  have hp_eq : (p : ℂ) = (f : ℂ) * ((p / f : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hf).symm
  have hpf_ne : ((p / f : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hp_eq; exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) hp_eq
  congr 1; rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, hp_eq]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne f), hpf_ne]

/-- **Franz's independence lemma for cyclotomic units**: if `a : (ZMod p)ˣ → ℝ` is even, has
sum `0`, and satisfies `∑ u, a u * Real.log ‖1 - ζ ^ u.val‖ = 0` for all `p`-th roots of unity
`ζ ≠ 1`, then `a u = 0` for every `u : (ZMod p)ˣ`. -/
theorem franzIndependence_cyclotomicUnits_lemma (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (a : (ZMod p)ˣ → ℝ) (heven : ∀ u : (ZMod p)ˣ, a (-u) = a u)
    (hsum : ∑ u : (ZMod p)ˣ, a u = 0)
    (hlog : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 →
      ∑ u : (ZMod p)ˣ, a u * Real.log ‖(1 : ℂ) - ζ ^ (u : ZMod p).val‖ = 0) :
    ∀ u : (ZMod p)ˣ, a u = 0 := by
  have hchar : ∀ χ : DirichletCharacter ℂ p,
      ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ) = 0 := by
    intro χ; rcases eq_or_ne χ 1 with rfl | hχ_ne
    · simp only [inv_one, MulChar.one_apply (Units.isUnit _), one_mul]; exact_mod_cast hsum
    · rcases DirichletCharacter.even_or_odd χ with heven_χ | hodd_χ
      · set f := χ.conductor; have : NeZero f := ⟨χ.conductor_ne_zero⟩
        have hf_dvd : f ∣ p := χ.conductor_dvd_level
        have hf_gt : 1 < f := by
          have := NeZero.pos f
          have : f ≠ 1 := fun hf1 ↦ hχ_ne ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hf1)
          omega
        set ψ : DirichletCharacter ℂ f := χ.primitiveCharacter
        have hψ_ne : ψ ≠ 1 := fun h1 ↦ hχ_ne <| by
          rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]; dsimp only [ψ] at h1
          rw [h1, DirichletCharacter.changeLevel_one]
        have hψ_even : ψ.Even := by
          rw [DirichletCharacter.Even, ← Int.cast_one, ← Int.cast_neg,
            DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
              (⟨-1, 0, by norm_num⟩ : IsCoprime (-1 : ℤ) _)]
          simpa only [DirichletCharacter.Even, Int.cast_neg, Int.cast_one] using heven_χ
        have hψinv_even : ψ⁻¹.Even := by
          rw [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', hψ_even, inv_one]
        let ζ₀ : ℂ := ZMod.stdAddChar ((p / f : ℕ) : ZMod p)
        have hζ₀p : ζ₀ ^ p = 1 := by
          dsimp only [ζ₀]
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
            AddChar.map_zero_eq_one]
        have hζ₀1 : ζ₀ ≠ 1 := fun h1 ↦ by
          have hz0 : ((p / f : ℕ) : ZMod p) = 0 := ZMod.injective_stdAddChar
            (h1.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
          rw [ZMod.natCast_eq_zero_iff] at hz0
          have hpf_pos : 0 < p / f :=
            Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hf_dvd) (NeZero.pos f)
          exact Nat.not_dvd_of_pos_of_lt hpf_pos
            ((lt_mul_of_one_lt_left hpf_pos hf_gt).trans_eq (Nat.mul_div_cancel' hf_dvd)) hz0
        have hlog_v : ∀ v : (ZMod p)ˣ, (∑ u : (ZMod p)ˣ, (a u : ℂ) *
            ((Real.log ‖(1 : ℂ) - ζ₀ ^ ((u * v : (ZMod p)ˣ) : ZMod p).val‖ : ℝ) : ℂ)) = 0 := by
          intro v
          have h0 := hlog (ζ₀ ^ (v : ZMod p).val)
            (by rw [← pow_mul, mul_comm, pow_mul, hζ₀p, one_pow])
            (pow_unit_ne_one_of_ne_one hζ₀p hζ₀1 v)
          have hcongr : (∑ u : (ZMod p)ˣ,
                a u * Real.log ‖(1 : ℂ) - (ζ₀ ^ (v : ZMod p).val) ^ (u : ZMod p).val‖) =
              ∑ u : (ZMod p)ˣ,
                a u * Real.log ‖(1 : ℂ) - ζ₀ ^ ((u * v : (ZMod p)ˣ) : ZMod p).val‖ :=
            Finset.sum_congr rfl fun u _ ↦ by
              congr 3; rw [← pow_mul, zpow_mod_eq_of_pow_eq_one hζ₀p, mul_comm,
                ← ZMod.val_mul, ← Units.val_mul]
          rw [hcongr] at h0; exact_mod_cast h0
        have hdouble : (∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ)) *
            (∑ w : (ZMod p)ˣ, χ (w : ZMod p) *
              ((Real.log ‖(1 : ℂ) - ζ₀ ^ (w : ZMod p).val‖ : ℝ) : ℂ)) = 0 := by
          have hleft : (∑ v : (ZMod p)ˣ, χ (v : ZMod p) * ∑ u : (ZMod p)ˣ, (a u : ℂ) *
              ((Real.log ‖(1 : ℂ) - ζ₀ ^ ((u * v : (ZMod p)ˣ) : ZMod p).val‖ : ℝ) : ℂ)) = 0 := by
            simp_rw [hlog_v, mul_zero, Finset.sum_const_zero]
          rw [← hleft, Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_bij (fun v _ ↦ u * v)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel h)
            (fun w _ ↦ ⟨u⁻¹ * w, Finset.mem_univ _, by simp⟩) fun v _ ↦ ?_).symm
          have hχu : χ⁻¹ (u : ZMod p) * χ ((u * v : (ZMod p)ˣ) : ZMod p) = χ (v : ZMod p) := by
            rw [Units.val_mul, map_mul, ← mul_assoc, ← MulChar.mul_apply, inv_mul_cancel,
              MulChar.one_apply u.isUnit, one_mul]
          rw [← hχu]; ring
        have hsecond_ne : (∑ w : (ZMod p)ˣ, χ (w : ZMod p) *
            ((Real.log ‖(1 : ℂ) - ζ₀ ^ (w : ZMod p).val‖ : ℝ) : ℂ)) ≠ 0 := by
          have hχw : ∀ w : (ZMod p)ˣ, χ (w : ZMod p) = ψ (ZMod.unitsMap hf_dvd w) := fun w ↦ by
            conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]
            rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := ψ) hf_dvd w,
              ← ZMod.unitsMap_val hf_dvd w]
          have hcongr : (∑ w : (ZMod p)ˣ, χ (w : ZMod p) *
                ((Real.log ‖(1 : ℂ) - ζ₀ ^ (w : ZMod p).val‖ : ℝ) : ℂ)) =
              ∑ w : (ZMod p)ˣ, ψ ((ZMod.unitsMap hf_dvd w : (ZMod f)ˣ) : ZMod f) *
                ((Real.log ‖(1 : ℂ) -
                  ZMod.stdAddChar ((ZMod.unitsMap hf_dvd w : (ZMod f)ˣ) : ZMod f)‖ : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hχw w, pow_stdAddChar_div_eq hf_dvd w]
          obtain ⟨c, hc_pos, hfib⟩ := sum_unitsMap_fiber_mul hf_dvd
            (fun y : (ZMod f)ˣ ↦ ψ (y : ZMod f) *
              ((Real.log ‖(1 : ℂ) - ZMod.stdAddChar (y : ZMod f)‖ : ℝ) : ℂ))
          rw [hcongr, hfib]; refine mul_ne_zero (Nat.cast_ne_zero.mpr hc_pos.ne') ?_
          simpa only [inv_inv] using sum_units_primitive_even_mul_log_ne_zero
            χ.primitiveCharacter_isPrimitive.inv hψinv_even (inv_ne_one.mpr hψ_ne) hf_gt
        exact (mul_eq_zero.mp hdouble).resolve_right hsecond_ne
      · have hodd_inv : χ⁻¹.Odd := by
          rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hodd_χ, inv_neg, inv_one]
        have hneg_sum : (∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ)) =
            -(∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ)) := by
          calc (∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ))
              = ∑ u : (ZMod p)ˣ, χ⁻¹ ((-u : (ZMod p)ˣ) : ZMod p) * (a (-u) : ℂ) :=
                (Finset.sum_bij (fun u _ ↦ -u) (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
                  (fun _ _ ↦ rfl)).symm
            _ = ∑ u : (ZMod p)ˣ, -(χ⁻¹ (u : ZMod p) * (a u : ℂ)) := Finset.sum_congr rfl
                fun u _ ↦ by rw [Units.val_neg, hodd_inv.to_fun (u : ZMod p), heven u, neg_mul]
            _ = -(∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ)) := Finset.sum_neg_distrib _
        exact (mul_eq_zero.mp (by linear_combination hneg_sum :
          (2 : ℂ) * (∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ)) = 0)).resolve_left
          two_ne_zero
  intro v
  have horth : (p.totient : ℂ) * (a v : ℂ) = 0 := by
    calc (p.totient : ℂ) * (a v : ℂ)
        = ∑ u : (ZMod p)ˣ, (a u : ℂ) *
            (if (u : ZMod p) = (v : ZMod p) then (p.totient : ℂ) else 0) := by
          rw [Finset.sum_eq_single v]
          · simp [mul_comm]
          · intro u _ huv; simp [show (u : ZMod p) ≠ (v : ZMod p) from fun h ↦ huv (Units.ext h)]
          · intro hv; exact absurd (Finset.mem_univ v) hv
      _ = ∑ u : (ZMod p)ˣ, (a u : ℂ) *
            ∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p)⁻¹ * χ (v : ZMod p) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit (v : ZMod p)]
      _ = ∑ χ : DirichletCharacter ℂ p, χ (v : ZMod p) *
            ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (a u : ℂ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [ZMod.inv_coe_unit u, ← Ring.inverse_unit u, ← MulChar.inv_apply]; ring
      _ = 0 := by simp_rw [hchar, mul_zero, Finset.sum_const_zero]
  exact_mod_cast (mul_eq_zero.mp horth).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')

/-- Integer multiplicative corollary of Franz's independence lemma: if `a : (ZMod p)ˣ → ℤ` is
even with `∑ u, a u = 0` and `∏ u, ‖1 - ζ ^ u.val‖ ^ (a u) = 1` for every `p`-th root of
unity `ζ ≠ 1`, then `a u = 0` for every `u : (ZMod p)ˣ`. -/
theorem franzIndependence_cyclotomicUnits_int_mul (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (a : (ZMod p)ˣ → ℤ) (heven : ∀ u : (ZMod p)ˣ, a (-u) = a u)
    (hsum : ∑ u : (ZMod p)ˣ, a u = 0)
    (hprod : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 →
      ∏ u : (ZMod p)ˣ, ‖(1 : ℂ) - ζ ^ (u : ZMod p).val‖ ^ (a u) = 1) :
    ∀ u : (ZMod p)ˣ, a u = 0 := by
  have ha : ∀ u : (ZMod p)ˣ, (a u : ℝ) = 0 := by
    refine franzIndependence_cyclotomicUnits_lemma p hp (fun u ↦ (a u : ℝ))
      (fun u ↦ by exact_mod_cast heven u) (by exact_mod_cast hsum) fun ζ hζp hζ1 ↦ ?_
    have hnz : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ),
        ‖(1 : ℂ) - ζ ^ (u : ZMod p).val‖ ^ (a u) ≠ 0 := fun u _ ↦
      zpow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (pow_unit_ne_one_of_ne_one hζp hζ1 u).symm))
    have hlog1 := congrArg Real.log (hprod ζ hζp hζ1)
    rw [Real.log_prod hnz, Real.log_one] at hlog1; simpa [Real.log_zpow] using hlog1
  intro u; exact_mod_cast ha u

/-! ### 4. Complete Reidemeister Torsion Classification of Lens Spaces -/

/-- Two lens spaces `L(p, q₁)` and `L(p, q₂)` have equivalent Reidemeister torsions when there
exists a unit `u : (ZMod p)ˣ` (representing an automorphism of `π₁`) such that for every `p`-th
root of unity `ζ ≠ 1`, `τ(L(p, q₁); ζ ^ u) = ± ζ ^ k * τ(L(p, q₂); ζ)` for some `ε : ℤˣ` and
`k : ℤ`. -/
def HasEquivalentLensTorsion (p : ℕ) (q₁ q₂ : (ZMod p)ˣ) : Prop :=
  ∃ u : (ZMod p)ˣ, ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 →
    ∃ (ε : ℤˣ) (k : ℤ),
      lensReidemeisterTorsion p q₁ (ζ ^ (u : ZMod p).val) =
        (ε : ℂ) * ζ ^ k * lensReidemeisterTorsion p q₂ ζ

theorem hasEquivalentLensTorsion_def (p : ℕ) (q₁ q₂ : (ZMod p)ˣ) :
    HasEquivalentLensTorsion p q₁ q₂ ↔
      ∃ u : (ZMod p)ˣ, ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 →
        ∃ (ε : ℤˣ) (k : ℤ),
          lensReidemeisterTorsion p q₁ (ζ ^ (u : ZMod p).val) =
            (ε : ℂ) * ζ ^ k * lensReidemeisterTorsion p q₂ ζ :=
  Iff.rfl

private lemma norm_one_sub_neg_unit {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1)
    (y : (ZMod p)ˣ) :
    ‖(1 : ℂ) - ζ ^ ((-y : (ZMod p)ˣ) : ZMod p).val‖ = ‖(1 : ℂ) - ζ ^ (y : ZMod p).val‖ := by
  have hmod : (((-y : (ZMod p)ˣ) : ZMod p).val + (y : ZMod p).val) % p = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hmul : ζ ^ ((-y : (ZMod p)ˣ) : ZMod p).val * ζ ^ (y : ZMod p).val = 1 := by
    rw [← pow_add, zpow_mod_eq_of_pow_eq_one hζ, hmod, pow_zero]
  have hn : ‖ζ ^ (y : ZMod p).val‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (NeZero.ne p), one_pow]
  calc ‖(1 : ℂ) - ζ ^ ((-y : (ZMod p)ˣ) : ZMod p).val‖
      = ‖(1 : ℂ) - ζ ^ ((-y : (ZMod p)ˣ) : ZMod p).val‖ * ‖ζ ^ (y : ZMod p).val‖ := by
        rw [hn, mul_one]
    _ = ‖((1 : ℂ) - ζ ^ ((-y : (ZMod p)ˣ) : ZMod p).val) * ζ ^ (y : ZMod p).val‖ :=
        (norm_mul _ _).symm
    _ = ‖(1 : ℂ) - ζ ^ (y : ZMod p).val‖ := by rw [sub_mul, one_mul, hmul, norm_sub_rev]

private def unitPairInd {p : ℕ} (y x : (ZMod p)ˣ) : ℝ :=
  (if x = y then 1 else 0) + (if x = -y then 1 else 0)

private lemma unitPairInd_neg {p : ℕ} (y x : (ZMod p)ˣ) :
    unitPairInd y (-x) = unitPairInd y x := by
  simp only [unitPairInd, neg_eq_iff_eq_neg, neg_neg]; ring

private lemma unitPairInd_neg_left {p : ℕ} (y x : (ZMod p)ˣ) :
    unitPairInd (-y) x = unitPairInd y x := by simp only [unitPairInd, neg_neg]; ring

private lemma sum_unitPairInd {p : ℕ} [NeZero p] (y : (ZMod p)ˣ) :
    ∑ x : (ZMod p)ˣ, unitPairInd y x = 2 := by
  simp only [unitPairInd, Finset.sum_add_distrib, Finset.sum_ite_eq']; norm_num

private lemma sum_unitPairInd_mul_log {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1)
    (y : (ZMod p)ˣ) :
    ∑ x : (ZMod p)ˣ, unitPairInd y x * Real.log ‖(1 : ℂ) - ζ ^ (x : ZMod p).val‖ =
      2 * Real.log ‖(1 : ℂ) - ζ ^ (y : ZMod p).val‖ := by
  simp only [unitPairInd, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, norm_one_sub_neg_unit hζ y, two_mul]

private lemma eq_or_eq_neg_of_unitPairInd_pos {p : ℕ} {y x : (ZMod p)ˣ}
    (h : 0 < unitPairInd y x) : x = y ∨ x = -y := by
  by_contra hnot; push Not at hnot; simp [unitPairInd, hnot.1, hnot.2] at h

private lemma unitPairInd_self_ge_one {p : ℕ} (y : (ZMod p)ˣ) : 1 ≤ unitPairInd y y := by
  have : (0 : ℝ) ≤ if y = -y then 1 else 0 := by split_ifs <;> norm_num
  simp only [unitPairInd, ↓reduceIte]; linarith

private lemma unitPairInd_eq_of_eq_left {p : ℕ} {a b c d : (ZMod p)ˣ}
    (h : ∀ x : (ZMod p)ˣ, unitPairInd a x + unitPairInd b x = unitPairInd c x + unitPairInd d x)
    (hpos : 0 < unitPairInd a c) : (a = c ∨ a = -c) ∧ (b = d ∨ b = -d) := by
  have hac : a = c ∨ a = -c := by
    rcases eq_or_eq_neg_of_unitPairInd_pos hpos with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (by rw [h1, neg_neg])
  have hrem : ∀ x, unitPairInd b x = unitPairInd d x := fun x ↦ by
    have hx := h x
    rcases hac with rfl | rfl <;> (try rw [unitPairInd_neg_left] at hx) <;> linarith
  have hpos2 : 0 < unitPairInd b d := by
    rw [hrem d]; exact lt_of_lt_of_le zero_lt_one (unitPairInd_self_ge_one d)
  refine ⟨hac, ?_⟩
  rcases eq_or_eq_neg_of_unitPairInd_pos hpos2 with h2 | h2
  · exact Or.inl h2.symm
  · exact Or.inr (by rw [h2, neg_neg])

private lemma unitPairInd_add_eq_unitPairInd_add {p : ℕ} {u₁ u₂ v₁ v₂ : (ZMod p)ˣ}
    (h : ∀ x : (ZMod p)ˣ,
      unitPairInd u₁ x + unitPairInd u₂ x = unitPairInd v₁ x + unitPairInd v₂ x) :
    (u₁ = v₁ ∨ u₁ = -v₁) ∧ (u₂ = v₂ ∨ u₂ = -v₂) ∨
      (u₂ = v₁ ∨ u₂ = -v₁) ∧ (u₁ = v₂ ∨ u₁ = -v₂) := by
  have hv1_pos : 0 < unitPairInd u₁ v₁ ∨ 0 < unitPairInd u₂ v₁ := by
    have hge := h v₁; have h1 : 1 ≤ unitPairInd v₁ v₁ := unitPairInd_self_ge_one v₁
    have h2 : 0 ≤ unitPairInd v₂ v₁ := by simp only [unitPairInd]; positivity
    by_contra hnot; push Not at hnot; linarith
  rcases hv1_pos with hpos1 | hpos2
  · exact Or.inl (unitPairInd_eq_of_eq_left h hpos1)
  · exact Or.inr (unitPairInd_eq_of_eq_left (fun x ↦ by rw [add_comm]; exact h x) hpos2)

private lemma zpow_neg_one_sub_inv {ζ : ℂ} (hζ : ζ ≠ 0) :
    (ζ ^ (-1 : ℤ) - 1)⁻¹ = (-ζ) * (ζ - 1)⁻¹ := by
  rw [zpow_neg_one, show ζ⁻¹ - 1 = (-ζ⁻¹) * (ζ - 1) by field_simp [hζ]; ring,
    mul_inv, inv_neg, inv_inv]

private lemma zpow_neg_nat_sub_inv {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℕ) :
    (ζ ^ (-(r : ℤ)) - 1)⁻¹ = (-(ζ ^ (r : ℤ))) * (ζ ^ r - 1)⁻¹ := by
  rw [zpow_neg, zpow_natCast]; have hr : ζ ^ r ≠ 0 := pow_ne_zero r hζ
  rw [show (ζ ^ r)⁻¹ - 1 = (-(ζ ^ r)⁻¹) * (ζ ^ r - 1) by field_simp [hr]; ring,
    mul_inv, inv_neg, inv_inv]

private lemma pow_unit_mul_val {p : ℕ} {ζ : ℂ} (hζp : ζ ^ p = 1) (u v : (ZMod p)ˣ) :
    (ζ ^ (u : ZMod p).val) ^ (v : ZMod p).val = ζ ^ ((u * v : (ZMod p)ˣ) : ZMod p).val := by
  rw [← pow_mul, zpow_mod_eq_of_pow_eq_one hζp, ← ZMod.val_mul, ← Units.val_mul]

private lemma pow_neg_eq_zpow_neg {p : ℕ} [NeZero p] {ζ : ℂ} (hζp : ζ ^ p = 1)
    (n : ℕ) (x : (ZMod p)ˣ) (hx : ((-x : (ZMod p)ˣ) : ZMod p).val = n) :
    ζ ^ n = ζ ^ (-((x : ZMod p).val : ℤ)) := by
  have hmod : (n + (x : ZMod p).val) % p = 0 := by
    rw [← hx, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hmul : ζ ^ n * ζ ^ (x : ZMod p).val = 1 := by
    rw [← pow_add, zpow_mod_eq_of_pow_eq_one hζp, hmod, pow_zero]
  rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hmul

/-- **Reidemeister torsion classification of lens spaces**: for `p ≥ 2` and `q₁, q₂ : (ZMod p)ˣ`,
`L(p, q₁)` and `L(p, q₂)` have equivalent Reidemeister torsions if and only if
`q₁ = q₂ ∨ q₁ = -q₂ ∨ q₁ * q₂ = 1 ∨ q₁ * q₂ = -1`. -/
theorem lensSpace_reidemeisterTorsion_classify (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (q₁ q₂ : (ZMod p)ˣ) :
    HasEquivalentLensTorsion p q₁ q₂ ↔
      q₁ = q₂ ∨ q₁ = -q₂ ∨ q₁ * q₂ = 1 ∨ q₁ * q₂ = -1 := by
  have h1_val : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega)
  constructor
  · rintro ⟨u, hu⟩
    let u₁ : (ZMod p)ˣ := u; let u₂ : (ZMod p)ˣ := u * q₁⁻¹
    let v₁ : (ZMod p)ˣ := 1; let v₂ : (ZMod p)ˣ := q₂⁻¹
    have hnorm_eq : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ≠ 1 →
        ‖(1 : ℂ) - ζ ^ (u₁ : ZMod p).val‖ * ‖(1 : ℂ) - ζ ^ (u₂ : ZMod p).val‖ =
          ‖(1 : ℂ) - ζ ^ (v₁ : ZMod p).val‖ * ‖(1 : ℂ) - ζ ^ (v₂ : ZMod p).val‖ := by
      intro ζ hζp hζ1; obtain ⟨ε, k, hτ⟩ := hu ζ hζp hζ1
      have hnorm_rhs : ‖(ε : ℂ) * ζ ^ k * lensReidemeisterTorsion p q₂ ζ‖ =
          ‖lensReidemeisterTorsion p q₂ ζ‖ := by
        rw [norm_mul, norm_mul, (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp :
            ‖(ε : ℂ)‖ = 1),
          (by rw [norm_zpow, Complex.norm_eq_one_of_pow_eq_one hζp (NeZero.ne p), one_zpow] :
            ‖ζ ^ k‖ = 1), one_mul, one_mul]
      have hnorm_lhs : ‖lensReidemeisterTorsion p q₁ (ζ ^ (u : ZMod p).val)‖ =
          (‖(1 : ℂ) - ζ ^ (u₁ : ZMod p).val‖ * ‖(1 : ℂ) - ζ ^ (u₂ : ZMod p).val‖)⁻¹ := by
        simp only [lensReidemeisterTorsion_apply, pow_unit_mul_val hζp u q₁⁻¹]
        rw [norm_mul, norm_inv, norm_inv, norm_sub_rev (ζ ^ (u₁ : ZMod p).val) 1,
          norm_sub_rev (ζ ^ (u₂ : ZMod p).val) 1, mul_inv]
      have hnorm_q₂ : ‖lensReidemeisterTorsion p q₂ ζ‖ =
          (‖(1 : ℂ) - ζ ^ (v₁ : ZMod p).val‖ * ‖(1 : ℂ) - ζ ^ (v₂ : ZMod p).val‖)⁻¹ := by
        simp only [lensReidemeisterTorsion_apply, v₁, Units.val_one, h1_val, pow_one, v₂]
        rw [norm_mul, norm_inv, norm_inv, norm_sub_rev ζ 1,
          norm_sub_rev (ζ ^ (q₂⁻¹ : (ZMod p)ˣ).val.val) 1, mul_inv]
      have heq_inv := congrArg (‖·‖) hτ
      rw [hnorm_lhs, hnorm_rhs, hnorm_q₂] at heq_inv; exact inv_injective heq_inv
    let a : (ZMod p)ˣ → ℝ := fun x ↦
      unitPairInd u₁ x + unitPairInd u₂ x - unitPairInd v₁ x - unitPairInd v₂ x
    have ha0 : ∀ x : (ZMod p)ˣ, a x = 0 := by
      refine franzIndependence_cyclotomicUnits_lemma p hp a (fun x ↦ by simp [a, unitPairInd_neg])
        (by simp only [a, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_unitPairInd]; norm_num) ?_
      intro ζ hζp hζ1
      simp only [a, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_unitPairInd_mul_log hζp]
      have hnz : ∀ w : (ZMod p)ˣ, ‖(1 : ℂ) - ζ ^ (w : ZMod p).val‖ ≠ 0 := fun w ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (pow_unit_ne_one_of_ne_one hζp hζ1 w).symm)
      have hlog_eq := congrArg Real.log (hnorm_eq ζ hζp hζ1)
      rw [Real.log_mul (hnz u₁) (hnz u₂), Real.log_mul (hnz v₁) (hnz v₂)] at hlog_eq; linarith
    have hind_eq : ∀ x : (ZMod p)ˣ,
        unitPairInd u₁ x + unitPairInd u₂ x = unitPairInd v₁ x + unitPairInd v₂ x := fun x ↦ by
      have hx := ha0 x; dsimp only [a] at hx; linarith
    rcases unitPairInd_add_eq_unitPairInd_add hind_eq with ⟨h1 | h1, h2 | h2⟩ | ⟨h1, h2⟩
    · left; rw [show u₂ = u₁ * q₁⁻¹ from rfl, h1, show v₁ = 1 from rfl, one_mul] at h2
      exact inv_injective h2
    · right; left; rw [show u₂ = u₁ * q₁⁻¹ from rfl, h1, show v₁ = 1 from rfl, one_mul,
        show v₂ = q₂⁻¹ from rfl, ← inv_neg] at h2; exact inv_injective h2
    · right; left; rw [show u₂ = u₁ * q₁⁻¹ from rfl, h1, show v₁ = 1 from rfl, neg_one_mul,
        show v₂ = q₂⁻¹ from rfl, ← inv_neg] at h2; exact neg_eq_iff_eq_neg.mp (inv_injective h2)
    · left; rw [show u₂ = u₁ * q₁⁻¹ from rfl, h1, show v₁ = 1 from rfl, neg_one_mul,
        show v₂ = q₂⁻¹ from rfl, neg_inj] at h2; exact inv_injective h2
    · have hq : q₂⁻¹ * q₁⁻¹ = 1 ∨ q₂⁻¹ * q₁⁻¹ = -1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; rw [show v₂ = q₂⁻¹ from rfl] at h2; rw [← h2]; exact h1
        · right; rw [show v₂ = q₂⁻¹ from rfl] at h2
          rw [neg_eq_iff_eq_neg.mp h2.symm, neg_mul, show u₁ * q₁⁻¹ = 1 from h1]
        · right; rw [show v₂ = q₂⁻¹ from rfl] at h2; rw [← h2]; exact h1
        · left; rw [show v₂ = q₂⁻¹ from rfl] at h2
          rw [neg_eq_iff_eq_neg.mp h2.symm, neg_mul, show u₁ * q₁⁻¹ = -1 from h1, neg_neg]
      rcases hq with hq | hq
      · right; right; left; rw [show q₁ * q₂ = (q₂⁻¹ * q₁⁻¹)⁻¹ by group, hq, inv_one]
      · right; right; right; rw [show q₁ * q₂ = (q₂⁻¹ * q₁⁻¹)⁻¹ by group, hq, inv_neg, inv_one]
  · rintro (rfl | rfl | hmul1 | hmul_neg1)
    · refine ⟨1, fun ζ _ _ ↦ ⟨1, 0, ?_⟩⟩
      simp only [lensReidemeisterTorsion_apply, Units.val_one, h1_val, pow_one, Int.cast_one,
        zpow_zero, mul_one, one_mul]
    · refine ⟨1, fun ζ hζp _ ↦ ⟨-1, ((q₂⁻¹ : (ZMod p)ˣ).val.val : ℤ), ?_⟩⟩
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (NeZero.ne p)] at hζp; exact zero_ne_one hζp
      simp only [lensReidemeisterTorsion_apply, Units.val_one, h1_val, pow_one, Units.val_neg,
        Int.cast_neg, Int.cast_one]
      rw [pow_neg_eq_zpow_neg hζp _ (q₂⁻¹) (by rw [inv_neg]), zpow_neg_nat_sub_inv hζ0]; ring
    · have hq1 : q₁ = q₂⁻¹ := eq_inv_of_mul_eq_one_left hmul1
      refine ⟨q₂⁻¹, fun ζ hζp _ ↦ ⟨1, 0, ?_⟩⟩
      simp only [lensReidemeisterTorsion_apply, Units.val_one, Int.cast_one, zpow_zero, mul_one,
        one_mul]
      rw [pow_unit_mul_val hζp q₂⁻¹ q₁⁻¹, show q₂⁻¹ * q₁⁻¹ = 1 by rw [hq1, inv_inv, inv_mul_cancel],
        Units.val_one, h1_val, pow_one, mul_comm]
    · have hq1 : q₁ = -(q₂⁻¹) := by
        rw [show q₁ = (q₁ * q₂) * q₂⁻¹ by group, hmul_neg1, neg_one_mul]
      refine ⟨q₂⁻¹, fun ζ hζp _ ↦ ⟨-1, 1, ?_⟩⟩
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (NeZero.ne p)] at hζp; exact zero_ne_one hζp
      simp only [lensReidemeisterTorsion_apply, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, zpow_one]
      rw [pow_unit_mul_val hζp q₂⁻¹ q₁⁻¹,
        show q₂⁻¹ * q₁⁻¹ =
          -1 by rw [hq1, inv_neg, mul_neg, inv_inv, mul_comm q₂⁻¹ q₂, mul_inv_cancel]]
      have hpow_neg1 : ζ ^ ((-1 : (ZMod p)ˣ) : ZMod p).val = ζ ^ (-1 : ℤ) := by
        simpa [Units.val_one, h1_val] using pow_neg_eq_zpow_neg hζp _ 1 rfl
      rw [hpow_neg1, zpow_neg_one_sub_inv hζ0]; ring

/-- **Crown-jewel witness**: `L(7, 1)` and `L(7, 2)` are homotopy equivalent (isometric linking
forms) yet are not homeomorphic (have inequivalent Reidemeister torsions). -/
theorem lens71_homotopyEquiv_not_homeomorph_lens72 :
    HasIsometricLensLinkingForm 7 1 (ZMod.unitOfCoprime 2 (by decide)) ∧
      ¬ HasEquivalentLensTorsion 7 1 (ZMod.unitOfCoprime 2 (by decide)) := by
  refine ⟨hasIsometricLensLinkingForm_seven_one_two, ?_⟩
  rw [lensSpace_reidemeisterTorsion_classify 7 (by decide)]; decide

end LowDimTopology.FennVerlindeLens

end

end
