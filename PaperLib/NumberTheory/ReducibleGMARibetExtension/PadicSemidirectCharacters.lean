/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.TeichmullerQBracket
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# Continuous $p$-adic Power Characters and Legendre Semidirect Profinite Groups

Continuous multiplicative homomorphisms `padicUnitPow : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ`
built from `PadicInt.padicQPow` and `PadicInt.padicQBracket`, congruence modulo `p ^ m`,
Legendre-character automorphisms `legendrePadicMulAut : (ZMod ℓ)ˣ →* MulAut (Multiplicative ℤ_[p])`,
and the associated profinite topological semidirect product group `PadicLegendreSemidirect p ℓ`.

## Main declarations

* `GaloisDeformation.padicUnitPow`, `GaloisDeformation.padicUnitPow_apply`,
  `GaloisDeformation.padicUnitPow_one`, `GaloisDeformation.padicUnitPow_ofAdd_one`,
  `GaloisDeformation.padicUnitPow_sub_one_mem_span_pow`,
  `GaloisDeformation.padicUnitPow_mod_eq_of_toZModPow_eq`.
* `GaloisDeformation.legendrePadicMulAut`, `GaloisDeformation.legendrePadicMulAut_apply`.
* `GaloisDeformation.PadicLegendreSemidirect`,
  `GaloisDeformation.padicLegendreSemidirectHomeoProd`,
  `GaloisDeformation.padicLegendreSemidirectMulEquiv`.
-/

public section

namespace GaloisDeformation

/-! ### 1. Continuous $p$-adic power characters on `Multiplicative ℤ_[p]` -/

section PadicUnitPow

/-- Continuous group character `Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ` sending `ofAdd x ↦ u ^ x` for any
`u : ℤ_[p]` with `‖(u : ℚ_[p]) - 1‖ < 1`, constructed from `PadicInt.padicQPow`. -/
noncomputable def padicUnitPow (p : ℕ) [Fact p.Prime] (u : ℤ_[p])
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) : Multiplicative ℤ_[p] →ₜ* ℤ_[p]ˣ where
  toFun x := PadicInt.mkUnits (PadicInt.norm_padicQPow_eq_one hu x.toAdd)
  map_one' := Units.ext <| PadicInt.ext <| by
    rw [PadicInt.mkUnits_eq, toAdd_one, PadicInt.padicQPow_zero, Units.val_one, PadicInt.coe_one]
  map_mul' x y := Units.ext <| PadicInt.ext <| by
    simp only [Units.val_mul, PadicInt.coe_mul, PadicInt.mkUnits_eq, toAdd_mul,
      PadicInt.padicQPow_add]
  continuous_toFun := by
    rw [Units.continuous_iff]
    constructor
    · refine PadicInt.isEmbedding_coe_ringHom.continuous_iff.mpr ?_
      change Continuous (fun x : Multiplicative ℤ_[p] ↦
        PadicInt.padicQPow p (u : ℚ_[p]) hu x.toAdd)
      exact (PadicInt.padicQPow p (u : ℚ_[p]) hu).continuous
    · refine PadicInt.isEmbedding_coe_ringHom.continuous_iff.mpr ?_
      have hfn : (PadicInt.Coe.ringHom ∘ fun x : Multiplicative ℤ_[p] ↦
          (((PadicInt.mkUnits (PadicInt.norm_padicQPow_eq_one hu x.toAdd))⁻¹ : ℤ_[p]ˣ) :
            ℤ_[p])) =
          fun x ↦ PadicInt.padicQPow p (u : ℚ_[p]) hu (-x.toAdd) := by
        funext x
        rw [Function.comp_apply, PadicInt.Coe.ringHom_apply, PadicInt.padicQPow_neg]
        have h1 : (((PadicInt.mkUnits (PadicInt.norm_padicQPow_eq_one hu x.toAdd) : ℤ_[p]) :
              ℚ_[p])) *
            ((((PadicInt.mkUnits (PadicInt.norm_padicQPow_eq_one hu x.toAdd))⁻¹ : ℤ_[p]ˣ) :
              ℤ_[p]) : ℚ_[p]) = 1 := by
          rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PadicInt.coe_one]
        rw [PadicInt.mkUnits_eq] at h1
        exact eq_inv_of_mul_eq_one_right h1
      rw [hfn]
      exact (PadicInt.padicQPow p (u : ℚ_[p]) hu).continuous.comp
        (continuous_neg.comp continuous_toAdd)

@[simp, grind =]
theorem padicUnitPow_apply (p : ℕ) [Fact p.Prime] (u : ℤ_[p])
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) (x : Multiplicative ℤ_[p]) :
    ((padicUnitPow p u hu x : ℤ_[p]) : ℚ_[p]) = PadicInt.padicQPow p (u : ℚ_[p]) hu x.toAdd :=
  PadicInt.mkUnits_eq (PadicInt.norm_padicQPow_eq_one hu x.toAdd)

/-- `padicUnitPow` maps `1` to `1`. -/
theorem padicUnitPow_one (p : ℕ) [Fact p.Prime] (u : ℤ_[p])
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) :
    padicUnitPow p u hu 1 = 1 :=
  map_one _

@[simp, grind =]
theorem padicUnitPow_ofAdd_one (p : ℕ) [Fact p.Prime] (u : ℤ_[p])
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) :
    (padicUnitPow p u hu (Multiplicative.ofAdd 1) : ℤ_[p]) = u :=
  PadicInt.ext <| by rw [padicUnitPow_apply, toAdd_ofAdd, PadicInt.padicQPow_one_right]

/-- Telescoping divisibility: if `u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ k}`, then
`u ^ x - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ k}` for every `x : Multiplicative ℤ_[p]`. -/
theorem padicUnitPow_sub_one_mem_span_pow (p : ℕ) [Fact p.Prime] {u : ℤ_[p]}
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) {k : ℕ} (huk : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ k})
    (x : Multiplicative ℤ_[p]) :
    (padicUnitPow p u hu x : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  let qBr : ℤ_[p] := Padic.lift (PadicInt.padicQBracket p (u : ℚ_[p]) hu x.toAdd)
    (PadicInt.norm_padicQBracket_le_one hu x.toAdd)
  have htel : (padicUnitPow p u hu x : ℤ_[p]) - 1 = (u - 1) * qBr := PadicInt.ext <| by
    have hq := PadicInt.one_sub_mul_padicQBracket (p := p) (u : ℚ_[p]) hu x.toAdd
    rw [← padicUnitPow_apply p u hu x] at hq
    change (1 - (u : ℚ_[p])) * (qBr : ℚ_[p]) =
      1 - ((padicUnitPow p u hu x : ℤ_[p]) : ℚ_[p]) at hq
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_one]
    linear_combination hq
  rw [htel]
  exact Ideal.mul_mem_right qBr _ huk

private lemma pow_prime_pow_sub_one_dvd (p : ℕ) [hp : Fact p.Prime] :
    ∀ (n : ℕ) (r : ℤ_[p]), (p : ℤ_[p]) ^ (n + 1) ∣ (1 + (p : ℤ_[p]) * r) ^ (p ^ n) - 1
  | 0, r => by simp [dvd_mul_right]
  | n + 1, r => by
    obtain ⟨s, hs⟩ := pow_prime_pow_sub_one_dvd p n r
    have hw : (1 + (p : ℤ_[p]) * r) ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ (n + 1) * s := by
      linear_combination hs
    rw [Nat.pow_succ p n, pow_mul, hw, add_comm 1 ((p : ℤ_[p]) ^ (n + 1) * s), add_pow,
      Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_pow,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rcases eq_or_ne k (p - 1) with rfl | hk_lt
    · have hp_ge : 1 ≤ p := hp.out.one_le
      have hp2 : 2 ≤ p := hp.out.two_le
      have hpow : (p - 1) + 1 = p := Nat.sub_add_cancel hp_ge
      rw [hpow, mul_pow, ← pow_mul]
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) ?_) _) _
      nlinarith
    · have hk_lt' : k + 1 < p :=
        lt_of_le_of_ne (Finset.mem_range.mp hk) (fun h ↦ hk_lt (by omega))
      have hdvd_choose : (p : ℤ_[p]) ∣ (p.choose (k + 1) : ℤ_[p]) := by
        obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k) hk_lt'
        exact ⟨(c : ℤ_[p]), by rw [hc, Nat.cast_mul]⟩
      have hdvd_pow : (p : ℤ_[p]) ^ (n + 1) ∣ ((p : ℤ_[p]) ^ (n + 1) * s) ^ (k + 1) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))) _
      rw [mul_comm _ (p.choose (k + 1) : ℤ_[p]), pow_succ']
      exact mul_dvd_mul hdvd_choose hdvd_pow

/-- Continuity modulo `p ^ m` on `ℤ_[p]ˣ`: if `p ∣ u - 1` and `x ≡ y [mod p ^ m]`, then
`unitsToZModPow m (padicUnitPow p u hu (ofAdd x))` equals
`unitsToZModPow m (padicUnitPow p u hu (ofAdd y))`. -/
theorem padicUnitPow_mod_eq_of_toZModPow_eq (p : ℕ) [Fact p.Prime] {u : ℤ_[p]}
    (hu : ‖(u : ℚ_[p]) - 1‖ < 1) (hu1 : (p : ℤ_[p]) ∣ u - 1) (m : ℕ) {x y : ℤ_[p]}
    (hxy : PadicInt.toZModPow m x = PadicInt.toZModPow m y) :
    PadicInt.unitsToZModPow m (padicUnitPow p u hu (Multiplicative.ofAdd x)) =
      PadicInt.unitsToZModPow m (padicUnitPow p u hu (Multiplicative.ofAdd y)) := by
  rw [PadicInt.toZModPow_eq_iff_dvd_sub] at hxy
  obtain ⟨z, hz⟩ := hxy
  have hy : y = x + (p : ℤ_[p]) ^ m * z := by linear_combination hz
  have hstep : (padicUnitPow p u hu (Multiplicative.ofAdd z) : ℤ_[p]) - 1 ∈
      Ideal.span {(p : ℤ_[p]) ^ 1} :=
    padicUnitPow_sub_one_mem_span_pow p hu (by
      rw [pow_one, Ideal.mem_span_singleton]; exact hu1) (Multiplicative.ofAdd z)
  rw [pow_one, Ideal.mem_span_singleton] at hstep
  obtain ⟨r, hr⟩ := hstep
  have hz_eq : (padicUnitPow p u hu (Multiplicative.ofAdd z) : ℤ_[p]) = 1 + (p : ℤ_[p]) * r := by
    linear_combination hr
  have hdvd : (p : ℤ_[p]) ^ m ∣
      (padicUnitPow p u hu (Multiplicative.ofAdd z) : ℤ_[p]) ^ (p ^ m) - 1 := by
    rw [hz_eq]
    exact (pow_dvd_pow (p : ℤ_[p]) (Nat.le_succ m)).trans (pow_prime_pow_sub_one_dvd p m r)
  have h1 : PadicInt.unitsToZModPow m
      (padicUnitPow p u hu (Multiplicative.ofAdd z) ^ (p ^ m)) = 1 := by
    apply Units.ext
    rw [PadicInt.coe_unitsToZModPow_apply, Units.val_one, ← sub_eq_zero, ← map_one
      (PadicInt.toZModPow m), ← map_sub, PadicInt.toZModPow_eq_zero_iff_dvd]
    simpa [Units.val_pow_eq_pow_val] using hdvd
  have hmul : Multiplicative.ofAdd y =
      Multiplicative.ofAdd x * (Multiplicative.ofAdd z) ^ (p ^ m) := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
    rw [hy, mul_comm ((p : ℤ_[p]) ^ m) z]; simp [mul_comm]
  rw [hmul, map_mul, map_pow, map_mul, h1, mul_one]

end PadicUnitPow

/-! ### 2. Legendre-character automorphisms and profinite semidirect product groups -/

section LegendreSemidirect

/-- Group homomorphism `(ZMod ℓ)ˣ →* MulAut (Multiplicative ℤ_[p])` acting via the quadratic
Legendre symbol `a ↦ (x ↦ x ^ legendreSym ℓ ((a : ZMod ℓ).val : ℤ))`. -/
@[expose] noncomputable def legendrePadicMulAut (p ℓ : ℕ) [Fact p.Prime] [hℓp : Fact ℓ.Prime] :
    (ZMod ℓ)ˣ →* MulAut (Multiplicative ℤ_[p]) where
  toFun a :=
    { toFun := fun x ↦ x ^ legendreSym ℓ ((a : ZMod ℓ).val : ℤ)
      invFun := fun x ↦ x ^ legendreSym ℓ ((a : ZMod ℓ).val : ℤ)
      left_inv := fun x ↦ by
        have ha : (((a : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact a.ne_zero
        dsimp only; rw [← _root_.zpow_mul, ← sq, legendreSym.sq_one ℓ ha, zpow_one]
      right_inv := fun x ↦ by
        have ha : (((a : ZMod ℓ).val : ℤ) : ZMod ℓ) ≠ 0 := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact a.ne_zero
        dsimp only; rw [← _root_.zpow_mul, ← sq, legendreSym.sq_one ℓ ha, zpow_one]
      map_mul' := fun x y ↦ mul_zpow x y _ }
  map_one' := by
    apply MulEquiv.ext; intro x
    have h1 : (((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) = 1 := by
      rw [Units.val_one, @ZMod.val_one ℓ ⟨hℓp.out.one_lt⟩, Nat.cast_one]
    change x ^ legendreSym ℓ (((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) = x
    rw [h1, legendreSym.at_one, zpow_one]
  map_mul' a b := by
    apply MulEquiv.ext; intro x
    change x ^ legendreSym ℓ (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) =
      (x ^ legendreSym ℓ ((b : ZMod ℓ).val : ℤ)) ^ legendreSym ℓ ((a : ZMod ℓ).val : ℤ)
    rw [legendreSym.mod ℓ (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ),
      (ZMod.intCast_eq_intCast_iff' (((a * b : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ)
        (((a : ZMod ℓ).val : ℤ) * ((b : ZMod ℓ).val : ℤ)) ℓ).mp (by simp),
      ← legendreSym.mod, legendreSym.mul, mul_comm (legendreSym ℓ _), _root_.zpow_mul]

@[simp, grind =]
theorem legendrePadicMulAut_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (a : (ZMod ℓ)ˣ) (x : Multiplicative ℤ_[p]) :
    legendrePadicMulAut p ℓ a x = x ^ legendreSym ℓ ((a : ZMod ℓ).val : ℤ) := rfl

/-- Profinite semidirect product `Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ`
equipped with the product profinite topology. -/
@[ext]
structure PadicLegendreSemidirect (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] where
  /-- Underlying semidirect product element. -/
  toSemidirect : Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ

/-- Group structure on `PadicLegendreSemidirect p ℓ` transferred from `toSemidirect`. -/
noncomputable instance instGroupPadicLegendreSemidirect (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] : Group (PadicLegendreSemidirect p ℓ) where
  mul a b := ⟨a.toSemidirect * b.toSemidirect⟩
  one := ⟨1⟩
  inv a := ⟨a.toSemidirect⁻¹⟩
  mul_assoc a b c := PadicLegendreSemidirect.ext
    (mul_assoc a.toSemidirect b.toSemidirect c.toSemidirect)
  one_mul a := PadicLegendreSemidirect.ext (one_mul a.toSemidirect)
  mul_one a := PadicLegendreSemidirect.ext (mul_one a.toSemidirect)
  inv_mul_cancel a := PadicLegendreSemidirect.ext (inv_mul_cancel a.toSemidirect)

@[simp]
theorem padicLegendreSemidirect_mul_toSemidirect {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (a b : PadicLegendreSemidirect p ℓ) :
    (a * b).toSemidirect = a.toSemidirect * b.toSemidirect := rfl

@[simp]
theorem padicLegendreSemidirect_one_toSemidirect {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] :
    (1 : PadicLegendreSemidirect p ℓ).toSemidirect = 1 := rfl

@[simp]
theorem padicLegendreSemidirect_inv_toSemidirect {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (a : PadicLegendreSemidirect p ℓ) :
    (a⁻¹).toSemidirect = a.toSemidirect⁻¹ := rfl

/-- Product topology on `PadicLegendreSemidirect p ℓ` induced from `ℤ_[p] × (ZMod ℓ)ˣ`. -/
noncomputable instance instTopologicalSpacePadicLegendreSemidirect (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] : TopologicalSpace (PadicLegendreSemidirect p ℓ) :=
  TopologicalSpace.induced (fun g ↦ (g.toSemidirect.left, g.toSemidirect.right)) inferInstance

/-- Homeomorphism identifying `PadicLegendreSemidirect p ℓ` with the product
`Multiplicative ℤ_[p] × (ZMod ℓ)ˣ`. -/
@[expose] noncomputable def padicLegendreSemidirectHomeoProd (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] :
    PadicLegendreSemidirect p ℓ ≃ₜ Multiplicative ℤ_[p] × (ZMod ℓ)ˣ where
  toFun g := (g.toSemidirect.left, g.toSemidirect.right)
  invFun q := ⟨⟨q.1, q.2⟩⟩
  left_inv g := by cases g; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
theorem padicLegendreSemidirectHomeoProd_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (g : PadicLegendreSemidirect p ℓ) :
    padicLegendreSemidirectHomeoProd p ℓ g = (g.toSemidirect.left, g.toSemidirect.right) := rfl

@[simp, grind =]
theorem padicLegendreSemidirectHomeoProd_symm_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (q : Multiplicative ℤ_[p] × (ZMod ℓ)ˣ) :
    (padicLegendreSemidirectHomeoProd p ℓ).symm q = ⟨⟨q.1, q.2⟩⟩ := rfl

/-- Group isomorphism identifying `PadicLegendreSemidirect p ℓ` with
`Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ`. -/
@[expose] noncomputable def padicLegendreSemidirectMulEquiv (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] :
    PadicLegendreSemidirect p ℓ ≃*
      Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ where
  toFun g := g.toSemidirect
  invFun x := ⟨x⟩
  left_inv g := by cases g; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem padicLegendreSemidirectMulEquiv_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (g : PadicLegendreSemidirect p ℓ) :
    padicLegendreSemidirectMulEquiv p ℓ g = g.toSemidirect := rfl

@[simp, grind =]
theorem padicLegendreSemidirectMulEquiv_symm_apply (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (x : Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ) :
    (padicLegendreSemidirectMulEquiv p ℓ).symm x = ⟨x⟩ := rfl

/-- Compactness of `PadicLegendreSemidirect p ℓ` transferred from `ℤ_[p] × (ZMod ℓ)ˣ`. -/
instance instCompactSpacePadicLegendreSemidirect (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    CompactSpace (PadicLegendreSemidirect p ℓ) :=
  (padicLegendreSemidirectHomeoProd p ℓ).symm.compactSpace

/-- Hausdorffness of `PadicLegendreSemidirect p ℓ` transferred from `ℤ_[p] × (ZMod ℓ)ˣ`. -/
instance instT2SpacePadicLegendreSemidirect (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] :
    T2Space (PadicLegendreSemidirect p ℓ) :=
  (padicLegendreSemidirectHomeoProd p ℓ).isEmbedding.t2Space

/-- Total disconnectedness of `PadicLegendreSemidirect p ℓ` from `ℤ_[p] × (ZMod ℓ)ˣ`. -/
instance instTotallyDisconnectedSpacePadicLegendreSemidirect (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] :
    TotallyDisconnectedSpace (PadicLegendreSemidirect p ℓ) :=
  (padicLegendreSemidirectHomeoProd p ℓ).symm.totallyDisconnectedSpace

private lemma continuous_legendre_zsmul_comp {X : Type*} [TopologicalSpace X] (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] {f : X → (ZMod ℓ)ˣ} {g : X → ℤ_[p]}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ legendreSym ℓ ((f x : ZMod ℓ).val : ℤ) • g x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hnhds : f ⁻¹' {f x₀} ∈ nhds x₀ := ((isOpen_discrete {f x₀}).preimage hf).mem_nhds rfl
  refine (((continuous_zsmul (legendreSym ℓ ((f x₀ : ZMod ℓ).val : ℤ))).continuousAt).comp
    hg.continuousAt).congr ?_
  filter_upwards [hnhds] with x hx
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
  rw [hx]

/-- Topological group structure on `PadicLegendreSemidirect p ℓ`. -/
instance instIsTopologicalGroupPadicLegendreSemidirect (p ℓ : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] :
    IsTopologicalGroup (PadicLegendreSemidirect p ℓ) where
  continuous_mul := by
    have hL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g.toSemidirect.left) :=
      continuous_fst.comp (padicLegendreSemidirectHomeoProd p ℓ).continuous
    have hR : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g.toSemidirect.right) :=
      continuous_snd.comp (padicLegendreSemidirectHomeoProd p ℓ).continuous
    have h_act : Continuous (fun q : PadicLegendreSemidirect p ℓ × PadicLegendreSemidirect p ℓ ↦
        legendreSym ℓ ((q.1.toSemidirect.right : ZMod ℓ).val : ℤ) • q.2.toSemidirect.left.toAdd) :=
      continuous_legendre_zsmul_comp p ℓ (hR.comp continuous_fst)
        (continuous_toAdd.comp (hL.comp continuous_snd))
    have h_left_add :
        Continuous (fun q : PadicLegendreSemidirect p ℓ × PadicLegendreSemidirect p ℓ ↦
          q.1.toSemidirect.left.toAdd +
            legendreSym ℓ ((q.1.toSemidirect.right : ZMod ℓ).val : ℤ) •
              q.2.toSemidirect.left.toAdd) :=
      (continuous_toAdd.comp (hL.comp continuous_fst)).add h_act
    have h_left : Continuous (fun q : PadicLegendreSemidirect p ℓ × PadicLegendreSemidirect p ℓ ↦
        (q.1 * q.2).toSemidirect.left) := by
      have heq : (fun q : PadicLegendreSemidirect p ℓ × PadicLegendreSemidirect p ℓ ↦
          (q.1 * q.2).toSemidirect.left) = fun q ↦ Multiplicative.ofAdd
            (q.1.toSemidirect.left.toAdd +
              legendreSym ℓ ((q.1.toSemidirect.right : ZMod ℓ).val : ℤ) •
                q.2.toSemidirect.left.toAdd) := funext fun q ↦ by
        apply Multiplicative.toAdd.injective
        change (q.1.toSemidirect * q.2.toSemidirect).left.toAdd = _
        rw [SemidirectProduct.mul_left, legendrePadicMulAut_apply, toAdd_mul, toAdd_zpow,
          toAdd_ofAdd]
      rw [heq]; exact continuous_ofAdd.comp h_left_add
    have h_right : Continuous (fun q : PadicLegendreSemidirect p ℓ × PadicLegendreSemidirect p ℓ ↦
        (q.1 * q.2).toSemidirect.right) :=
      (continuous_of_discreteTopology (f := fun a : (ZMod ℓ)ˣ × (ZMod ℓ)ˣ ↦ a.1 * a.2)).comp
        ((hR.comp continuous_fst).prodMk (hR.comp continuous_snd))
    exact (padicLegendreSemidirectHomeoProd p ℓ).continuous_invFun.comp (h_left.prodMk h_right)
  continuous_inv := by
    have hL : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g.toSemidirect.left) :=
      continuous_fst.comp (padicLegendreSemidirectHomeoProd p ℓ).continuous
    have hR : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g.toSemidirect.right) :=
      continuous_snd.comp (padicLegendreSemidirectHomeoProd p ℓ).continuous
    have hR_inv : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g.toSemidirect.right⁻¹) :=
      (continuous_of_discreteTopology (f := fun a : (ZMod ℓ)ˣ ↦ a⁻¹)).comp hR
    have h_act : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦
        legendreSym ℓ ((↑(g.toSemidirect.right⁻¹) : ZMod ℓ).val : ℤ) •
          (-g.toSemidirect.left.toAdd)) :=
      continuous_legendre_zsmul_comp p ℓ hR_inv (continuous_toAdd.comp hL).neg
    have h_left : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g⁻¹.toSemidirect.left) := by
      have heq : (fun g : PadicLegendreSemidirect p ℓ ↦ g⁻¹.toSemidirect.left) = fun g ↦
          Multiplicative.ofAdd
            (legendreSym ℓ (((g.toSemidirect.right⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℤ) •
              (-g.toSemidirect.left.toAdd)) := funext fun g ↦ by
        apply Multiplicative.toAdd.injective
        change (g.toSemidirect⁻¹).left.toAdd = _
        rw [SemidirectProduct.inv_left, legendrePadicMulAut_apply, toAdd_zpow, toAdd_inv,
          toAdd_ofAdd]
      rw [heq]; exact continuous_ofAdd.comp h_act
    have h_right : Continuous (fun g : PadicLegendreSemidirect p ℓ ↦ g⁻¹.toSemidirect.right) := by
      have heq : (fun g : PadicLegendreSemidirect p ℓ ↦ g⁻¹.toSemidirect.right) = fun g ↦
          g.toSemidirect.right⁻¹ := funext fun g ↦ SemidirectProduct.inv_right _
      rw [heq]; exact hR_inv
    exact (padicLegendreSemidirectHomeoProd p ℓ).continuous_invFun.comp (h_left.prodMk h_right)

end LegendreSemidirect

end GaloisDeformation
