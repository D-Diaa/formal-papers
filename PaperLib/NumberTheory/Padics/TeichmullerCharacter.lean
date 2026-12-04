/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import PaperLib.NumberTheory.Padics.MoritaProduct
public import TauCeti.NumberTheory.Padics.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Teichmüller Dirichlet Character and Principal-Unit Diamond Bracket in `ℂ_p`

For a prime `p`, let `q = p` if `p ≠ 2` and `q = 4` if `p = 2`
(`PadicComplex.teichmullerConductor`). This module constructs the canonical `ℂ_[p]`-valued
`ω : DirichletCharacter ℂ_[p] q` (`PadicComplex.teichmullerDirichletChar`), the convergence radius
`q p^(-1/(p-1))` (`PadicComplex.padicPowerRadius`), and the principal-unit projection
`⟨a⟩ = a / ω(a) ∈ 1 + qℤ_p` (`PadicComplex.diamondBracket`).

## Main declarations

* `PadicComplex.teichmullerConductor`: `q = 4` for `p = 2` and `q = p` for odd `p`.
* `PadicComplex.padicPowerRadius`: the convergence radius `q p^(-1/(p-1)) > 1`.
* `PadicComplex.teichmullerDirichletChar`: the odd Teichmüller Dirichlet character of modulus `q`
  with values in `ℂ_[p]`.
* `PadicComplex.diamondBracket`: the projection `⟨a⟩ = a / ω(a)` for `p ∤ a`, satisfying
  `‖⟨a⟩ - 1‖ ≤ q⁻¹` and `⟨-a⟩ = ⟨a⟩`.

## Source correspondence

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997,
  Chapter 5 (Teichmüller character `ω` and principal-unit projection `⟨a⟩`).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, GTM 58, Springer, 1984,
  Chapter II.
-/

public section

namespace PadicComplex

variable {p : ℕ}

/-- Canonical ring embedding `ℤ_[p] →+* ℂ_[p]`. -/
private noncomputable def padicIntToComplex (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

private theorem padicIntToComplex_apply [Fact p.Prime] (x : ℤ_[p]) :
    padicIntToComplex p x = ((x : ℚ_[p]) : ℂ_[p]) := rfl

private theorem norm_padicIntToComplex [Fact p.Prime] (x : ℤ_[p]) :
    ‖padicIntToComplex p x‖ = ‖x‖ := by
  rw [padicIntToComplex_apply, PadicComplex.norm_extends', PadicInt.norm_def]

private theorem norm_eq_one_of_pow_eq_one {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : n ≠ 0)
    (hpow : r ^ n = 1) : r = 1 := by
  have h1 : r ^ n = (1 : ℝ) ^ n := by rw [hpow, one_pow]
  exact (pow_left_inj₀ hr zero_le_one hn).mp h1

/-! ### 1. Conductor `q` and Convergence Radius `q p^(-1/(p-1))` -/

/-- The Teichmüller conductor `q`: `q = 4` if `p = 2`, and `q = p` otherwise. -/
@[expose] def teichmullerConductor (p : ℕ) : ℕ :=
  if p = 2 then 4 else p

/-- Unfolding lemma for `PadicComplex.teichmullerConductor`. -/
theorem teichmullerConductor_def (p : ℕ) :
    teichmullerConductor p = if p = 2 then 4 else p := by rfl

@[simp]
theorem teichmullerConductor_two : teichmullerConductor 2 = 4 := by rfl

@[simp]
theorem teichmullerConductor_of_ne_two (hp2 : p ≠ 2) : teichmullerConductor p = p := by
  simp [teichmullerConductor_def, hp2]

theorem teichmullerConductor_pos [hp : Fact p.Prime] : 0 < teichmullerConductor p := by
  rw [teichmullerConductor_def]
  split_ifs
  · decide
  · exact hp.out.pos

theorem teichmullerConductor_ne_zero [Fact p.Prime] : teichmullerConductor p ≠ 0 :=
  (teichmullerConductor_pos (p := p)).ne'

instance instNeZeroTeichmullerConductor [Fact p.Prime] : NeZero (teichmullerConductor p) :=
  ⟨teichmullerConductor_ne_zero⟩

theorem dvd_teichmullerConductor [Fact p.Prime] : p ∣ teichmullerConductor p := by
  rw [teichmullerConductor_def]
  split_ifs with h
  · subst h; decide
  · exact dvd_refl p

theorem norm_teichmullerConductor [hp : Fact p.Prime] :
    ‖(teichmullerConductor p : ℂ_[p])‖ = (teichmullerConductor p : ℝ)⁻¹ := by
  rw [teichmullerConductor_def]
  split_ifs with h
  · subst h
    have h4 : ((4 : ℕ) : ℂ_[2]) = ((2 : ℕ) : ℂ_[2]) ^ 2 := by norm_num
    rw [h4, norm_pow, PadicComplex.norm_p]
    norm_num
  · exact PadicComplex.norm_p p

/-- The convergence radius `q p^(-1/(p-1))` for `p`-adic powers `(1 + x)^t` with `‖x‖ ≤ q⁻¹`. -/
noncomputable def padicPowerRadius (p : ℕ) : ℝ :=
  (teichmullerConductor p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))

/-- Unfolding lemma for `PadicComplex.padicPowerRadius`. -/
theorem padicPowerRadius_def (p : ℕ) :
    padicPowerRadius p =
      (teichmullerConductor p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by rfl

@[simp]
theorem padicPowerRadius_two : padicPowerRadius 2 = 2 := by
  rw [padicPowerRadius_def, teichmullerConductor_two]
  norm_num

theorem padicPowerRadius_of_ne_two [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    padicPowerRadius p = (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
  rw [padicPowerRadius_def, teichmullerConductor_of_ne_two hp2]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  calc (p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
      = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by rw [Real.rpow_one]
    _ = (p : ℝ) ^ (1 + -(1 : ℝ) / ((p : ℝ) - 1)) := by rw [← Real.rpow_add hp_pos]
    _ = (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by congr 1; field_simp; ring

/-- For every prime `p`, the convergence radius satisfies `1 < q p^(-1/(p-1))`. -/
theorem one_lt_padicPowerRadius [hp : Fact p.Prime] : 1 < padicPowerRadius p := by
  by_cases hp2 : p = 2
  · subst hp2; simp
  · rw [padicPowerRadius_of_ne_two hp2]
    have hp3 : 3 ≤ p := by
      have := hp.out.two_le
      omega
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hexp : (0 : ℝ) < ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      apply div_pos
      · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        linarith
      · linarith
    exact Real.one_lt_rpow hp1 hexp

theorem padicPowerRadius_pos [Fact p.Prime] : 0 < padicPowerRadius p :=
  zero_lt_one.trans one_lt_padicPowerRadius

theorem padicPowerRadius_lt_conductor [hp : Fact p.Prime] :
    padicPowerRadius p < (teichmullerConductor p : ℝ) := by
  rw [padicPowerRadius_def]
  have hq : (0 : ℝ) < teichmullerConductor p := by exact_mod_cast teichmullerConductor_pos (p := p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hexp : -(1 : ℝ) / ((p : ℝ) - 1) < 0 := by
    apply div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hr : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp
  nlinarith

/-! ### 2. The Teichmüller Dirichlet Character `ω` of Modulus `q` -/

/-- The unique nontrivial Dirichlet character modulo `4` with values in `ℂ_[p]`. -/
private noncomputable def modFourChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ_[p] 4 :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ if (u : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have hval : ∀ w : (ZMod 4)ˣ, (w : ZMod 4) = 1 ∨ (w : ZMod 4) = 3 := by
          intro w; fin_cases w <;> decide
        rcases hval u with hu | hu <;> rcases hval v with hv | hv
        · simp [Units.val_mul, hu, hv]
        · have h31 : (3 : ZMod 4) ≠ 1 := by decide
          simp [Units.val_mul, hu, hv, h31]
        · have h31 : (3 : ZMod 4) ≠ 1 := by decide
          simp [Units.val_mul, hu, hv, h31]
        · have h31 : (3 : ZMod 4) ≠ 1 := by decide
          have h33 : (3 : ZMod 4) * 3 = 1 := by decide
          simp [Units.val_mul, hu, hv, h31, h33] }

private theorem modFourChar_apply_neg_one (p : ℕ) [Fact p.Prime] :
    modFourChar p (-1 : ZMod 4) = -1 := by
  have hunit : IsUnit (-1 : ZMod 4) := isUnit_one.neg
  change MulChar.ofUnitHom _ (hunit.unit : ZMod 4) = -1
  rw [MulChar.ofUnitHom_coe]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec]
  have hne : (-1 : ZMod 4) ≠ 1 := by decide
  simp [hne]

/-- The `ℂ_[p]`-valued Teichmüller Dirichlet character `ω` of modulus
`q = teichmullerConductor p`. For odd `p`, `ω` is the canonical lift of `ZMod.teichmullerChar p`
to `ℂ_[p]`; for `p = 2`, `ω` is the unique nontrivial character modulo `4`
(`ω(1) = 1`, `ω(3) = -1`). -/
noncomputable def teichmullerDirichletChar (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℂ_[p] (teichmullerConductor p) :=
  if h : p = 2 then
    DirichletCharacter.changeLevel (by simp [h]) (modFourChar p)
  else
    DirichletCharacter.changeLevel (by simp [h])
      ((ZMod.teichmullerChar p).ringHomComp (padicIntToComplex p))

private theorem teichmullerDirichletChar_apply_two (a : ZMod 4) :
    teichmullerDirichletChar 2 a = modFourChar 2 a := by
  simp only [teichmullerDirichletChar, ↓reduceDIte]
  exact congrFun (congrArg DFunLike.coe (DirichletCharacter.changeLevel_self (modFourChar 2))) a

private theorem teichmullerDirichletChar_apply_ne_two [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ZMod (teichmullerConductor p)) :
    teichmullerDirichletChar p a =
      padicIntToComplex p
        (ZMod.teichmullerChar p
          (ZMod.castHom (by rw [teichmullerConductor_of_ne_two hp2]) (ZMod p) a)) := by
  simp only [teichmullerDirichletChar, hp2, ↓reduceDIte]
  have hdvd : p ∣ teichmullerConductor p := dvd_teichmullerConductor
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hdvd u, MulChar.ringHomComp_apply]
    rfl
  · rw [MulChar.map_nonunit _ hu]
    have hnu : ¬ IsUnit (ZMod.castHom (by rw [teichmullerConductor_of_ne_two hp2]) (ZMod p) a) := by
      intro hu'
      apply hu
      have heq : teichmullerConductor p = p := teichmullerConductor_of_ne_two hp2
      have hcast : ∀ (n m : ℕ) (h : n = m) (x : ZMod m),
          IsUnit (ZMod.castHom h.dvd (ZMod n) x) → IsUnit x := by
        rintro n _ rfl x hx
        simpa [ZMod.castHom_self] using hx
      exact hcast p (teichmullerConductor p) heq.symm a hu'
    rw [MulChar.map_nonunit _ hnu, map_zero]

/-- Pointwise evaluation of `teichmullerDirichletChar p` at an integer for odd `p`. -/
theorem teichmullerDirichletChar_intCast_of_ne_two [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) =
      (((ZMod.teichmullerChar p (a : ZMod p) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  rw [teichmullerDirichletChar_apply_ne_two hp2, map_intCast, padicIntToComplex_apply]

/-- Pointwise evaluation of `teichmullerDirichletChar 2` at an integer. -/
theorem teichmullerDirichletChar_two_intCast (a : ℤ) :
    teichmullerDirichletChar 2 (a : ZMod 4) =
      if (2 : ℤ) ∣ a then 0 else if a % 4 = 1 then 1 else -1 := by
  rw [teichmullerDirichletChar_apply_two]
  by_cases h2 : (2 : ℤ) ∣ a
  · simp only [h2, ↓reduceIte]
    have hnu : ¬ IsUnit (a : ZMod 4) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime]
      intro hcop
      have h1 : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' (by norm_num : (2 : ℤ) ∣ 4) h2
      rw [Int.isUnit_iff] at h1
      omega
    exact MulChar.map_nonunit _ hnu
  · simp only [h2, ↓reduceIte]
    have hcop : IsCoprime (4 : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hdvd4 : Int.gcd 4 a ∣ 4 := Int.ofNat_dvd.mp (Int.gcd_dvd_left 4 a)
      have hna : ¬ 2 ∣ Int.gcd 4 a := fun h ↦
        h2 ((Int.ofNat_dvd.mpr h).trans (Int.gcd_dvd_right 4 a))
      have hle : Int.gcd 4 a ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      have hpos : 0 < Int.gcd 4 a := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
      interval_cases h : Int.gcd 4 a <;> simp_all
    have hu : IsUnit (a : ZMod 4) := (ZMod.isUnit_intCast_iff_isCoprime a 4).mpr hcop
    change MulChar.ofUnitHom _ (hu.unit : ZMod 4) = _
    rw [MulChar.ofUnitHom_coe]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have hmod : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have h1 : ((a : ZMod 4) = 1) ↔ a % 4 = 1 := by
      have ha4 : (a : ZMod 4) = ((a % 4 : ℤ) : ZMod 4) := by
        rw [← Int.emod_add_mul_ediv a 4]
        push_cast
        have h40 : (4 : ZMod 4) = 0 := rfl
        simp [h40]
      rw [ha4]
      rcases hmod with h | h
      · simp [h]
      · rw [h]; decide
    by_cases h1' : a % 4 = 1
    · simp [h1.mpr h1', h1']
    · simp [mt h1.mp h1', h1']

/-- The Teichmüller Dirichlet character is odd: `ω(-1) = -1`. -/
theorem teichmullerDirichletChar_odd [hp : Fact p.Prime] :
    (teichmullerDirichletChar p).Odd := by
  rw [DirichletCharacter.Odd]
  by_cases hp2 : p = 2
  · subst hp2
    have hsub : hp = Fact.mk Nat.prime_two := Subsingleton.elim _ _
    subst hsub
    exact (teichmullerDirichletChar_apply_two (-1 : ZMod 4)).trans (modFourChar_apply_neg_one 2)
  · have hcast : (-1 : ZMod (teichmullerConductor p)) =
        ((-1 : ℤ) : ZMod (teichmullerConductor p)) := by simp
    rw [hcast, teichmullerDirichletChar_intCast_of_ne_two hp2]
    have hm1 : ZMod.teichmullerChar p ((-1 : ℤ) : ZMod p) = -1 := by
      have hneg : ((-1 : ℤ) : ZMod p) = -1 := by simp
      rw [hneg]
      have hsq : ZMod.teichmullerChar p (-1 : ZMod p) ^ 2 = 1 := by
        rw [← map_pow, neg_one_sq, map_one]
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exfalso
        have hz := ZMod.toZMod_teichmullerChar (-1 : ZMod p)
        rw [h1, map_one] at hz
        have h20 : (2 : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by
            calc (1 : ZMod p) + 1 = (1 : ZMod p) + (-1) := by rw [← hz]
              _ = 0 := add_neg_cancel 1
          simpa [one_add_one_eq_two] using this
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
        have := Nat.le_of_dvd (by decide) hdvd
        have := hp.out.two_le
        omega
      · exact h1
    rw [hm1, ← padicIntToComplex_apply, map_neg, map_one]

/-- `ω(a) = 0` whenever `p ∣ a`. -/
theorem teichmullerDirichletChar_eq_zero_of_dvd [hp : Fact p.Prime] {a : ℤ}
    (ha : (p : ℤ) ∣ a) :
    teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) = 0 := by
  rw [DirichletCharacter.apply_eq_zero_iff]
  intro hcop
  have hpq : (p : ℤ) ∣ (teichmullerConductor p : ℤ) := by exact_mod_cast dvd_teichmullerConductor
  have h1 : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' ha hpq
  have hp2 := hp.out.two_le
  rw [Int.isUnit_iff] at h1
  omega

/-- `ω(a) ≠ 0` whenever `p ∤ a`. -/
theorem teichmullerDirichletChar_ne_zero [hp : Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    teichmullerDirichletChar p (a : ZMod (teichmullerConductor p)) ≠ 0 := by
  rw [DirichletCharacter.apply_ne_zero_iff]
  have hcop_p : IsCoprime a (p : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr ha).symm
  rw [teichmullerConductor_def]
  split_ifs with h
  · subst h
    have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
    rw [Nat.cast_ofNat, h4]
    exact hcop_p.pow_right
  · exact hcop_p

/-- For `p ∤ a`, `‖ω(a)‖ = 1` in `ℂ_[p]`. -/
theorem norm_teichmullerDirichletChar_eq_one [hp : Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    ‖teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))‖ = 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hsub : hp = Fact.mk Nat.prime_two := Subsingleton.elim _ _
    subst hsub
    change ‖teichmullerDirichletChar 2 (a : ZMod 4)‖ = 1
    rw [teichmullerDirichletChar_two_intCast]
    have ha2 : ¬ (2 : ℤ) ∣ a := by exact_mod_cast ha
    simp only [ha2, ↓reduceIte]
    split_ifs <;> simp
  · rw [teichmullerDirichletChar_intCast_of_ne_two hp2, ← padicIntToComplex_apply]
    have hne : (a : ZMod p) ≠ 0 := by
      intro h0
      exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    have hpow : (padicIntToComplex p (ZMod.teichmullerChar p (a : ZMod p))) ^ (p - 1) = 1 := by
      rw [← map_pow, ZMod.teichmullerChar_pow_sub_one hne, map_one]
    have hnpow : ‖padicIntToComplex p (ZMod.teichmullerChar p (a : ZMod p))‖ ^ (p - 1) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact norm_eq_one_of_pow_eq_one (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt) hnpow

/-- For any Dirichlet character `χ : DirichletCharacter ℂ_[p] f` (`f ≠ 0`) and any `a : ZMod f`,
`‖χ a‖ ≤ 1`. -/
theorem norm_dirichletCharacter_le_one [Fact p.Prime] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ_[p] f) (a : ZMod f) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod f)) ^ Fintype.card (ZMod f)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnpow : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (norm_eq_one_of_pow_eq_one (norm_nonneg _) Fintype.card_ne_zero hnpow).le
  · rw [MulChar.map_nonunit _ hu, norm_zero]
    exact zero_le_one

/-- For any Dirichlet character `χ : DirichletCharacter ℂ_[p] f` (`f ≠ 0`) and `a : ℤ` coprime to
`f`, `‖χ a‖ = 1`. -/
theorem norm_dirichletCharacter_eq_one [Fact p.Prime] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ_[p] f) {a : ℤ} (ha : IsCoprime a f) :
    ‖χ a‖ = 1 := by
  have hu : IsUnit (a : ZMod f) := (ZMod.isUnit_intCast_iff_isCoprime a f).mpr ha.symm
  obtain ⟨u, hu⟩ := hu
  rw [← hu]
  have hpow : (χ (u : ZMod f)) ^ Fintype.card (ZMod f)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnpow : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact norm_eq_one_of_pow_eq_one (norm_nonneg _) Fintype.card_ne_zero hnpow

/-- `‖a - ω(a)‖ ≤ q⁻¹` for every integer `a` with `p ∤ a`. -/
theorem norm_sub_teichmullerDirichletChar_le [hp : Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    ‖(a : ℂ_[p]) - teichmullerDirichletChar p (a : ZMod (teichmullerConductor p))‖ ≤
      (teichmullerConductor p : ℝ)⁻¹ := by
  by_cases hp2 : p = 2
  · subst hp2
    have hsub : hp = Fact.mk Nat.prime_two := Subsingleton.elim _ _
    subst hsub
    change ‖(a : ℂ_[2]) - teichmullerDirichletChar 2 (a : ZMod 4)‖ ≤ (teichmullerConductor 2 : ℝ)⁻¹
    rw [teichmullerDirichletChar_two_intCast, teichmullerConductor_two]
    have ha2 : ¬ (2 : ℤ) ∣ a := by exact_mod_cast ha
    simp only [ha2, ↓reduceIte]
    have hmod : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · simp only [h1, ↓reduceIte]
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ a - 1 := by omega
      have hcast : (a : ℂ_[2]) - 1 = ((4 : ℕ) : ℂ_[2]) * (k : ℂ_[2]) := by
        have : (a - 1 : ℤ) = (4 : ℕ) * k := hk
        exact_mod_cast this
      rw [hcast, norm_mul]
      have h4 : ‖((4 : ℕ) : ℂ_[2])‖ = (4 : ℝ)⁻¹ := by simpa using norm_teichmullerConductor (p := 2)
      rw [h4]
      have hk1 : ‖(k : ℂ_[2])‖ ≤ 1 := by
        rw [show (k : ℂ_[2]) = padicIntToComplex 2 (k : ℤ_[2]) by simp, norm_padicIntToComplex]
        exact (k : ℤ_[2]).norm_le_one
      nlinarith [norm_nonneg (k : ℂ_[2])]
    · have hne1 : a % 4 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, sub_neg_eq_add]
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ a + 1 := by omega
      have hcast : (a : ℂ_[2]) + 1 = ((4 : ℕ) : ℂ_[2]) * (k : ℂ_[2]) := by
        have : (a + 1 : ℤ) = (4 : ℕ) * k := hk
        exact_mod_cast this
      rw [hcast, norm_mul]
      have h4 : ‖((4 : ℕ) : ℂ_[2])‖ = (4 : ℝ)⁻¹ := by simpa using norm_teichmullerConductor (p := 2)
      rw [h4]
      have hk1 : ‖(k : ℂ_[2])‖ ≤ 1 := by
        rw [show (k : ℂ_[2]) = padicIntToComplex 2 (k : ℤ_[2]) by simp, norm_padicIntToComplex]
        exact (k : ℤ_[2]).norm_le_one
      nlinarith [norm_nonneg (k : ℂ_[2])]
  · rw [teichmullerDirichletChar_intCast_of_ne_two hp2, ← padicIntToComplex_apply,
      teichmullerConductor_of_ne_two hp2]
    let z : ℤ_[p] := (a : ℤ_[p]) - ZMod.teichmullerChar p (a : ZMod p)
    have hz : PadicInt.toZMod z = 0 := by
      simp [z, ZMod.toZMod_teichmullerChar]
    have hmem : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]
      exact hz
    have hdvd : (p : ℤ_[p]) ∣ z := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      exact hmem
    obtain ⟨w, hw⟩ := hdvd
    have hcast : (a : ℂ_[p]) - padicIntToComplex p (ZMod.teichmullerChar p (a : ZMod p)) =
        (p : ℂ_[p]) * padicIntToComplex p w := by
      have : padicIntToComplex p z = (a : ℂ_[p]) -
          padicIntToComplex p (ZMod.teichmullerChar p (a : ZMod p)) := by
        simp [z]
      rw [← this, hw, map_mul, map_natCast]
    rw [hcast, norm_mul, PadicComplex.norm_p, norm_padicIntToComplex]
    have hw1 : ‖w‖ ≤ 1 := w.norm_le_one
    have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith

/-! ### 3. The Diamond Bracket `⟨a⟩ = a / ω(a)` -/

/-- The principal-unit projection `⟨a⟩ = a / ω(a) ∈ 1 + qℤ_p` for `p ∤ a` (and `0` if `p ∣ a`). -/
noncomputable def diamondBracket (p : ℕ) [Fact p.Prime] (a : ℤ) : ℂ_[p] :=
  if (p : ℤ) ∣ a then 0 else (a : ℂ_[p]) / teichmullerDirichletChar p a

/-- Unfolding lemma for `PadicComplex.diamondBracket`. -/
theorem diamondBracket_def [Fact p.Prime] (a : ℤ) :
    diamondBracket p a =
      if (p : ℤ) ∣ a then 0 else (a : ℂ_[p]) / teichmullerDirichletChar p a := by rfl

theorem diamondBracket_eq_zero_of_dvd [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a) :
    diamondBracket p a = 0 := by
  simp [diamondBracket_def, ha]

theorem diamondBracket_of_not_dvd [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    diamondBracket p a = (a : ℂ_[p]) / teichmullerDirichletChar p a := by
  simp [diamondBracket_def, ha]

theorem teichmullerDirichletChar_mul_diamondBracket [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    teichmullerDirichletChar p a * diamondBracket p a = (a : ℂ_[p]) := by
  rw [diamondBracket_of_not_dvd ha, mul_div_cancel₀ _ (teichmullerDirichletChar_ne_zero ha)]

theorem diamondBracket_mul [hp : Fact p.Prime] (a b : ℤ) :
    diamondBracket p (a * b) = diamondBracket p a * diamondBracket p b := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [diamondBracket_eq_zero_of_dvd (dvd_mul_of_dvd_left ha b),
      diamondBracket_eq_zero_of_dvd ha, zero_mul]
  · by_cases hb : (p : ℤ) ∣ b
    · rw [diamondBracket_eq_zero_of_dvd (dvd_mul_of_dvd_right hb a),
        diamondBracket_eq_zero_of_dvd hb, mul_zero]
    · have hab : ¬ (p : ℤ) ∣ a * b := fun h ↦
        ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h).elim ha hb
      rw [diamondBracket_of_not_dvd hab, diamondBracket_of_not_dvd ha,
        diamondBracket_of_not_dvd hb]
      push_cast
      rw [map_mul, div_mul_div_comm]

theorem diamondBracket_neg [Fact p.Prime] (a : ℤ) :
    diamondBracket p (-a) = diamondBracket p a := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [diamondBracket_eq_zero_of_dvd (dvd_neg.mpr ha), diamondBracket_eq_zero_of_dvd ha]
  · have hna : ¬ (p : ℤ) ∣ -a := mt dvd_neg.mp ha
    rw [diamondBracket_of_not_dvd hna, diamondBracket_of_not_dvd ha]
    push_cast
    rw [(teichmullerDirichletChar_odd (p := p)).eval_neg, neg_div_neg_eq]

theorem norm_diamondBracket_sub_one_le [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖diamondBracket p a - 1‖ ≤ (teichmullerConductor p : ℝ)⁻¹ := by
  rw [diamondBracket_of_not_dvd ha, div_sub_one (teichmullerDirichletChar_ne_zero ha),
    norm_div, norm_teichmullerDirichletChar_eq_one ha, div_one]
  exact norm_sub_teichmullerDirichletChar_le ha

theorem norm_diamondBracket_eq_one [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖diamondBracket p a‖ = 1 := by
  have h1 : ‖diamondBracket p a - 1‖ < 1 := by
    refine (norm_diamondBracket_sub_one_le ha).trans_lt ?_
    have hq : (1 : ℝ) < teichmullerConductor p := by
      have hp2 : 2 ≤ teichmullerConductor p := by
        rw [teichmullerConductor_def]
        split_ifs
        · decide
        · exact (Fact.out : p.Prime).two_le
      exact_mod_cast (by omega : 1 < teichmullerConductor p)
    exact inv_lt_one_of_one_lt₀ hq
  have h2 : diamondBracket p a = 1 + (diamondBracket p a - 1) := by ring
  rw [h2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h1.ne'),
    norm_one, max_eq_left h1.le]

theorem diamondBracket_div_eq_of_dvd [Fact p.Prime] {a b F : ℤ}
    (hF : (teichmullerConductor p : ℤ) ∣ F) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (hab : F ∣ a - b) :
    diamondBracket p a / diamondBracket p b = (a : ℂ_[p]) / (b : ℂ_[p]) := by
  have hq : (teichmullerConductor p : ℤ) ∣ a - b := hF.trans hab
  have hmod : (a : ZMod (teichmullerConductor p)) = (b : ZMod (teichmullerConductor p)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hq
  rw [diamondBracket_of_not_dvd ha, diamondBracket_of_not_dvd hb, hmod]
  have hω : teichmullerDirichletChar p (b : ZMod (teichmullerConductor p)) ≠ 0 :=
    teichmullerDirichletChar_ne_zero hb
  field_simp

theorem diamondBracket_two_ne_one [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    diamondBracket p 2 ≠ 1 := by
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide) this
    have := hp.out.two_le
    omega
  intro heq
  have hmul := teichmullerDirichletChar_mul_diamondBracket h2
  rw [heq, mul_one] at hmul
  have hpow : (2 : ℂ_[p]) ^ (p - 1) = 1 := by
    rw [← show ((2 : ℤ) : ℂ_[p]) = 2 from by norm_num, ← hmul,
      teichmullerDirichletChar_intCast_of_ne_two hp2, ← padicIntToComplex_apply, ← map_pow]
    have h2z : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
    rw [ZMod.teichmullerChar_pow_sub_one h2z, map_one]
  have hnat : (2 : ℕ) ^ (p - 1) = 1 := by exact_mod_cast hpow
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have : 2 ^ 2 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end PadicComplex
