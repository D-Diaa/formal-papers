/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomSolomon
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlMonomialLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddSetup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic (`ℓ = 2`, `q ≡ 1 (mod 4)`) Setup, Torus Detection, and Generators for `GL_N(𝔽_q)`

Establishes the foundational ingredients for Quillen (1972) §6 when `4 ∣ q - 1`:
* Sylow `2`-subgroup `P_N = SylowBlockWreath (C_{2^a}) 2 N ≤ GL_N(F)` (`a = v_2(q - 1) ≥ 2`) and
  all-rank maximal `2`-torus detection `dyadicOneTorus_detection`.
* `S_N`-invariance of torus restrictions `isPermInvariant_res_dyadicOneTorus`.
* Monomial Brauer-lift Chern generators `dyadicOneCGen N j ∈ H^{2(j+1)}(GL_N(F); ZMod 2)`.
* Rank-`1` base exterior class `dyadicOneBaseE ∈ H^1(GL_1(F); ZMod 2)` and all-rank parabolic
  corestriction exterior classes `dyadicOneEGen N j ∈ H^{2j+1}(GL_N(F); ZMod 2)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §6.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Sylow `2`-Subgroup and All-Rank Torus Detection (`4 ∣ q - 1`) -/

section DyadicOneSetup

variable (F : Type) [Field F] [Fintype F]

private lemma not_two_dvd_card_of_four_dvd (hq4 : 4 ∣ Fintype.card F - 1) :
    ¬ 2 ∣ Fintype.card F := fun h2 ↦ by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h2sub : 2 ∣ Fintype.card F - 1 := dvd_trans (by decide : 2 ∣ 4) hq4
  rcases h2 with ⟨a, ha⟩
  rcases h2sub with ⟨b, _hb⟩
  omega

private lemma two_cast_ne_zero_of_four_dvd (hq4 : 4 ∣ Fintype.card F - 1) :
    (2 : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hchar : ringChar F = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hprime.ne_one
  have hchar_dvd : ringChar F ∣ Fintype.card F := by
    rcases FiniteField.card F (ringChar F) with ⟨k, hk⟩
    rw [hk.2]; exact dvd_pow_self _ k.ne_zero
  exact not_two_dvd_card_of_four_dvd F hq4 (hchar ▸ hchar_dvd)

private lemma two_cast_ne_zero_algClos (hq4 : 4 ∣ Fintype.card F - 1) :
    (2 : AlgebraicClosure F) ≠ 0 := fun h0 ↦ by
  have h2 : algebraMap F (AlgebraicClosure F) 2 = 0 := by rw [map_ofNat]; exact h0
  exact two_cast_ne_zero_of_four_dvd F hq4
    ((algebraMap F (AlgebraicClosure F)).injective (h2.trans (map_zero _).symm))

private lemma le_multiplicity_two_of_pow_dvd {n k : ℕ} (hn : n ≠ 0) (h : 2 ^ k ∣ n) :
    k ≤ multiplicity 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : ∀ m : ℕ, m ≤ multiplicity 2 (2 ^ m) := fun m ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero m (by decide)) (by decide)]
      have h1 : 1 ≤ multiplicity 2 2 := one_le_multiplicity_of_dvd (by decide) (dvd_refl 2)
      omega
  rcases h with ⟨c, rfl⟩
  have hc : c ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.multiplicity_mul (pow_ne_zero k (by decide)) hc]
  have := hpow k; omega

/-- `2`-adic exponent `a = v_2(q - 1)` when `4 ∣ q - 1`. -/
def dyadicOneExp : ℕ :=
  multiplicity 2 (Fintype.card F - 1)

omit [Field F] in
theorem dyadicOneExp_eq : dyadicOneExp F = multiplicity 2 (Fintype.card F - 1) := by rfl

theorem two_le_dyadicOneExp (hq4 : 4 ∣ Fintype.card F - 1) :
    2 ≤ dyadicOneExp F := by
  have hne : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F); omega
  exact le_multiplicity_two_of_pow_dvd hne (by simpa using hq4)

/-- Sylow `2`-torus factor order `n = 2^a` (`a = v_2(q - 1) ≥ 2`). -/
abbrev dyadicOneOrder : ℕ :=
  2 ^ dyadicOneExp F

omit [Field F] in
theorem dyadicOneOrder_pos : 0 < dyadicOneOrder F :=
  Nat.pow_pos (by decide)

omit [Field F] in
theorem dyadicOneOrder_neZero : NeZero (dyadicOneOrder F) :=
  ⟨(dyadicOneOrder_pos F).ne'⟩

theorem four_dvd_dyadicOneOrder (hq4 : 4 ∣ Fintype.card F - 1) :
    4 ∣ dyadicOneOrder F := by
  have h2 := two_le_dyadicOneExp F hq4
  have h := Nat.pow_dvd_pow 2 h2
  simpa [dyadicOneOrder] using h

theorem two_dvd_dyadicOneOrder (hq4 : 4 ∣ Fintype.card F - 1) :
    2 ∣ dyadicOneOrder F :=
  dvd_trans (by decide : 2 ∣ 4) (four_dvd_dyadicOneOrder F hq4)

omit [Field F] in
theorem dyadicOneOrder_dvd_card_sub_one :
    dyadicOneOrder F ∣ Fintype.card F - 1 :=
  pow_multiplicity_dvd _ _

private theorem exists_dyadicOnePrimUnit (hq4 : 4 ∣ Fintype.card F - 1) :
    ∃ u : Fˣ, orderOf u = dyadicOneOrder F := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hdvd : dyadicOneOrder F ∣ Fintype.card F - 1 := dyadicOneOrder_dvd_card_sub_one F
  have _hpos : 0 < dyadicOneOrder F := dyadicOneOrder_pos F
  refine ⟨g ^ ((Fintype.card F - 1) / dyadicOneOrder F), ?_⟩
  rw [orderOf_pow, hord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
    Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := F); omega)]

/-- Chosen element `γ ∈ Fˣ` of exact order `2^a = dyadicOneOrder F`. -/
def dyadicOnePrimUnit (hq4 : 4 ∣ Fintype.card F - 1) : Fˣ :=
  Classical.choose (exists_dyadicOnePrimUnit F hq4)

theorem orderOf_dyadicOnePrimUnit (hq4 : 4 ∣ Fintype.card F - 1) :
    orderOf (dyadicOnePrimUnit F hq4) = dyadicOneOrder F :=
  Classical.choose_spec (exists_dyadicOnePrimUnit F hq4)

private lemma pow_mod_orderOf_unit {G : Type*} [Group G] (g : G) (k : ℕ) :
    g ^ (k % orderOf g) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (orderOf g)]
  rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- Injective group homomorphism `CyclicGrp (2^a) →* Fˣ` sending generator to
`dyadicOnePrimUnit F hq4`. -/
def dyadicOneCyclicHom (hq4 : 4 ∣ Fintype.card F - 1) :
    CyclicGrp (dyadicOneOrder F) →* Fˣ where
  toFun x := dyadicOnePrimUnit F hq4 ^ ZMod.val (Multiplicative.toAdd x)
  map_one' := by simp [toAdd_one]
  map_mul' x y := by
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    rw [toAdd_mul, ZMod.val_add]
    have hmod : dyadicOnePrimUnit F hq4 ^
          (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % dyadicOneOrder F) =
        dyadicOnePrimUnit F hq4 ^
          ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := by
      conv_rhs =>
        rw [← pow_mod_orderOf_unit (dyadicOnePrimUnit F hq4), orderOf_dyadicOnePrimUnit F hq4]
    rw [hmod, pow_add]

theorem dyadicOneCyclicHom_gen (hq4 : 4 ∣ Fintype.card F - 1) :
    dyadicOneCyclicHom F hq4 (cyclicGrpGen (dyadicOneOrder F)) = dyadicOnePrimUnit F hq4 := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have hgt : 1 < dyadicOneOrder F := by
    have h4 := Nat.le_of_dvd (dyadicOneOrder_pos F) (four_dvd_dyadicOneOrder F hq4); omega
  have : Fact (1 < dyadicOneOrder F) := ⟨hgt⟩
  change dyadicOnePrimUnit F hq4 ^ ZMod.val (1 : ZMod (dyadicOneOrder F)) = _
  rw [ZMod.val_one, pow_one]

theorem dyadicOneCyclicHom_injective (hq4 : 4 ∣ Fintype.card F - 1) :
    Function.Injective (dyadicOneCyclicHom F hq4) := fun x y hxy ↦ by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  apply Multiplicative.toAdd.injective
  have hx := ZMod.val_lt (Multiplicative.toAdd x)
  have hy := ZMod.val_lt (Multiplicative.toAdd y)
  have hmod : ZMod.val (Multiplicative.toAdd x) % orderOf (dyadicOnePrimUnit F hq4) =
      ZMod.val (Multiplicative.toAdd y) % orderOf (dyadicOnePrimUnit F hq4) :=
    pow_eq_pow_iff_modEq.mp hxy
  rw [orderOf_dyadicOnePrimUnit F hq4, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  exact ZMod.val_injective (dyadicOneOrder F) hmod

private lemma dyadicOnePrimUnit_half_pow (hq4 : 4 ∣ Fintype.card F - 1) :
    dyadicOnePrimUnit F hq4 ^ (2 ^ (dyadicOneExp F - 1)) = (-1 : Fˣ) := by
  have ha := two_le_dyadicOneExp F hq4
  set u := dyadicOnePrimUnit F hq4 ^ (2 ^ (dyadicOneExp F - 1))
  have hmul : 2 ^ (dyadicOneExp F - 1) * 2 = dyadicOneOrder F := by
    rw [dyadicOneOrder, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hord : orderOf u = 2 := by
    rw [orderOf_pow, orderOf_dyadicOnePrimUnit F hq4,
      Nat.gcd_eq_right ⟨2, hmul.symm⟩, ← hmul,
      Nat.mul_div_cancel_left 2 (Nat.pow_pos (by decide))]
  have hsq : (u : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hne : (u : F) ≠ 1 := fun h1 ↦ by
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hord; omega
  have hfac : ((u : F) - 1) * ((u : F) + 1) = 0 := by linear_combination hsq
  have hadd : (u : F) + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  apply Units.ext
  exact eq_neg_of_add_eq_zero_left hadd

/-- Order-`2` subgroup inclusion `C_2 ↪ C_{2^a}` sending generator to `g^{2^{a-1}}`. -/
def dyadicOneTwoIncl (hq4 : 4 ∣ Fintype.card F - 1) :
    CyclicGrp 2 →* CyclicGrp (dyadicOneOrder F) :=
  cyclicPowerHom 2 (dyadicOneOrder F) (2 ^ (dyadicOneExp F - 1)) ⟨1, by
    rw [mul_one, dyadicOneOrder, ← pow_succ,
      Nat.sub_add_cancel (by have := two_le_dyadicOneExp F hq4; omega)]⟩

theorem dyadicOneTwoIncl_gen (hq4 : 4 ∣ Fintype.card F - 1) :
    dyadicOneTwoIncl F hq4 (cyclicGrpGen 2) =
      cyclicGrpGen (dyadicOneOrder F) ^ (2 ^ (dyadicOneExp F - 1)) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  exact cyclicPowerHom_gen _ _ _ _

theorem dyadicOneCyclicHom_twoIncl (hq4 : 4 ∣ Fintype.card F - 1) (c : CyclicGrp 2) :
    dyadicOneCyclicHom F hq4 (dyadicOneTwoIncl F hq4 c) =
      (-1 : Fˣ) ^ (Multiplicative.toAdd c).val := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have hcyc : ∀ x : CyclicGrp 2, x = cyclicGrpGen 2 ^ (Multiplicative.toAdd x).val := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul]
    change Multiplicative.toAdd x = (Multiplicative.toAdd x).val * (1 : ZMod 2)
    rw [mul_one, ZMod.natCast_zmod_val]
  conv_lhs =>
    rw [hcyc c, map_pow, dyadicOneTwoIncl_gen, map_pow, map_pow,
      dyadicOneCyclicHom_gen, dyadicOnePrimUnit_half_pow]

/-- `1 × 1` diagonal matrix embedding `CyclicGrp (2^a) →* GL (Fin 1) F`. -/
def dyadicOneMatOne (hq4 : 4 ∣ Fintype.card F - 1) :
    CyclicGrp (dyadicOneOrder F) →* Matrix.GeneralLinearGroup (Fin 1) F where
  toFun x := glDiagUnits (fun _ : Fin 1 ↦ dyadicOneCyclicHom F hq4 x)
  map_one' := by
    apply Units.ext; rw [glDiagUnits_val]
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  map_mul' x y := by
    apply Units.ext
    rw [Units.val_mul, glDiagUnits_val, glDiagUnits_val, glDiagUnits_val,
      Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal]

/-- Evaluation of `dyadicOneMatOne` at the unique entry `(0, 0)`. -/
@[simp] theorem dyadicOneMatOne_val_apply (hq4 : 4 ∣ Fintype.card F - 1)
    (x : CyclicGrp (dyadicOneOrder F)) (i j : Fin 1) :
    (dyadicOneMatOne F hq4 x).1 i j = (dyadicOneCyclicHom F hq4 x : F) := by
  fin_cases i; fin_cases j
  simp [dyadicOneMatOne, glDiagUnits_val]

theorem dyadicOneMatOne_injective (hq4 : 4 ∣ Fintype.card F - 1) :
    Function.Injective (dyadicOneMatOne F hq4) := fun x y hxy ↦
  dyadicOneCyclicHom_injective F hq4 <| Units.ext <| by
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) F ↦ M.1 0 0) hxy
    simpa [dyadicOneMatOne, glDiagUnits_val] using h00

/-- Sylow `2`-subgroup embedding `SylowBlockWreath (CyclicGrp (2^a)) 2 N →* GL (Fin N) F`. -/
def dyadicOneSylowEmb (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    SylowBlockWreath (CyclicGrp (dyadicOneOrder F)) 2 N →* Matrix.GeneralLinearGroup (Fin N) F :=
  (glCongr (finCongr (mul_one N))).toMonoidHom.comp
    (sylowBlockWreathMatHom 2 N 1 (dyadicOneMatOne F hq4))

theorem dyadicOneSylowEmb_injective (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Function.Injective (dyadicOneSylowEmb F hq4 N) :=
  (glCongr (finCongr (mul_one N))).injective.comp
    (sylowBlockWreathMatHom_injective 2 N 1 Nat.zero_lt_one (dyadicOneMatOne_injective F hq4))

/-- The Sylow `2`-subgroup `P_N ≤ GL (Fin N) F` when `4 ∣ q - 1`. -/
def dyadicOneSylowSubgroup (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) F) :=
  (dyadicOneSylowEmb F hq4 N).range

theorem dyadicOneSylowSubgroup_card (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Nat.card (dyadicOneSylowSubgroup F hq4 N) =
      2 ^ (N * dyadicOneExp F + multiplicity 2 N.factorial) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq : Nat.card (dyadicOneSylowSubgroup F hq4 N) =
      Nat.card (SylowBlockWreath (CyclicGrp (dyadicOneOrder F)) 2 N) :=
    Nat.card_congr (Equiv.ofBijective (dyadicOneSylowEmb F hq4 N).rangeRestrict
      ⟨fun _ _ h ↦ dyadicOneSylowEmb_injective F hq4 N (congrArg Subtype.val h),
        (dyadicOneSylowEmb F hq4 N).rangeRestrict_surjective⟩).symm
  rw [heq, card_sylowBlockWreath]
  have hcyc : Nat.card (CyclicGrp (dyadicOneOrder F)) = dyadicOneOrder F := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcyc, dyadicOneOrder, ← pow_mul, mul_comm (dyadicOneExp F) N, ← pow_add]

theorem dyadicOneSylow_coprime_index (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Nat.Coprime (dyadicOneSylowSubgroup F hq4 N).index 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine coprime_index_of_card_eq_prime_pow_padicValNat 2 (dyadicOneSylowSubgroup F hq4 N) ?_
  rw [dyadicOneSylowSubgroup_card, padicValNat_card_GL_dyadic_one F N hq4, dyadicOneExp_eq]

/-- Maximal `2`-torus embedding `T_N = CyclicTorus (2^a) N →* GL (Fin N) F`. -/
def dyadicOneTorusHom (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    CyclicTorus (dyadicOneOrder F) N →* Matrix.GeneralLinearGroup (Fin N) F :=
  (dyadicOneSylowEmb F hq4 N).comp (sylowBlockWreathBaseIncl (CyclicGrp (dyadicOneOrder F)) 2 N)

theorem dyadicOneTorusHom_eq_glDiagUnits (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (t : CyclicTorus (dyadicOneOrder F) N) :
    dyadicOneTorusHom F hq4 N t = glDiagUnits (fun i ↦ dyadicOneCyclicHom F hq4 (t i)) := by
  dsimp only [dyadicOneTorusHom, dyadicOneSylowEmb]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← MonoidHom.comp_apply
    (sylowBlockWreathMatHom 2 N 1 (dyadicOneMatOne F hq4)),
    sylowBlockWreathMatHom_comp_baseIncl]
  apply Units.ext; rw [glDiagUnits_val]; ext i j
  rw [MulEquiv.coe_toMonoidHom, glCongr_val_apply, blockDiagMatHom_val_apply]
  have hsym : ∀ k : Fin N,
      finProdFinEquiv.symm ((finCongr (mul_one N)).symm k) = (k, (0 : Fin 1)) := fun k ↦ by
    apply finProdFinEquiv.injective
    rw [finProdFinEquiv.apply_symm_apply]
    apply Fin.ext; simp [finProdFinEquiv]
  rw [hsym i, hsym j]
  by_cases hij : i = j
  · subst hij; simp [dyadicOneMatOne, glDiagUnits_val]
  · simp [hij]

theorem dyadicOneTorusHom_injective (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Function.Injective (dyadicOneTorusHom F hq4 N) := fun a b hab ↦ by
  rw [dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits] at hab
  funext i
  apply dyadicOneCyclicHom_injective F hq4
  apply Units.ext
  have hii := congrArg (fun M : Matrix.GeneralLinearGroup (Fin N) F ↦ M.1 i i) hab
  simpa [glDiagUnits_val] using hii

/-- **All-Rank Dyadic (`q ≡ 1 mod 4`) Torus Detection Theorem**: for every finite field `F` with
`4 ∣ |F| - 1` and EVERY rank `N : ℕ`, restriction from `GL (Fin N) F` to `T_N = (C_{2^a})^N` is
injective on `CohomologyRing (ZMod 2)`. -/
theorem dyadicOneTorus_detection (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    Function.Injective
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_unit : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr (two_cast_ne_zero_of_four_dvd F hq4)
  have hsum : ∀ a : ZMod 2, a ≠ 0 → ∑ b : ZMod 2, ((-1 : Fˣ) : F) ^ (a.val * b.val) = 0 := by
    intro a ha
    have ha1 : a = 1 := by
      generalize hx : a = x at ha ⊢
      fin_cases x
      · exact absurd rfl ha
      · rfl
    rw [ha1]
    have : Fact (1 < 2) := ⟨by decide⟩
    change ∑ b : Fin 2, ((-1 : Fˣ) : F) ^ ((1 : ZMod 2).val * b.val) = 0
    rw [Fin.sum_univ_two, ZMod.val_one]
    norm_num
  intro y₁ y₂ hEq
  suffices h0 : ∀ y : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F),
      groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N) y = 0 →
        y = 0 by
    exact sub_eq_zero.mp (h0 (y₁ - y₂) (by rw [map_sub, hEq, sub_self]))
  intro y hy
  let emb : Matrix.GeneralLinearGroup (Fin (N * 1)) F →* Matrix.GeneralLinearGroup (Fin N) F :=
    (glCongr (finCongr (mul_one N))).toMonoidHom
  have hBase : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (prodCommHom (emb.comp (blockDiagMatHom N 1 (dyadicOneMatOne F hq4)))
        (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp)) y = 0 := by
    have hfac : prodCommHom (emb.comp (blockDiagMatHom N 1 (dyadicOneMatOne F hq4)))
        (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp) =
        (dyadicOneTorusHom F hq4 N).comp
          (MonoidHom.fst (CyclicTorus (dyadicOneOrder F) N) PUnit) := by
      ext ⟨t, _⟩ : 1
      simp only [prodCommHom_apply, MonoidHom.comp_apply, MonoidHom.one_apply, mul_one,
        MonoidHom.coe_fst, dyadicOneTorusHom, dyadicOneSylowEmb, emb]
      rw [← MonoidHom.comp_apply (sylowBlockWreathMatHom 2 N 1 (dyadicOneMatOne F hq4)),
        sylowBlockWreathMatHom_comp_baseIncl]
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hy, map_zero]
  have hSylow := sylowBlockWreath_detection (R := F) (H₀ := CyclicGrp (dyadicOneOrder F))
    (E_rem := PUnit) 2 N 1 (dyadicOneMatOne F hq4) (-1 : Fˣ) (by simp) h2_unit hsum
    (dyadicOneTwoIncl F hq4)
    (fun _ _ ↦ mul_comm _ _)
    (fun c ↦ by
      ext i j; fin_cases i; fin_cases j
      simpa [dyadicOneMatOne, glDiagUnits_val, Matrix.diagonal] using
        congrArg Units.val (dyadicOneCyclicHom_twoIncl F hq4 c))
    emb (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F) (fun _ _ ↦ by simp) y hBase
  have hEmb0 : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneSylowEmb F hq4 N) y = 0 := by
    have hfac : dyadicOneSylowEmb F hq4 N =
        (prodCommHom (emb.comp (sylowBlockWreathMatHom 2 N 1 (dyadicOneMatOne F hq4)))
          (1 : PUnit →* Matrix.GeneralLinearGroup (Fin N) F)
          (fun _ _ ↦ by simp)).comp (MonoidHom.inl _ PUnit) := by
      ext w : 1
      simp only [MonoidHom.comp_apply, prodCommHom_apply, MonoidHom.one_apply, mul_one,
        dyadicOneSylowEmb, emb]
      rfl
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hSylow, map_zero]
  have hSub0 : groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneSylowSubgroup F hq4 N).subtype y = 0 := by
    let eP : SylowBlockWreath (CyclicGrp (dyadicOneOrder F)) 2 N ≃*
        dyadicOneSylowSubgroup F hq4 N :=
      MulEquiv.ofBijective (dyadicOneSylowEmb F hq4 N).rangeRestrict
        ⟨fun _ _ h ↦ dyadicOneSylowEmb_injective F hq4 N (congrArg Subtype.val h),
          (dyadicOneSylowEmb F hq4 N).rangeRestrict_surjective⟩
    have hfac : (dyadicOneSylowSubgroup F hq4 N).subtype =
        (dyadicOneSylowEmb F hq4 N).comp eP.symm.toMonoidHom := by
      ext x : 1
      change x.1 = (eP (eP.symm x)).1
      rw [eP.apply_symm_apply]
    rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hEmb0, map_zero]
  exact cohomologyRingMap_subtype_injective_of_coprime 2 (dyadicOneSylowSubgroup F hq4 N)
    (dyadicOneSylow_coprime_index F hq4 N) (by rw [hSub0, map_zero])

/-- **`S_N`-Invariance on the Maximal `2`-Torus** when `4 ∣ q - 1`. -/
theorem isPermInvariant_res_dyadicOneTorus (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (y : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)) :
    IsPermInvariant
      ((torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
          (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N) y)) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n := dyadicOneOrder F
  let torE := torusCohomologyRingEquiv 2 n N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  rw [isPermInvariant_iff]
  intro σ
  apply torE.injective
  rw [torusCohomologyRingEquiv_permAct, torE.apply_symm_apply,
    ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
  have hconj : ∀ t : CyclicTorus n N,
      (dyadicOneTorusHom F hq4 N).comp (cyclicTorusPermHom n N σ) t =
        (glPermMat σ)⁻¹ * dyadicOneTorusHom F hq4 N t * glPermMat σ := fun t ↦ by
    rw [MonoidHom.comp_apply, dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits,
      glPermMat_conj_glDiagUnits]
    simp [cyclicTorusPermHom_apply]
  rw [cohomologyRingMap_eq_of_conj _ hconj]

end DyadicOneSetup

/-! ### 2. Monomial Brauer-Lift Chern Classes (`4 ∣ q - 1`) -/

section DyadicOneChern

variable (F : Type) [Field F] [Fintype F]

/-- Exponent `K_N = max a (N * a + v_2(N!))` so `2^a ∣ 2^{K_N}` and `|P_N| ∣ 2^{K_N}`. -/
def dyadicOneBrauerExp (N : ℕ) : ℕ :=
  max (dyadicOneExp F) (N * dyadicOneExp F + multiplicity 2 N.factorial)

/-- Chosen root-of-unity embedding `θ : μ_{2^{K_N}}(F̄) →* ℂˣ` extending
`dyadicOnePrimUnit ↦ primitiveCyclicChar (2^a) (cyclicGrpGen (2^a))`. -/
def dyadicOneBrauerTheta (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicOneBrauerExp F N) →* ℂˣ :=
  let γAlg : (AlgebraicClosure F)ˣ :=
    Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (dyadicOnePrimUnit F hq4)
  have hγ_ord : orderOf γAlg = 2 ^ dyadicOneExp F := by
    have hinj : Function.Injective (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom) :=
      fun _ _ h ↦ Units.ext ((algebraMap F (AlgebraicClosure F)).injective (congrArg Units.val h))
    exact (orderOf_injective _ hinj (dyadicOnePrimUnit F hq4)).trans
      (orderOf_dyadicOnePrimUnit F hq4)
  Classical.choose (exists_rootsOfUnity_embedding_extending (E := AlgebraicClosure F)
    2 (dyadicOneExp F) (dyadicOneBrauerExp F N)
    (two_cast_ne_zero_algClos F hq4)
    (by have := two_le_dyadicOneExp F hq4; omega) (le_max_left _ _) γAlg hγ_ord)

theorem dyadicOneBrauerTheta_spec (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    let γAlg : (AlgebraicClosure F)ˣ :=
      Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (dyadicOnePrimUnit F hq4)
    have hγK : γAlg ∈ rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicOneBrauerExp F N) := by
      rw [mem_rootsOfUnitySubgroup]
      have hdvd : 2 ^ dyadicOneExp F ∣ 2 ^ dyadicOneBrauerExp F N :=
        pow_dvd_pow 2 (le_max_left _ _)
      rcases hdvd with ⟨c, hc⟩
      have hord : orderOf γAlg = 2 ^ dyadicOneExp F := by
        have hinj : Function.Injective
            (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom) := fun _ _ h ↦
          Units.ext ((algebraMap F (AlgebraicClosure F)).injective (congrArg Units.val h))
        exact (orderOf_injective _ hinj _).trans (orderOf_dyadicOnePrimUnit F hq4)
      rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    Function.Injective (dyadicOneBrauerTheta F hq4 N) ∧
    dyadicOneBrauerTheta F hq4 N ⟨γAlg, hγK⟩ =
      primitiveCyclicChar (dyadicOneOrder F) (cyclicGrpGen (dyadicOneOrder F)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let γAlg : (AlgebraicClosure F)ˣ :=
    Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (dyadicOnePrimUnit F hq4)
  have hγ_ord : orderOf γAlg = 2 ^ dyadicOneExp F := by
    have hinj : Function.Injective (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom) :=
      fun _ _ h ↦ Units.ext ((algebraMap F (AlgebraicClosure F)).injective (congrArg Units.val h))
    exact (orderOf_injective _ hinj (dyadicOnePrimUnit F hq4)).trans
      (orderOf_dyadicOnePrimUnit F hq4)
  unfold dyadicOneBrauerTheta
  exact Classical.choose_spec (exists_rootsOfUnity_embedding_extending (E := AlgebraicClosure F)
    2 (dyadicOneExp F) (dyadicOneBrauerExp F N)
    (two_cast_ne_zero_algClos F hq4)
    (by have := two_le_dyadicOneExp F hq4; omega) (le_max_left _ _) γAlg hγ_ord)

theorem dyadicOneSylow_isMonomialIn (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (h : dyadicOneSylowSubgroup F hq4 N) :
    IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) (2 ^ dyadicOneBrauerExp F N))
      ((1 : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F)).1 *
        (h.1.1.map (algebraMap F (AlgebraicClosure F))) *
        (1 : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))⁻¹.1) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  let n := dyadicOneOrder F
  let M := 2 ^ dyadicOneBrauerExp F N
  have hnM : n ∣ M := pow_dvd_pow 2 (le_max_left _ _)
  rcases h.2 with ⟨w, hw⟩
  have hA_mon : IsMonomialIn (rootsOfUnitySubgroup F n) h.1.1 := by
    rw [← hw]
    have h1 : ∀ c : CyclicGrp n,
        IsMonomialIn (rootsOfUnitySubgroup F n) (dyadicOneMatOne F hq4 c).1 := fun c ↦ by
      refine ⟨1, fun _ ↦ ⟨dyadicOneCyclicHom F hq4 c, ?_⟩, ?_⟩
      · rw [mem_rootsOfUnitySubgroup, ← map_pow]
        have hcn : c ^ n = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [hcn, map_one]
      · ext i j; fin_cases i; fin_cases j
        simp [dyadicOneMatOne, glDiagUnits_val, monomialMatrix_apply]
    exact isMonomialIn_glCongr (finCongr (mul_one N))
      (isMonomialIn_sylowBlockWreathMatHom 2 N 1 (dyadicOneMatOne F hq4) h1 w)
  rcases hA_mon with ⟨σ, u, hu⟩
  refine ⟨σ, fun j ↦ ⟨Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (u j).1, ?_⟩, ?_⟩
  · rw [mem_rootsOfUnitySubgroup]
    rcases hnM with ⟨c, hc⟩
    have hun : (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (u j).1) ^ n = 1 := by
      rw [← map_pow]
      exact (congrArg _ (mem_rootsOfUnitySubgroup.mp (u j).2)).trans (map_one _)
    change (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (u j).1) ^ M = 1
    rw [hc, pow_mul, hun, one_pow]
  · simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, hu]
    ext i j
    simp only [Matrix.map_apply, monomialMatrix_apply]
    split_ifs <;> simp

theorem dyadicOneSylow_pow_brauerExp (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (h : dyadicOneSylowSubgroup F hq4 N) :
    h ^ (2 ^ dyadicOneBrauerExp F N) = 1 := by
  let _ : Fintype (dyadicOneSylowSubgroup F hq4 N) := Fintype.ofFinite _
  have hdvd : Fintype.card (dyadicOneSylowSubgroup F hq4 N) ∣ 2 ^ dyadicOneBrauerExp F N := by
    rw [← Nat.card_eq_fintype_card, dyadicOneSylowSubgroup_card F hq4 N]
    exact pow_dvd_pow 2 (le_max_right _ _)
  rcases hdvd with ⟨c, hc⟩
  rw [hc, pow_mul, pow_card_eq_one, one_pow]

/-- Raw degree-`2d` Brauer-lift Chern class `dyadicOneRawC N d ∈ H^{2d}(GL_N(F); ZMod 2)`. -/
def dyadicOneRawC (hq4 : 4 ∣ Fintype.card F - 1) (N d : ℕ) :
    groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2))
      (2 * d) :=
  let S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F) := 1
  let M : ℕ := 2 ^ dyadicOneBrauerExp F N
  let θ := dyadicOneBrauerTheta F hq4 N
  let P := dyadicOneSylowSubgroup F hq4 N
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (two_cast_ne_zero_algClos F hq4)
  glChernClass 2 P (dyadicOneSylow_coprime_index F hq4 N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (dyadicOneSylow_isMonomialIn F hq4 N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (dyadicOneBrauerTheta_spec F hq4 N).1 P S
      (dyadicOneSylow_isMonomialIn F hq4 N) (dyadicOneSylow_pow_brauerExp F hq4 N)) d

/-- **Exact Torus Restriction of `dyadicOneRawC N d`**: restricts on `T_N` to
`PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin N) (ZMod 2) d)` ON THE NOSE! -/
theorem dyadicOneRawC_res_torus (hq4 : 4 ∣ Fintype.card F - 1) (N d : ℕ) :
    (torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
        (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
        (DirectSum.of (fun k ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) k : Type))
          (2 * d) (dyadicOneRawC F hq4 N d))) =
      PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin N) (ZMod 2) d) := by
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  change torE.symm _ = _
  let n := dyadicOneOrder F
  let P := dyadicOneSylowSubgroup F hq4 N
  let S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F) := 1
  let M : ℕ := 2 ^ dyadicOneBrauerExp F N
  let θ := dyadicOneBrauerTheta F hq4 N
  let ιT : CyclicTorus n N →* P :=
    (dyadicOneSylowEmb F hq4 N).rangeRestrict.comp (sylowBlockWreathBaseIncl (CyclicGrp n) 2 N)
  have hιT_sub : P.subtype.comp ιT = dyadicOneTorusHom F hq4 N := by ext t : 1; rfl
  let φ : Fin N → (CyclicTorus n N →* CyclicGrp n) :=
    fun k ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) k
  have hnM : n ∣ M := pow_dvd_pow 2 (le_max_left _ _)
  let u : Fin N → CyclicTorus n N → rootsOfUnitySubgroup (AlgebraicClosure F) M := fun k t ↦
    ⟨Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom
      (dyadicOneCyclicHom F hq4 (t k)), by
      rw [mem_rootsOfUnitySubgroup]
      rcases hnM with ⟨c, hc⟩
      have hun : (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom
          (dyadicOneCyclicHom F hq4 (t k))) ^ n = 1 := by
        rw [← map_pow, ← map_pow]
        have htn : t k ^ n = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [htn, map_one, map_one]
      rw [hc, pow_mul, hun, one_pow]⟩
  have hdiag : ∀ t : CyclicTorus n N,
      S.1 * ((ιT t).1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1 =
        Matrix.diagonal (fun k ↦ ((u k t).1 : AlgebraicClosure F)) := fun t ↦ by
    have ht_eq : (ιT t).1 = glDiagUnits (fun i ↦ dyadicOneCyclicHom F hq4 (t i)) :=
      dyadicOneTorusHom_eq_glDiagUnits F hq4 N t
    simp only [S, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, ht_eq]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [glDiagUnits_val, u]
    · simp [glDiagUnits_val, hij]
  have hθu : ∀ (k : Fin N) (t : CyclicTorus n N),
      θ (u k t) = primitiveCyclicChar n (φ k t) := fun k t ↦ by
    let γAlg : (AlgebraicClosure F)ˣ :=
      Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom (dyadicOnePrimUnit F hq4)
    have hγK : γAlg ∈ rootsOfUnitySubgroup (AlgebraicClosure F) M := by
      rw [mem_rootsOfUnitySubgroup]
      rcases hnM with ⟨c, hc⟩
      have hord : orderOf γAlg = n := by
        have hinj : Function.Injective
            (Units.map (algebraMap F (AlgebraicClosure F)).toMonoidHom) := fun _ _ h ↦
          Units.ext ((algebraMap F (AlgebraicClosure F)).injective (congrArg Units.val h))
        exact (orderOf_injective _ hinj _).trans (orderOf_dyadicOnePrimUnit F hq4)
      rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    have hu_pow : u k t =
        (⟨γAlg, hγK⟩ : rootsOfUnitySubgroup (AlgebraicClosure F) M) ^
          ZMod.val (Multiplicative.toAdd (t k)) := by
      apply Subtype.ext; apply Units.ext
      simp only [u, γAlg, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
      change algebraMap F (AlgebraicClosure F)
          ((dyadicOnePrimUnit F hq4 ^ ZMod.val (Multiplicative.toAdd (t k)) : Fˣ) : F) = _
      simp
    have hφ_pow : φ k t = cyclicGrpGen n ^ ZMod.val (Multiplicative.toAdd (t k)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul]
      change Multiplicative.toAdd (t k) = (Multiplicative.toAdd (t k)).val * (1 : ZMod n)
      rw [mul_one, ZMod.natCast_zmod_val]
    have hspec := (dyadicOneBrauerTheta_spec F hq4 N).2
    rw [hu_pow, map_pow, hspec, ← map_pow, ← hφ_pow]
  have heq_diag := monomialLiftMatHomDiagonalEquiv θ P S (dyadicOneSylow_isMonomialIn F hq4 N)
    ιT φ u hdiag hθu
  have hME : (M : AlgebraicClosure F) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (two_cast_ne_zero_algClos F hq4)
  have hres := res_glChernClass_diagCharRep 2 n (two_dvd_dyadicOneOrder F hq4) P
    (dyadicOneSylow_coprime_index F hq4 N)
    (clmRepOfMatrix (monomialLiftMatHom θ P S (dyadicOneSylow_isMonomialIn F hq4 N)))
    (glBrauerClassFn N M θ) (glBrauerClassFn_conj N M θ)
    (character_monomialLiftMatHom hME θ (dyadicOneBrauerTheta_spec F hq4 N).1 P S
      (dyadicOneSylow_isMonomialIn F hq4 N) (dyadicOneSylow_pow_brauerExp F hq4 N))
    ιT φ heq_diag d
  dsimp only at hres
  rw [hιT_sub] at hres
  unfold dyadicOneRawC
  rw [hres]
  let rC : Fin N → Subalgebra.center (ZMod 2)
      (groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n N)) := fun k ↦
    ⟨repTopChern 2 (CyclicTorus n N) (Bundle.characterRep ((primitiveCyclicChar n).comp (φ k))),
      Subalgebra.mem_center_iff.mpr fun z ↦ (repTopChern_comm 2 _ _ z).symm⟩
  have hrC_eq : ∀ k : Fin N, torE.symm (rC k).val =
      PolyExtAlg.polyIncl (MvPolynomial.X k : MvPolynomial (Fin N) (ZMod 2)) := fun k ↦ by
    dsimp only [rC]
    rw [repTopChern_characterRep_comp 2 n (two_dvd_dyadicOneOrder F hq4),
      map_smul, ← torusCohomologyRingEquiv_xGen 2 n N (two_dvd_dyadicOneOrder F hq4)
        (Or.inr (four_dvd_dyadicOneOrder F hq4)) k,
      torE.symm_apply_apply, PolyExtAlg.xGen_eq_polyIncl]
    have hunit1 : (repChernUnit 2 n (two_dvd_dyadicOneOrder F hq4) : ZMod 2) = 1 := by
      have hne := (repChernUnit 2 n (two_dvd_dyadicOneOrder F hq4)).ne_zero
      generalize hx : (repChernUnit 2 n (two_dvd_dyadicOneOrder F hq4) : ZMod 2) = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · rfl
    rw [hunit1, one_smul]
  have hch_map : torE.symm (AlgebraicTopology.chernClass rC d).val =
      PolyExtAlg.polyIncl
        (AlgebraicTopology.chernClass (fun k : Fin N ↦ (MvPolynomial.X k :
          MvPolynomial (Fin N) (ZMod 2))) d) := by
    let eC : Subalgebra.center (ZMod 2) (groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n N))
        →+* Subalgebra.center (ZMod 2) (PolyExtAlg (ZMod 2) N) :=
      { toFun := fun x ↦ ⟨torE.symm x.1, Subalgebra.mem_center_iff.mpr fun z ↦ by
          have hz := Subalgebra.mem_center_iff.mp x.2 (torE z)
          have h := congrArg torE.symm hz
          simpa using h⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let pC : MvPolynomial (Fin N) (ZMod 2) →+*
        Subalgebra.center (ZMod 2) (PolyExtAlg (ZMod 2) N) :=
      { toFun := fun p ↦ ⟨PolyExtAlg.polyIncl p, Subalgebra.mem_center_iff.mpr fun z ↦
          PolyExtAlg.mul_polyIncl z p⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hcenter : eC (AlgebraicTopology.chernClass rC d) =
        pC (AlgebraicTopology.chernClass (fun k : Fin N ↦ (MvPolynomial.X k :
          MvPolynomial (Fin N) (ZMod 2))) d) := by
      rw [AlgebraicTopology.map_chernClass eC, AlgebraicTopology.map_chernClass pC]
      congr 1; funext k; exact Subtype.ext (hrC_eq k)
    exact congrArg Subtype.val hcenter
  rw [hch_map]
  congr 1
  rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, MvPolynomial.esymm]

/-- Polynomial generator `c_{j+1} ∈ H^{2(j+1)}(GL_N(F); ZMod 2)` when `4 ∣ q - 1`. -/
def dyadicOneCGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  DirectSum.of (fun k ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) k : Type))
    (2 * (j.val + 1)) (dyadicOneRawC F hq4 N (j.val + 1))

theorem dyadicOneCGen_deg (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) (d : ℕ)
    (hd : d ≠ 2 * (j.val + 1)) :
    dyadicOneCGen F hq4 N j d = 0 := by
  unfold dyadicOneCGen
  exact DirectSum.of_eq_of_ne _ _ _ hd

theorem dyadicOneCGen_res_torus (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    (torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
        (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
        (dyadicOneCGen F hq4 N j)) =
      solomonHom (ZMod 2) N (PolyExtAlg.xGen j) := by
  unfold dyadicOneCGen
  rw [dyadicOneRawC_res_torus F hq4 N (j.val + 1)]
  have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.xGen j) =
      PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)) := by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.polyIncl_coeff,
      PolyExtAlg.polyIncl_coeff]
    split_ifs
    · exact esymmPolyHom_X (ZMod 2) N j
    · exact map_zero _
  rw [solomonHom_apply, hpb, PolyExtAlg.extMap_polyIncl]

end DyadicOneChern

/-! ### 3. Base Exterior Class (`N = 1`) and All-Rank Parabolic Exterior Classes (`4 ∣ q - 1`) -/

section DyadicOneExterior

variable (F : Type) [Field F] [Fintype F]

/-- Quotient homomorphism `GL (Fin 1) F →* CyclicGrp 2` with kernel `(Fˣ)^2` via Euler's
criterion `u ↦ u^{(q-1)/2} ∈ {±1}`, pulling `cyclicRingY 2 2` back to the rank-`1` base exterior
class `e_1`. -/
def dyadicOneSignHom (hq4 : 4 ∣ Fintype.card F - 1) :
    Matrix.GeneralLinearGroup (Fin 1) F →* CyclicGrp 2 := by
  classical
  have h2dvd : 2 ∣ Fintype.card F - 1 := dvd_trans (by decide : 2 ∣ 4) hq4
  let half : ℕ := (Fintype.card F - 1) / 2
  have hhalf_sq : ∀ u : Fˣ, (u ^ half) ^ 2 = 1 := fun u ↦ by
    rw [← pow_mul, Nat.div_mul_cancel h2dvd, ← Fintype.card_units]
    exact pow_card_eq_one
  have hhalf_pm : ∀ u : Fˣ, u ^ half = 1 ∨ u ^ half = -1 := fun u ↦ by
    have hsq : ((u ^ half : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hhalf_sq u, Units.val_one]
    have hfac : (((u ^ half : Fˣ) : F) - 1) * (((u ^ half : Fˣ) : F) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hm1))
  have hneg_ne_one : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by linear_combination -h1
    exact two_cast_ne_zero_of_four_dvd F hq4 h2
  have hgen_sq : cyclicGrpGen 2 * cyclicGrpGen 2 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    decide
  exact
    { toFun := fun M ↦ if M.det ^ half = 1 then 1 else cyclicGrpGen 2
      map_one' := by simp
      map_mul' := fun A B ↦ by
        simp only [map_mul, mul_pow]
        rcases hhalf_pm A.det with hA | hA <;> rcases hhalf_pm B.det with hB | hB
        · simp [hA, hB]
        · simp [hA, hB, hneg_ne_one]
        · simp [hA, hB, hneg_ne_one]
        · simp [hA, hB, hneg_ne_one, hgen_sq] }

theorem dyadicOneSignHom_eq_one_iff (hq4 : 4 ∣ Fintype.card F - 1)
    (M : Matrix.GeneralLinearGroup (Fin 1) F) :
    dyadicOneSignHom F hq4 M = 1 ↔ M.det ^ ((Fintype.card F - 1) / 2) = 1 := by
  classical
  have hgen_ne : cyclicGrpGen 2 ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)
  change (if M.det ^ ((Fintype.card F - 1) / 2) = 1 then 1 else cyclicGrpGen 2) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false hgen_ne h

theorem dyadicOneSignHom_eq_gen_iff (hq4 : 4 ∣ Fintype.card F - 1)
    (M : Matrix.GeneralLinearGroup (Fin 1) F) :
    dyadicOneSignHom F hq4 M = cyclicGrpGen 2 ↔ M.det ^ ((Fintype.card F - 1) / 2) ≠ 1 := by
  classical
  have hgen_ne : (1 : CyclicGrp 2) ≠ cyclicGrpGen 2 := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrArg Multiplicative.toAdd h)
  change (if M.det ^ ((Fintype.card F - 1) / 2) = 1 then 1 else cyclicGrpGen 2) =
    cyclicGrpGen 2 ↔ _
  split_ifs with h
  · exact iff_of_false hgen_ne (not_not.mpr h)
  · exact iff_of_true rfl h

private lemma dyadicOneSignHom_comp_torus (hq4 : 4 ∣ Fintype.card F - 1) :
    (dyadicOneSignHom F hq4).comp (dyadicOneTorusHom F hq4 1) =
      (cyclicPowerHom (dyadicOneOrder F) 2 1
        (by rw [one_mul]; exact two_dvd_dyadicOneOrder F hq4)).comp
        (Pi.evalMonoidHom (fun _ : Fin 1 ↦ CyclicGrp (dyadicOneOrder F)) 0) := by
  classical
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have hgen_val : dyadicOneSignHom F hq4
      (dyadicOneTorusHom F hq4 1 (fun _ ↦ cyclicGrpGen (dyadicOneOrder F))) = cyclicGrpGen 2 := by
    have hdet : Matrix.GeneralLinearGroup.det
        (dyadicOneTorusHom F hq4 1 (fun _ ↦ cyclicGrpGen (dyadicOneOrder F))) =
        dyadicOnePrimUnit F hq4 := by
      apply Units.ext
      rw [dyadicOneTorusHom_eq_glDiagUnits]
      change Matrix.det (glDiagUnits _).1 = _
      rw [glDiagUnits_val, Matrix.det_diagonal]
      simp [dyadicOneCyclicHom_gen]
    dsimp only [dyadicOneSignHom]
    change (if Matrix.GeneralLinearGroup.det _ ^ ((Fintype.card F - 1) / 2) = 1 then
      1 else cyclicGrpGen 2) = cyclicGrpGen 2
    rw [hdet]
    have hneg_ne_one : (-1 : Fˣ) ≠ 1 := fun h ↦ by
      have h1 : (-1 : F) = 1 := congrArg Units.val h
      have h2 : (2 : F) = 0 := by linear_combination -h1
      exact two_cast_ne_zero_of_four_dvd F hq4 h2
    rcases dyadicOneOrder_dvd_card_sub_one F with ⟨m, hm⟩
    have hm_odd : ¬ 2 ∣ m := fun h2m ↦ by
      have hpow_dvd : 2 ^ (dyadicOneExp F + 1) ∣ Fintype.card F - 1 := by
        rw [hm, pow_succ]
        exact mul_dvd_mul_left (dyadicOneOrder F) h2m
      have hle := le_multiplicity_two_of_pow_dvd
        (by have := Fintype.one_lt_card (α := F); omega) hpow_dvd
      rw [← dyadicOneExp_eq] at hle
      omega
    have ha := two_le_dyadicOneExp F hq4
    have hhalf_eq : (Fintype.card F - 1) / 2 = 2 ^ (dyadicOneExp F - 1) * m := by
      have h2m : 2 * (2 ^ (dyadicOneExp F - 1) * m) = Fintype.card F - 1 := by
        rw [hm, dyadicOneOrder, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have hpow_neg : dyadicOnePrimUnit F hq4 ^ ((Fintype.card F - 1) / 2) = -1 := by
      rw [hhalf_eq, pow_mul, dyadicOnePrimUnit_half_pow F hq4]
      have hmod : m % 2 = 1 := by omega
      conv_lhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul, show (-1 : Fˣ) ^ 2 = 1 by simp, one_pow, one_mul, hmod, pow_one]
    rw [hpow_neg, ite_eq_right fun h ↦ absurd h hneg_ne_one]
  refine MonoidHom.ext fun t ↦ ?_
  have ht_eq : t = (fun _ : Fin 1 ↦ cyclicGrpGen (dyadicOneOrder F)) ^
      ZMod.val (Multiplicative.toAdd (t 0)) := by
    funext i; fin_cases i
    simp only [Pi.pow_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul]
    change Multiplicative.toAdd (t 0) =
      ((Multiplicative.toAdd (t 0)).val : ZMod (dyadicOneOrder F)) * (1 : ZMod (dyadicOneOrder F))
    rw [mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [MonoidHom.comp_apply, ht_eq, map_pow, map_pow, hgen_val]
  conv_rhs =>
    rw [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, ht_eq, Pi.pow_apply, map_pow,
      cyclicPowerHom_gen, pow_one]

/-- Rank-`1` base exterior class `dyadicOneBaseE ∈ H^1(GL (Fin 1) F; ZMod 2)` restricting on `T_1`
to `y_0`. -/
def dyadicOneBaseE (hq4 : 4 ∣ Fintype.card F - 1) :
    groupCohomology (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) 1 :=
  (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneSignHom F hq4)
    (cyclicRingY 2 2 (dvd_refl 2))) 1

theorem dyadicOneBaseE_ring_eq (hq4 : 4 ∣ Fintype.card F - 1) :
    DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
      1 (dyadicOneBaseE F hq4) =
    groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneSignHom F hq4)
      (cyclicRingY 2 2 (dvd_refl 2)) := by
  have h1 : ∀ x : groupCohomology (Rep.trivial (ZMod 2) (CyclicGrp 2) (ZMod 2)) 1,
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type)) 1
        ((groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneSignHom F hq4)
          (DirectSum.of _ 1 x)) 1) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneSignHom F hq4)
        (DirectSum.of _ 1 x) := fun x ↦ by
    rw [groupCohomology.cohomologyRingMap_of, DirectSum.of_eq_same]
  exact h1 _

theorem dyadicOneBaseE_res_torus (hq4 : 4 ∣ Fintype.card F - 1) :
    (torusCohomologyRingEquiv 2 (dyadicOneOrder F) 1
        (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 1)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
          1 (dyadicOneBaseE F hq4))) =
      PolyExtAlg.yGen (0 : Fin 1) := by
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) 1
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  change torE.symm _ = _
  rw [dyadicOneBaseE_ring_eq, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
    dyadicOneSignHom_comp_torus, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
    cohomologyRingMap_cyclicPowerHom_Y (n := dyadicOneOrder F) (m := 2) (d := 1)
      (h := by rw [one_mul]; exact two_dvd_dyadicOneOrder F hq4)
      (two_dvd_dyadicOneOrder F hq4) (dvd_refl 2)]
  simp only [Nat.cast_one, one_smul]
  rw [← torusCohomologyRingEquiv_yGen 2 (dyadicOneOrder F) 1
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4)) 0,
    torE.symm_apply_apply]

/-- Parabolic ring class `parabolicFst^*(e_1) * parabolicSnd^*(c_j)` in
`CohomologyRing (ZMod 2) (parabolicSubgroup F 1 N)`. -/
private def dyadicOneParabClass (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (parabolicSubgroup F 1 N) :=
  have h1N : 1 ≤ N := Nat.pos_of_ne_zero (by have := j.isLt; omega)
  let a₁ := groupCohomology.cohomologyRingMap (k := ZMod 2) (parabolicFst (F := F) h1N)
    (DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin 1) F) (ZMod 2)) m : Type))
      1 (dyadicOneBaseE F hq4))
  let a₂ := groupCohomology.cohomologyRingMap (k := ZMod 2) (parabolicSnd (F := F) h1N)
    (DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin (N - 1)) F) (ZMod 2)) m : Type))
      (2 * j.val) (dyadicOneRawC F hq4 (N - 1) j.val))
  a₁ * a₂

private lemma dyadicOneParabClass_homogeneous (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type))
      (2 * j.val + 1) (dyadicOneParabClass F hq4 N j (2 * j.val + 1)) =
      dyadicOneParabClass F hq4 N j := by
  dsimp only [dyadicOneParabClass]
  rw [groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of,
    DirectSum.of_mul_of]
  have hdeg : 1 + 2 * j.val = 2 * j.val + 1 := by omega
  have hcast : ∀ {u v : ℕ} (_h : u = v)
      (z : groupCohomology (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) u),
      DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type)) v
        ((DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (parabolicSubgroup F 1 N) (ZMod 2)) m : Type)) u z) v) =
        DirectSum.of _ u z := by
    rintro _ _ rfl z; rw [DirectSum.of_eq_same]
  exact hcast hdeg _

/-- All-rank exterior generator `e_{j+1} ∈ H^{2j+1}(GL_N(F); ZMod 2)` via parabolic corestriction
from `parabolicSubgroup F 1 N` when `4 ∣ q - 1`. -/
def dyadicOneEGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let d := 2 * j.val + 1
  DirectSum.of (fun m ↦ (groupCohomology
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) m : Type)) d
    (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
      (Rep.trivial (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod 2)) d
      (dyadicOneParabClass F hq4 N j d))

theorem dyadicOneEGen_deg (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) (d : ℕ)
    (hd : d ≠ 2 * j.val + 1) :
    dyadicOneEGen F hq4 N j d = 0 := by
  unfold dyadicOneEGen
  exact DirectSum.of_eq_of_ne _ _ _ hd

/-- **Exact Torus Restriction of `dyadicOneEGen N j`**: restricts on `T_N` to
`solomonHom (ZMod 2) N (PolyExtAlg.yGen j)` ON THE NOSE! -/
theorem dyadicOneEGen_res_torus (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    (torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
        (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))).symm
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
        (dyadicOneEGen F hq4 N j)) =
      solomonHom (ZMod 2) N (PolyExtAlg.yGen j) := by
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  change torE.symm _ = _
  have h1N : 1 ≤ N := Nat.pos_of_ne_zero (by have := j.isLt; omega)
  have hN_pos : 0 < N := h1N
  let n := dyadicOneOrder F
  let P := parabolicSubgroup F 1 N
  let T := (dyadicOneTorusHom F hq4 N).range
  let d := 2 * j.val + 1
  let eT : CyclicTorus n N ≃* T :=
    MulEquiv.ofBijective (dyadicOneTorusHom F hq4 N).rangeRestrict
      ⟨fun _ _ h ↦ dyadicOneTorusHom_injective F hq4 N (congrArg Subtype.val h),
        (dyadicOneTorusHom F hq4 N).rangeRestrict_surjective⟩
  let ι2 : CyclicGrp 2 →* CyclicGrp n := dyadicOneTwoIncl F hq4
  let g : Fin N → T := fun i ↦ eT (Pi.mulSingle i (ι2 (cyclicGrpGen 2)))
  let s : Fin N → Matrix.GeneralLinearGroup (Fin N) F := fun i ↦
    glPermMat (Equiv.swap ⟨0, hN_pos⟩ i)
  have hT_comm : ∀ a b : T, a * b = b * a := fun a b ↦ by
    rw [← eT.apply_symm_apply a, ← eT.apply_symm_apply b, ← map_mul eT, ← map_mul eT,
      mul_comm (eT.symm a)]
  have hg_pow : ∀ i : Fin N, (g i) ^ 2 = 1 := fun i ↦ by
    rw [← map_pow]
    have h1 : (Pi.mulSingle i (ι2 (cyclicGrpGen 2)) : CyclicTorus n N) ^ 2 = 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp only [Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply, ← map_pow]
        have h2 : cyclicGrpGen 2 ^ 2 = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [h2, map_one]
      · simp [Pi.mulSingle_eq_of_ne hki]
    rw [h1, map_one]
  have hgi_mulVec : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ((g i).1.1.mulVec v) k = if k = i then -(v k) else v k := fun i v k ↦ by
    change ((dyadicOneTorusHom F hq4 N (Pi.mulSingle i (ι2 (cyclicGrpGen 2)))).1.mulVec v) k = _
    rw [dyadicOneTorusHom_eq_glDiagUnits, glDiagUnits_val, Matrix.mulVec_diagonal]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, Pi.mulSingle_eq_same, ι2]
      rw [dyadicOneCyclicHom_twoIncl]
      have : Fact (1 < 2) := ⟨by decide⟩
      rw [show (Multiplicative.toAdd (cyclicGrpGen 2)).val = 1 from ZMod.val_one 2, pow_one]
      simp
    · simp [hki]
  have hblk_iff : ∀ (i : Fin N) (v : Fin N → F),
      v ∈ blockCoordSubspace F 1 N i.val ↔ ∀ k : Fin N, k ≠ i → v k = 0 := fun i v ↦ by
    rw [mem_blockCoordSubspace_iff]
    constructor
    · intro h k hk; exact h k (by intro hle; apply hk; apply Fin.ext; omega)
    · intro h k hk; exact h k (fun heq ↦ hk (by rw [heq]; omega))
  have hg_out : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ¬ (i.val * 1 ≤ k.val ∧ k.val < (i.val + 1) * 1) → ((g i).1.1.mulVec v) k = v k := by
    intro i v k hnot
    rw [hgi_mulVec i, ite_eq_right (fun heq ↦ hnot (by rw [heq]; omega))]
  have hg_in : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      (i.val * 1 ≤ k.val ∧ k.val < (i.val + 1) * 1) →
        ((g i).1.1.mulVec v) k =
          ((g i).1.1.mulVec (fun a ↦
            if i.val * 1 ≤ a.val ∧ a.val < (i.val + 1) * 1 then v a else 0)) k := by
    intro i v k hle
    have hki : k = i := Fin.ext (by omega)
    subst hki
    rw [hgi_mulVec k, hgi_mulVec k]; simp
  have hg_nofix : ∀ (i : Fin N) (v : Fin N → F),
      v ∈ blockCoordSubspace F 1 N i.val → v ≠ 0 → (g i).1.1.mulVec v ≠ v := by
    intro i v hv hv_ne hfix
    have hvi_ne : v i ≠ 0 := fun h0 ↦ hv_ne <| funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; exact h0
      · exact (hblk_iff i v).mp hv k hki
    have hki := congrFun hfix i
    rw [hgi_mulVec i, ite_eq_left rfl] at hki
    have h2v : (2 : F) * v i = 0 := by linear_combination -hki
    exact hvi_ne ((mul_eq_zero.mp h2v).resolve_left (two_cast_ne_zero_of_four_dvd F hq4))
  have hg_irred : ∀ (i : Fin N) (U : Submodule F (Fin N → F)),
      U ≤ blockCoordSubspace F 1 N i.val →
      (∀ v ∈ U, (g i).1.1.mulVec v ∈ U) →
      (∃ v ∈ U, v ≠ 0) → U = blockCoordSubspace F 1 N i.val := by
    intro i U hU _ ⟨v₀, hv₀U, hv₀_ne⟩
    have hv₀i : v₀ i ≠ 0 := fun h0 ↦ hv₀_ne <| funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; exact h0
      · exact (hblk_iff i v₀).mp (hU hv₀U) k hki
    refine le_antisymm hU fun w hw ↦ ?_
    have hw_eq : w = (w i * (v₀ i)⁻¹) • v₀ := funext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [mul_assoc, inv_mul_cancel₀ hv₀i]
      · rw [Pi.smul_apply, smul_eq_mul, (hblk_iff i w).mp hw k hki,
          (hblk_iff i v₀).mp (hU hv₀U) k hki, mul_zero]
    rw [hw_eq]
    exact U.smul_mem _ hv₀U
  have hs_mulVec : ∀ (i : Fin N) (v : Fin N → F) (k : Fin N),
      ((s i).1.mulVec v) k = v (Equiv.swap ⟨0, hN_pos⟩ i k) := fun i v k ↦ by
    dsimp only [s]
    rw [glPermMat_val, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (Equiv.swap ⟨0, hN_pos⟩ i k)]
    · simp [monomialMatrix_apply]
    · intro a _ ha
      have hne : k ≠ Equiv.swap ⟨0, hN_pos⟩ i a := fun h ↦
        ha (by rw [h, Equiv.swap_apply_self])
      simp [monomialMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs_map : ∀ (i : Fin N) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F 1 N i.val ↔ v ∈ stdCoordSubspace F 1 N := fun i v ↦ by
    rw [hblk_iff, mem_stdCoordSubspace_iff]
    simp_rw [hs_mulVec]
    constructor
    · intro h k hk
      have hne : Equiv.swap ⟨0, hN_pos⟩ i k ≠ i := fun heq ↦ by
        have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        have := congrArg Fin.val this; dsimp only at this; omega
      have h0 := h (Equiv.swap ⟨0, hN_pos⟩ i k) hne
      rwa [Equiv.swap_apply_self] at h0
    · intro h k hki
      apply h
      have hne0 : Equiv.swap ⟨0, hN_pos⟩ i k ≠ ⟨0, hN_pos⟩ := fun heq ↦ by
        have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hki this
      exact Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
  have hs_conj_tor : ∀ (i : Fin N) (t : CyclicTorus n N),
      (s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i =
        dyadicOneTorusHom F hq4 N (cyclicTorusPermHom n N (Equiv.swap ⟨0, hN_pos⟩ i) t) := by
    intro i t
    rw [dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits,
      glPermMat_conj_glDiagUnits]
    simp [cyclicTorusPermHom_apply]
  have hT_stab : ∀ (i : Fin N) (t : T), (s i)⁻¹ * t.1 * s i ∈ P := fun i t ↦ by
    have ht_eq : t.1 = dyadicOneTorusHom F hq4 N (eT.symm t) := by
      change t.1 = (eT (eT.symm t)).1; rw [eT.apply_symm_apply]
    rw [ht_eq, hs_conj_tor, dyadicOneTorusHom_eq_glDiagUnits, mem_parabolicSubgroup_iff]
    intro a b ha hb
    have hab : a ≠ b := fun h ↦ by subst h; omega
    simp [glDiagUnits_val, hab]
  have hcore := res_parabolic_corestriction_eq_sum (F := F) 2 le_rfl h1N (by simp) (by omega)
    T hT_comm g hg_pow hg_out hg_in hg_nofix hg_irred s hs_map hT_stab d
    (dyadicOneParabClass F hq4 N j d)
  have hfacT : dyadicOneTorusHom F hq4 N = T.subtype.comp eT.toMonoidHom := by ext t; rfl
  have hres_ring : groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
      (dyadicOneEGen F hq4 N j) =
      ∑ i : Fin N,
        groupCohomology.cohomologyRingMap (k := ZMod 2)
          ({ toFun := fun t : CyclicTorus n N ↦
              ⟨(s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i, hT_stab i (eT t)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : CyclicTorus n N →* P)
          (dyadicOneParabClass F hq4 N j) := by
    conv_lhs => rw [hfacT, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
    unfold dyadicOneEGen
    rw [groupCohomology.cohomologyRingMap_of]
    have hcongrT : groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
        (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d =
        groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
          (𝟙 (Rep.res T.subtype (Rep.trivial (ZMod 2) _ (ZMod 2)))) d :=
      groupCohomology.map_congr rfl rfl d
    have hval : groupCohomology.map (A := Rep.trivial (ZMod 2) _ (ZMod 2)) T.subtype
        (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
        (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
          (Rep.trivial (ZMod 2) _ (ZMod 2)) d (dyadicOneParabClass F hq4 N j d)) =
        ∑ i : Fin N,
          groupCohomology.map
            ({ toFun := fun t : T ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
               map_one' := Subtype.ext (by simp)
               map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
            (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
            (dyadicOneParabClass F hq4 N j d) := by
      refine ((ConcreteCategory.congr_hom hcongrT _).trans hcore).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) _
    change groupCohomology.cohomologyRingMap (k := ZMod 2) eT.toMonoidHom
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map T.subtype (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (TauCeti.groupCohomology.corestriction (parabolicSubgroup F 1 N)
            (Rep.trivial (ZMod 2) _ (ZMod 2)) d
            (dyadicOneParabClass F hq4 N j d)))) = _
    rw [hval, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let φ₁ : T →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    let φ₂ : CyclicTorus n N →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i, hT_stab i (eT t)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    have hL : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (dyadicOneParabClass F hq4 N j d)) =
        groupCohomology.cohomologyRingMap (k := ZMod 2) φ₁ (dyadicOneParabClass F hq4 N j) := by
      conv_rhs => rw [← dyadicOneParabClass_homogeneous F hq4 N j]
      exact (groupCohomology.cohomologyRingMap_of (k := ZMod 2) φ₁ d _).symm
    change groupCohomology.cohomologyRingMap (k := ZMod 2) eT.toMonoidHom
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) T (ZMod 2)) m : Type)) d
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial (ZMod 2) T (ZMod 2))) d
          (dyadicOneParabClass F hq4 N j d))) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) φ₂ (dyadicOneParabClass F hq4 N j)
    rw [hL, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    congr 1
  rw [hres_ring, map_sum]
  have hterm : ∀ i : Fin N,
      torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          ({ toFun := fun t : CyclicTorus n N ↦
              ⟨(s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i, hT_stab i (eT t)⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : CyclicTorus n N →* P)
          (dyadicOneParabClass F hq4 N j)) =
        PolyExtAlg.polyIncl
          (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)))
          * PolyExtAlg.yGen i := fun i ↦ by
    let φi : CyclicTorus n N →* P :=
      { toFun := fun t ↦ ⟨(s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i, hT_stab i (eT t)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    have hφi_val : ∀ t : CyclicTorus n N, (φi t).1 =
        (s i)⁻¹ * dyadicOneTorusHom F hq4 N t * s i := fun _ ↦ rfl
    let eval1 : CyclicTorus n N →* CyclicTorus n 1 :=
      MonoidHom.pi fun _ : Fin 1 ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) i
    have hfst_eq : (parabolicFst (F := F) h1N).comp φi =
        (dyadicOneTorusHom F hq4 1).comp eval1 := by
      ext t a b; fin_cases a; fin_cases b
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicFst_val_apply, hφi_val,
        hs_conj_tor, dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits]
      simp [glDiagUnits_val, eval1, cyclicTorusPermHom_apply]
    let embDrop : Fin (N - 1) ↪ Fin N :=
      ⟨fun k ↦ Equiv.swap ⟨0, hN_pos⟩ i ⟨k.val + 1, by have := k.isLt; omega⟩,
        fun a b hab ↦ Fin.ext <| by
          have := (Equiv.swap ⟨0, hN_pos⟩ i).injective hab
          have := congrArg Fin.val this; dsimp only at this; omega⟩
    let dropTor : CyclicTorus n N →* CyclicTorus n (N - 1) :=
      MonoidHom.pi fun k ↦ Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embDrop k)
    have hsnd_eq : (parabolicSnd (F := F) h1N).comp φi =
        (dyadicOneTorusHom F hq4 (N - 1)).comp dropTor := by
      ext t a b
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, parabolicSnd_val_apply, hφi_val,
        hs_conj_tor, dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits]
      by_cases hab : a = b
      · subst hab
        have hidx : (⟨1 + a.val, by have := a.isLt; omega⟩ : Fin N) =
            ⟨a.val + 1, by have := a.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        simp [glDiagUnits_val, dropTor, embDrop, cyclicTorusPermHom_apply]
        rfl
      · have hne : (⟨1 + a.val, by have := a.isLt; omega⟩ : Fin N) ≠
            ⟨1 + b.val, by have := b.isLt; omega⟩ := fun h ↦ hab (Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))
        simp [glDiagUnits_val, hab, hne]
    unfold dyadicOneParabClass
    rw [map_mul, map_mul, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hfst_eq,
      ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hsnd_eq,
      groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
      groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
    let tor1 := torusCohomologyRingEquiv 2 n 1 (two_dvd_dyadicOneOrder F hq4)
      (Or.inr (four_dvd_dyadicOneOrder F hq4))
    let torS := torusCohomologyRingEquiv 2 n (N - 1) (two_dvd_dyadicOneOrder F hq4)
      (Or.inr (four_dvd_dyadicOneOrder F hq4))
    have h1 : torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) eval1
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 1)
          (DirectSum.of _ 1 (dyadicOneBaseE F hq4)))) = PolyExtAlg.yGen i := by
      rw [← tor1.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 1) _),
        dyadicOneBaseE_res_torus F hq4, torusCohomologyRingEquiv_yGen,
        ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hce : (Pi.evalMonoidHom (fun _ : Fin 1 ↦ CyclicGrp n) 0).comp eval1 =
          Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) i := by ext t; rfl
      rw [hce, ← torusCohomologyRingEquiv_yGen 2 n N (two_dvd_dyadicOneOrder F hq4)
        (Or.inr (four_dvd_dyadicOneOrder F hq4)) i, torE.symm_apply_apply]
    have h2 : torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) dropTor
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 (N - 1))
          (DirectSum.of _ (2 * j.val) (dyadicOneRawC F hq4 (N - 1) j.val)))) =
        PolyExtAlg.polyIncl (MvPolynomial.rename embDrop
          (MvPolynomial.esymm (Fin (N - 1)) (ZMod 2) j.val)) := by
      rw [← torS.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 (N - 1)) _),
        dyadicOneRawC_res_torus F hq4 (N - 1) j.val]
      have hren : ∀ p : MvPolynomial (Fin (N - 1)) (ZMod 2),
          torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) dropTor
            (torS (PolyExtAlg.polyIncl p))) = PolyExtAlg.polyIncl (MvPolynomial.rename embDrop p) :=
        fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C a =>
            rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
              AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ k hp₁ =>
            rw [map_mul, map_mul, map_mul, map_mul, hp₁, map_mul, map_mul, MvPolynomial.rename_X]
            congr 1
            rw [← PolyExtAlg.xGen_eq_polyIncl, torusCohomologyRingEquiv_xGen,
              ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
            have hck : (Pi.evalMonoidHom (fun _ : Fin (N - 1) ↦ CyclicGrp n) k).comp dropTor =
                Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embDrop k) := by ext t; rfl
            rw [hck, ← torusCohomologyRingEquiv_xGen 2 n N (two_dvd_dyadicOneOrder F hq4)
              (Or.inr (four_dvd_dyadicOneOrder F hq4)) (embDrop k),
              torE.symm_apply_apply, PolyExtAlg.xGen_eq_polyIncl]
      exact hren _
    have hpd : MvPolynomial.rename embDrop (MvPolynomial.esymm (Fin (N - 1)) (ZMod 2) j.val) =
        MvPolynomial.pderiv i (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)) := by
      have hpd_formula :
          MvPolynomial.pderiv i (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)) =
            ∑ s ∈ (Finset.univ.erase i).powersetCard j.val, ∏ b ∈ s, MvPolynomial.X b := by
        unfold MvPolynomial.esymm; rw [map_sum]
        have hp : ∀ s : Finset (Fin N),
            MvPolynomial.pderiv i (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin N) (ZMod 2))) =
              if i ∈ s then ∏ b ∈ s.erase i, MvPolynomial.X b else 0 := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hbt ih =>
            rw [Finset.prod_insert hbt, MvPolynomial.pderiv_mul, ih]
            by_cases hbi : b = i
            · subst hbi; simp [hbt, Finset.erase_insert hbt]
            · rw [MvPolynomial.pderiv_X_of_ne hbi, zero_mul, zero_add]
              by_cases hit : i ∈ t
              · have hins : i ∈ insert b t := Finset.mem_insert_of_mem hit
                have hbt' : b ∉ t.erase i := fun h ↦ hbt (Finset.mem_of_mem_erase h)
                simp only [hit, hins, ↓reduceIte, Finset.erase_insert_of_ne hbi,
                  Finset.prod_insert hbt']
              · have hins : i ∉ insert b t := by simp [Ne.symm hbi, hit]
                simp [hit, hins]
        rw [Finset.sum_congr rfl fun s _ ↦ hp s, ← Finset.sum_filter]
        refine Finset.sum_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
            by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega⟩
        · intro s₁ hs₁ s₂ hs₂ hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq]
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          have hit : i ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
          exact ⟨insert i t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hit, ht.2]⟩,
            Finset.mem_insert_self i t⟩, Finset.erase_insert hit⟩
      rw [hpd_formula, MvPolynomial.esymm, map_sum]
      refine Finset.sum_bij (fun s _ ↦ s.map embDrop) ?_ ?_ ?_ (fun s _ ↦ by
        rw [map_prod, Finset.prod_map]
        exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X embDrop k)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs ⊢
        refine ⟨fun x hx ↦ ?_, by rw [Finset.card_map, hs.2]⟩
        rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) heq
        change Equiv.swap ⟨0, hN_pos⟩ i (Equiv.swap ⟨0, hN_pos⟩ i ⟨k.val + 1, _⟩) =
          Equiv.swap ⟨0, hN_pos⟩ i i at this
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        have := congrArg Fin.val this; dsimp only at this; omega
      · intro s₁ _ s₂ _ hEq; exact Finset.map_injective embDrop hEq
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        let t' : Finset (Fin (N - 1)) := Finset.univ.filter fun k ↦ embDrop k ∈ t
        have hmap : t'.map embDrop = t := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, t']
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hx
            have hxi : x ≠ i := (Finset.mem_erase.mp (ht.1 hx)).1
            set y := Equiv.swap ⟨0, hN_pos⟩ i x
            have hy_ne0 : y ≠ ⟨0, hN_pos⟩ := fun h0 ↦ hxi <| by
              have := congrArg (Equiv.swap ⟨0, hN_pos⟩ i) h0
              simpa [y] using this
            have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h0 ↦ hy_ne0 (Fin.ext h0)
            refine ⟨⟨y.val - 1, by have := y.isLt; omega⟩, ?_, ?_⟩
            · have hsub : embDrop ⟨y.val - 1, by have := y.isLt; omega⟩ = x := by
                change Equiv.swap ⟨0, hN_pos⟩ i ⟨y.val - 1 + 1, _⟩ = x
                have : (⟨y.val - 1 + 1, by have := y.isLt; omega⟩ : Fin N) = y :=
                  Fin.ext (by dsimp only; omega)
                rw [this]; simp [y]
              rwa [hsub]
            · change Equiv.swap ⟨0, hN_pos⟩ i ⟨y.val - 1 + 1, _⟩ = x
              have : (⟨y.val - 1 + 1, by have := y.isLt; omega⟩ : Fin N) = y :=
                Fin.ext (by dsimp only; omega)
              rw [this]; simp [y]
        exact ⟨t', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← Finset.card_map embDrop, hmap, ht.2]⟩, hmap⟩
    rw [h1, h2, hpd, PolyExtAlg.mul_polyIncl]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hpb_y : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.yGen j) =
      PolyExtAlg.yGen j := by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff]
    split_ifs <;> simp
  rw [solomonHom_apply, hpb_y, PolyExtAlg.extMap_yGen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [esymmJacobian_apply]

end DyadicOneExterior

end PaperLib.Algebra.KTheory.QuillenFiniteField
