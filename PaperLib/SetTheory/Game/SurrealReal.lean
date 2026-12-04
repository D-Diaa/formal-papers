module

public import PaperLib.SetTheory.Game.OmegaSignExpansion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Embedding and Archimedean Omega-Valuation on Surreal Numbers

This module constructs Conway's canonical ordered ring embedding `ofReal : ℝ →+* Surreal.{u}` of
the real numbers into the surreal field over an arbitrary universe `u`, establishes real
Archimedean `ω`-dominance, and constructs Conway's Archimedean `ω`-valuation `omegaVal` and
leading real coefficient `leadingReal` on positive surreal numbers.

## Main definitions

* `PaperLib.SetTheory.Surreal.realPGame`: dyadic-cut pre-game associated to a real number `r : ℝ`.
* `PaperLib.SetTheory.Surreal.ofReal`: canonical ring homomorphism `ℝ →+* SetTheory.Surreal.{u}`.
* `PaperLib.SetTheory.Surreal.IsAppreciablePos`: predicate that a surreal number lies in `[n⁻¹, n]`
  for some integer `n ≥ 1`.
* `PaperLib.SetTheory.Surreal.omegaVal`: Conway's Archimedean `ω`-valuation on positive surreals.
* `PaperLib.SetTheory.Surreal.leadingReal`: leading positive real coefficient of a positive surreal.

## Main results

* `PaperLib.SetTheory.Surreal.ofReal_strictMono`: `ofReal` is strictly monotone.
* `PaperLib.SetTheory.Surreal.ofReal_mul_omegaMap_lt_of_lt`: `ofReal r * ω^x < ω^y` for `x < y`.
* `PaperLib.SetTheory.Surreal.existsUnique_omegaVal`: existence and uniqueness of `omegaVal`.
* `PaperLib.SetTheory.Surreal.exists_leading_monomial`: leading real `ω`-monomial extraction on
  nonzero surreal numbers.

## References

* [J. H. Conway, *On Numbers and Games*][conway2001]
* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace PaperLib.SetTheory.Surreal

private theorem surreal_mul_lt_mul_of_pos_left {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

private theorem surreal_mul_lt_mul_of_pos_right {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [← sub_pos, ← sub_mul]; exact mul_pos (sub_pos.mpr h) hc

private theorem surreal_mul_le_mul_of_nonneg_left {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

private theorem surreal_mul_le_mul_of_nonneg_right {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [← sub_nonneg, ← sub_mul]; exact mul_nonneg (sub_nonneg.mpr h) hc

private theorem surreal_mul_le_mul {a b c d : _root_.SetTheory.Surreal.{u}}
    (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  (surreal_mul_le_mul_of_nonneg_right hab hc).trans (surreal_mul_le_mul_of_nonneg_left hcd hb)

private theorem surreal_mul_left_cancel {a b c : _root_.SetTheory.Surreal.{u}}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (a⁻¹ * ·) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, one_mul] at h1

private theorem mk_eq_of_pgame_equiv {X Y : _root_.SetTheory.PGame.{u}}
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (h1 : X ≤ Y) (h2 : Y ≤ X) :
    _root_.SetTheory.Surreal.mk X = _root_.SetTheory.Surreal.mk Y :=
  _root_.SetTheory.Surreal.mk_eq_mk.mpr (_root_.SetTheory.PGame.equiv_iff_le_and_ge.mpr ⟨h1, h2⟩)

private theorem lf_of_mk_lt_mk {X Y : _root_.SetTheory.PGame.{u}}
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (h : _root_.SetTheory.Surreal.mk X < _root_.SetTheory.Surreal.mk Y) :
    _root_.SetTheory.PGame.LF X Y :=
  _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr (_root_.SetTheory.Surreal.mk_lt_mk.mp h)

private theorem surreal_mk_congr {X Y : _root_.SetTheory.PGame.{u}}
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (h : X = Y) : _root_.SetTheory.Surreal.mk X = _root_.SetTheory.Surreal.mk Y := by
  subst h; rfl

/-! ### 1. Dyadic Rational Cast Compatibility and Density -/

private theorem ofIntWithPrec_add_self (z : ℤ) (m : ℕ) :
    Dyadic.ofIntWithPrec z (Nat.cast (m + 1)) + Dyadic.ofIntWithPrec z (Nat.cast (m + 1)) =
      Dyadic.ofIntWithPrec z m := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  have h1 : (-(Nat.cast (m + 1) : ℤ)) = -(m : ℤ) + (-1 : ℤ) := by push_cast; omega
  rw [h1, ← mul_two, mul_assoc,
    show (2 : ℚ) ^ (-(m : ℤ) + (-1 : ℤ)) * 2 = (2 : ℚ) ^ (-(m : ℤ)) by
      rw [zpow_add₀ (by norm_num), zpow_neg_one, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]]

private theorem two_pow_mul_toSurreal_ofIntWithPrec (z : ℤ) :
    ∀ m : ℕ, (2 : _root_.SetTheory.Surreal.{u}) ^ m *
      Dyadic.toSurreal.{u} (Dyadic.ofIntWithPrec z m) = (z : _root_.SetTheory.Surreal.{u})
  | 0 => by
    have h0 : Dyadic.ofIntWithPrec z (0 : ℕ) = (z : Dyadic) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_intCast]
      simp
    rw [pow_zero, one_mul, h0, Dyadic.toSurreal_intCast]
  | m + 1 => by
    rw [pow_succ, mul_assoc, two_mul, ← map_add, ofIntWithPrec_add_self,
      two_pow_mul_toSurreal_ofIntWithPrec z m]

private theorem dyadic_eq_ofIntWithPrec (d : Dyadic) :
    d = Dyadic.ofIntWithPrec d.toRat.num d.denExp := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  nth_rw 1 [← Rat.num_div_den d.toRat]
  rw [Dyadic.toRat_den_eq_two_pow_denExp, div_eq_mul_inv, zpow_neg, zpow_natCast]
  push_cast
  rfl

private theorem dyadic_toSurreal_eq_ratCast (d : Dyadic) :
    Dyadic.toSurreal.{u} d = (d.toRat : _root_.SetTheory.Surreal.{u}) := by
  have hd : d = Dyadic.ofIntWithPrec d.toRat.num d.denExp := dyadic_eq_ofIntWithPrec d
  have hmul := two_pow_mul_toSurreal_ofIntWithPrec.{u} d.toRat.num d.denExp
  rw [← hd] at hmul
  have h2ne : (2 : _root_.SetTheory.Surreal.{u}) ^ d.denExp ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv : Dyadic.toSurreal.{u} d =
      (d.toRat.num : _root_.SetTheory.Surreal.{u}) /
        (2 : _root_.SetTheory.Surreal.{u}) ^ d.denExp := by
    rw [eq_div_iff h2ne, mul_comm]
    exact hmul
  rw [hdiv]
  have hrat : (d.toRat : _root_.SetTheory.Surreal.{u}) =
      (d.toRat.num : _root_.SetTheory.Surreal.{u}) /
        (2 : _root_.SetTheory.Surreal.{u}) ^ d.denExp := by
    conv_lhs => rw [← Rat.num_div_den d.toRat, Dyadic.toRat_den_eq_two_pow_denExp]
    push_cast
    rfl
  exact hrat.symm

private theorem dyadic_lt_iff_toRat_real_lt {a b : Dyadic} :
    a < b ↔ (a.toRat : ℝ) < (b.toRat : ℝ) := by
  rw [← Dyadic.toSurreal_lt_iff.{0}, dyadic_toSurreal_eq_ratCast, dyadic_toSurreal_eq_ratCast,
    Rat.cast_lt, Rat.cast_lt]

private theorem exists_dyadic_btwn {a b : ℝ} (hab : a < b) :
    ∃ d : Dyadic, a < (d.toRat : ℝ) ∧ (d.toRat : ℝ) < b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (b - a))
  have h2m_gt : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
  have h1 : 1 / (b - a) < (2 : ℝ) ^ m := hm.trans h2m_gt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hgap : 1 < (b - a) * (2 : ℝ) ^ m := by
    rw [mul_comm]; exact (div_lt_iff₀ hpos).mp h1
  let z : ℤ := ⌊a * (2 : ℝ) ^ m⌋ + 1
  have hz_gt : a * (2 : ℝ) ^ m < (z : ℝ) := by
    dsimp [z]; push_cast; exact Int.lt_floor_add_one _
  have hz_lt : (z : ℝ) < b * (2 : ℝ) ^ m := by
    have hfl : (⌊a * (2 : ℝ) ^ m⌋ : ℝ) ≤ a * (2 : ℝ) ^ m := Int.floor_le _
    dsimp [z]; push_cast; linarith
  refine ⟨Dyadic.ofIntWithPrec z m, ?_, ?_⟩
  · rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    push_cast
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ h2pos]
    exact hz_gt
  · rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    push_cast
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ h2pos]
    exact hz_lt

/-! ### 2. Canonical Real Embedding into `SetTheory.Surreal.{u}` -/

/-- Conway's dyadic-cut pre-game `realPGame r` for `r : ℝ` in universe `u`. -/
noncomputable def realPGame (r : ℝ) : _root_.SetTheory.PGame.{u} :=
  _root_.SetTheory.PGame.mk
    (ULift.{u} {d : Dyadic // (d.toRat : ℝ) < r})
    (ULift.{u} {d : Dyadic // r < (d.toRat : ℝ)})
    (fun i ↦ i.down.1.toPGame)
    (fun j ↦ j.down.1.toPGame)

/-- Every dyadic-cut pre-game `realPGame r` is numeric. -/
instance instIsNumericRealPGame (r : ℝ) : _root_.SetTheory.PGame.IsNumeric (realPGame.{u} r) := by
  refine _root_.SetTheory.PGame.isNumeric_mk_iff.mpr
    ⟨fun i j ↦ ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  rw [Dyadic.toPGame_lt_iff, dyadic_lt_iff_toRat_real_lt]
  exact i.down.2.trans j.down.2

private noncomputable def ofRealAux (r : ℝ) : _root_.SetTheory.Surreal.{u} :=
  _root_.SetTheory.Surreal.mk (realPGame.{u} r)

private theorem mk_realPGame (r : ℝ) :
    _root_.SetTheory.Surreal.mk (realPGame.{u} r) = ofRealAux.{u} r := rfl

private theorem mk_realPGame_moveLeft (r : ℝ) (i : (realPGame.{u} r).LeftMoves) :
    _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveLeft i) =
      Dyadic.toSurreal.{u} i.down.1 :=
  Dyadic.surrealMk_toPGame i.down.1

private theorem mk_realPGame_moveRight (r : ℝ) (j : (realPGame.{u} r).RightMoves) :
    _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveRight j) =
      Dyadic.toSurreal.{u} j.down.1 :=
  Dyadic.surrealMk_toPGame j.down.1

private theorem ofRealAux_dyadic (d : Dyadic) :
    ofRealAux.{u} (d.toRat : ℝ) = Dyadic.toSurreal.{u} d := by
  dsimp [ofRealAux]
  rw [← Dyadic.surrealMk_toPGame]
  refine mk_eq_of_pgame_equiv ?_ ?_
  · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · change _root_.SetTheory.PGame.LF (i.down.1.toPGame : _root_.SetTheory.PGame.{u}) d.toPGame
      rw [_root_.SetTheory.PGame.IsNumeric.lf_iff_lt, Dyadic.toPGame_lt_iff,
        dyadic_lt_iff_toRat_real_lt]
      exact i.down.2
    · obtain ⟨d', hd'⟩ := Dyadic.exists_toPGame_eq_of_isOption
        (_root_.SetTheory.PGame.isOption_moveRight d.toPGame j)
      have hlt : (d.toPGame : _root_.SetTheory.PGame.{u}) < d'.toPGame := by
        rw [hd']; exact _root_.SetTheory.PGame.IsNumeric.lt_moveRight d.toPGame j
      have hdr : (d.toRat : ℝ) < (d'.toRat : ℝ) :=
        dyadic_lt_iff_toRat_real_lt.mp (Dyadic.toPGame_lt_iff.mp hlt)
      let j₀ : (realPGame.{u} (d.toRat : ℝ)).RightMoves := ULift.up ⟨d', hdr⟩
      have hmove : (realPGame.{u} (d.toRat : ℝ)).moveRight j₀ = d'.toPGame := rfl
      rw [← hd', ← hmove, _root_.SetTheory.PGame.IsNumeric.lf_iff_lt]
      exact _root_.SetTheory.PGame.IsNumeric.lt_moveRight _ j₀
  · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
    · obtain ⟨d', hd'⟩ := Dyadic.exists_toPGame_eq_of_isOption
        (_root_.SetTheory.PGame.isOption_moveLeft d.toPGame i)
      have hlt : (d'.toPGame : _root_.SetTheory.PGame.{u}) < d.toPGame := by
        rw [hd']; exact _root_.SetTheory.PGame.IsNumeric.moveLeft_lt d.toPGame i
      have hdr : (d'.toRat : ℝ) < (d.toRat : ℝ) :=
        dyadic_lt_iff_toRat_real_lt.mp (Dyadic.toPGame_lt_iff.mp hlt)
      let i₀ : (realPGame.{u} (d.toRat : ℝ)).LeftMoves := ULift.up ⟨d', hdr⟩
      have hmove : (realPGame.{u} (d.toRat : ℝ)).moveLeft i₀ = d'.toPGame := rfl
      rw [← hd', ← hmove, _root_.SetTheory.PGame.IsNumeric.lf_iff_lt]
      exact _root_.SetTheory.PGame.IsNumeric.moveLeft_lt _ i₀
    · change _root_.SetTheory.PGame.LF d.toPGame (j.down.1.toPGame : _root_.SetTheory.PGame.{u})
      rw [_root_.SetTheory.PGame.IsNumeric.lf_iff_lt, Dyadic.toPGame_lt_iff,
        dyadic_lt_iff_toRat_real_lt]
      exact j.down.2

private theorem dyadic_lt_ofRealAux {d : Dyadic} {r : ℝ} (h : (d.toRat : ℝ) < r) :
    Dyadic.toSurreal.{u} d < ofRealAux.{u} r := by
  let i : (realPGame.{u} r).LeftMoves := ULift.up ⟨d, h⟩
  rw [← Dyadic.surrealMk_toPGame]
  exact _root_.SetTheory.Surreal.mk_lt_mk.mpr
    (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt (realPGame.{u} r) i)

private theorem ofRealAux_lt_dyadic {r : ℝ} {d : Dyadic} (h : r < (d.toRat : ℝ)) :
    ofRealAux.{u} r < Dyadic.toSurreal.{u} d := by
  let j : (realPGame.{u} r).RightMoves := ULift.up ⟨d, h⟩
  rw [← Dyadic.surrealMk_toPGame]
  exact _root_.SetTheory.Surreal.mk_lt_mk.mpr
    (_root_.SetTheory.PGame.IsNumeric.lt_moveRight (realPGame.{u} r) j)

private theorem ofRealAux_strictMono : StrictMono (ofRealAux.{u}) := by
  intro r s hrs
  obtain ⟨d, hdr, hds⟩ := exists_dyadic_btwn hrs
  exact (ofRealAux_lt_dyadic hdr).trans (dyadic_lt_ofRealAux hds)

private theorem ofRealAux_zero : ofRealAux.{u} 0 = 0 := by
  simpa using ofRealAux_dyadic.{u} 0

private theorem ofRealAux_one : ofRealAux.{u} 1 = 1 := by
  simpa using ofRealAux_dyadic.{u} 1

private theorem ofRealAux_add (r s : ℝ) :
    ofRealAux.{u} (r + s) = ofRealAux.{u} r + ofRealAux.{u} s := by
  dsimp [ofRealAux]
  rw [← _root_.SetTheory.Surreal.mk_add]
  refine mk_eq_of_pgame_equiv ?_ ?_
  · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_)
      (_root_.SetTheory.PGame.forall_rightMoves_add.mpr ⟨fun j₁ ↦ ?_, fun j₂ ↦ ?_⟩)
    · obtain ⟨d₁, _, hd₁R⟩ := exists_dyadic_btwn (sub_lt_iff_lt_add.mpr i.down.2)
      let i₁ : (realPGame.{u} r).LeftMoves := ULift.up ⟨d₁, hd₁R⟩
      have hsub : ((i.down.1 - d₁).toRat : ℝ) < s := by
        rw [Dyadic.toRat_sub]; push_cast; linarith
      have hlt : Dyadic.toSurreal.{u} i.down.1 < Dyadic.toSurreal.{u} d₁ + ofRealAux.{u} s := by
        have h1 := dyadic_lt_ofRealAux.{u} hsub
        have h2 : Dyadic.toSurreal.{u} i.down.1 =
            Dyadic.toSurreal.{u} d₁ + Dyadic.toSurreal.{u} (i.down.1 - d₁) := by
          rw [← map_add, add_sub_cancel]
        rw [h2]; exact add_lt_add_right h1 _
      have hmv : (realPGame.{u} r + realPGame.{u} s).moveLeft
          (_root_.SetTheory.PGame.toLeftMovesAdd.symm (Sum.inl i₁)) =
          (realPGame.{u} r).moveLeft i₁ + realPGame.{u} s := by simp
      refine _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (lt_trans (_root_.SetTheory.Surreal.mk_lt_mk.mp ?_)
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt (realPGame.{u} r + realPGame.{u} s)
            (_root_.SetTheory.PGame.toLeftMovesAdd.symm (Sum.inl i₁))))
      rw [mk_realPGame_moveLeft, surreal_mk_congr hmv,
        _root_.SetTheory.Surreal.mk_add, mk_realPGame_moveLeft, mk_realPGame]
      exact hlt
    · rw [_root_.SetTheory.PGame.add_moveRight_inl]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_add, mk_realPGame, mk_realPGame_moveRight, mk_realPGame]
      obtain ⟨d₂, _, hd₂R⟩ := exists_dyadic_btwn
        (show r + s - (j₁.down.1.toRat : ℝ) < s by linarith [j₁.down.2])
      have hsum : r + s < ((j₁.down.1 + d₂).toRat : ℝ) := by
        rw [Dyadic.toRat_add]; push_cast; linarith
      exact (ofRealAux_lt_dyadic.{u} hsum).trans
        (by rw [map_add]; exact add_lt_add_right (dyadic_lt_ofRealAux.{u} hd₂R) _)
    · rw [_root_.SetTheory.PGame.add_moveRight_inr]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_add, mk_realPGame, mk_realPGame, mk_realPGame_moveRight]
      obtain ⟨d₁, _, hd₁R⟩ := exists_dyadic_btwn
        (show r + s - (j₂.down.1.toRat : ℝ) < r by linarith [j₂.down.2])
      have hsum : r + s < ((d₁ + j₂.down.1).toRat : ℝ) := by
        rw [Dyadic.toRat_add]; push_cast; linarith
      exact (ofRealAux_lt_dyadic.{u} hsum).trans
        (by rw [map_add]; exact add_lt_add_left (dyadic_lt_ofRealAux.{u} hd₁R) _)
  · refine _root_.SetTheory.PGame.le_of_forall_lf
      (_root_.SetTheory.PGame.forall_leftMoves_add.mpr ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩)
      (fun j ↦ ?_)
    · rw [_root_.SetTheory.PGame.add_moveLeft_inl]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_add, mk_realPGame_moveLeft, mk_realPGame, mk_realPGame]
      obtain ⟨d₂, hd₂L, _⟩ := exists_dyadic_btwn
        (show s < r + s - (i₁.down.1.toRat : ℝ) by linarith [i₁.down.2])
      have hsum : ((i₁.down.1 + d₂).toRat : ℝ) < r + s := by
        rw [Dyadic.toRat_add]; push_cast; linarith
      exact (add_lt_add_right (ofRealAux_lt_dyadic.{u} hd₂L) _).trans
        (by rw [← map_add]; exact dyadic_lt_ofRealAux.{u} hsum)
    · rw [_root_.SetTheory.PGame.add_moveLeft_inr]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_add, mk_realPGame, mk_realPGame_moveLeft, mk_realPGame]
      obtain ⟨d₁, hd₁L, _⟩ := exists_dyadic_btwn
        (show r < r + s - (i₂.down.1.toRat : ℝ) by linarith [i₂.down.2])
      have hsum : ((d₁ + i₂.down.1).toRat : ℝ) < r + s := by
        rw [Dyadic.toRat_add]; push_cast; linarith
      exact (add_lt_add_left (ofRealAux_lt_dyadic.{u} hd₁L) _).trans
        (by rw [← map_add]; exact dyadic_lt_ofRealAux.{u} hsum)
    · obtain ⟨d₁, hd₁L, _⟩ := exists_dyadic_btwn
        (show r < (j.down.1.toRat : ℝ) - s by linarith [j.down.2])
      let j₁ : (realPGame.{u} r).RightMoves := ULift.up ⟨d₁, hd₁L⟩
      have hsub : s < ((j.down.1 - d₁).toRat : ℝ) := by
        rw [Dyadic.toRat_sub]; push_cast; linarith
      have hlt : Dyadic.toSurreal.{u} d₁ + ofRealAux.{u} s < Dyadic.toSurreal.{u} j.down.1 := by
        have h1 := ofRealAux_lt_dyadic.{u} hsub
        have h2 : Dyadic.toSurreal.{u} j.down.1 =
            Dyadic.toSurreal.{u} d₁ + Dyadic.toSurreal.{u} (j.down.1 - d₁) := by
          rw [← map_add, add_sub_cancel]
        rw [h2]; exact add_lt_add_right h1 _
      have hmv : (realPGame.{u} r + realPGame.{u} s).moveRight
          (_root_.SetTheory.PGame.toRightMovesAdd.symm (Sum.inl j₁)) =
          (realPGame.{u} r).moveRight j₁ + realPGame.{u} s := by simp
      refine _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (lt_trans (_root_.SetTheory.PGame.IsNumeric.lt_moveRight (realPGame.{u} r + realPGame.{u} s)
          (_root_.SetTheory.PGame.toRightMovesAdd.symm (Sum.inl j₁)))
          (_root_.SetTheory.Surreal.mk_lt_mk.mp ?_))
      rw [surreal_mk_congr hmv, _root_.SetTheory.Surreal.mk_add,
        mk_realPGame_moveRight, mk_realPGame, mk_realPGame_moveRight]
      exact hlt

private noncomputable def ofRealAddHom : ℝ →+ _root_.SetTheory.Surreal.{u} where
  toFun := ofRealAux.{u}
  map_zero' := ofRealAux_zero.{u}
  map_add' := ofRealAux_add.{u}

private theorem two_pow_mul_ofRealAux_div (s : ℝ) :
    ∀ m : ℕ, (2 : _root_.SetTheory.Surreal.{u}) ^ m *
      ofRealAux.{u} (s / (2 : ℝ) ^ m) = ofRealAux.{u} s
  | 0 => by simp
  | m + 1 => by
    have hhalf : s / (2 : ℝ) ^ (m + 1) + s / (2 : ℝ) ^ (m + 1) = s / (2 : ℝ) ^ m := by
      rw [pow_succ]; ring
    rw [pow_succ, mul_assoc, two_mul, ← ofRealAux_add, hhalf, two_pow_mul_ofRealAux_div s m]

private theorem ofRealAux_dyadic_mul (d : Dyadic) (s : ℝ) :
    ofRealAux.{u} ((d.toRat : ℝ) * s) = Dyadic.toSurreal.{u} d * ofRealAux.{u} s := by
  let m := d.denExp
  let z := d.toRat.num
  have hd : d = Dyadic.ofIntWithPrec z m := dyadic_eq_ofIntWithPrec d
  have hds : (d.toRat : ℝ) * s = ((z : ℝ) * s) / (2 : ℝ) ^ m := by
    nth_rw 1 [hd]
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    push_cast
    rw [zpow_neg, zpow_natCast]
    ring
  have hz : ofRealAux.{u} ((z : ℝ) * s) =
      (z : _root_.SetTheory.Surreal.{u}) * ofRealAux.{u} s := by
    rw [← zsmul_eq_mul, show ofRealAux.{u} (z • s) = ofRealAddHom.{u} (z • s) from rfl,
      map_zsmul, zsmul_eq_mul]
    rfl
  have h1 := two_pow_mul_ofRealAux_div.{u} ((z : ℝ) * s) m
  rw [← hds, hz, ← two_pow_mul_toSurreal_ofIntWithPrec.{u} z m, ← hd, mul_assoc] at h1
  exact surreal_mul_left_cancel (pow_ne_zero m (by norm_num)) h1

private theorem ofRealAux_mul_move_eq (r s : ℝ) (d₁ d₂ : Dyadic) :
    Dyadic.toSurreal.{u} d₁ * ofRealAux.{u} s + ofRealAux.{u} r * Dyadic.toSurreal.{u} d₂ -
      Dyadic.toSurreal.{u} d₁ * Dyadic.toSurreal.{u} d₂ =
      ofRealAux.{u} (r * s - (r - (d₁.toRat : ℝ)) * (s - (d₂.toRat : ℝ))) := by
  have hsub : ∀ a b : ℝ, ofRealAux.{u} (a - b) = ofRealAux.{u} a - ofRealAux.{u} b :=
    map_sub ofRealAddHom.{u}
  have h1 : ofRealAux.{u} ((d₁.toRat : ℝ) * s) = Dyadic.toSurreal.{u} d₁ * ofRealAux.{u} s :=
    ofRealAux_dyadic_mul.{u} d₁ s
  have h2 : ofRealAux.{u} (r * (d₂.toRat : ℝ)) = ofRealAux.{u} r * Dyadic.toSurreal.{u} d₂ := by
    rw [mul_comm r, ofRealAux_dyadic_mul.{u} d₂ r, mul_comm]
  have h3 : ofRealAux.{u} ((d₁.toRat : ℝ) * (d₂.toRat : ℝ)) =
      Dyadic.toSurreal.{u} d₁ * Dyadic.toSurreal.{u} d₂ := by
    rw [ofRealAux_dyadic_mul.{u} d₁ (d₂.toRat : ℝ), ofRealAux_dyadic]
  have hring : r * s - (r - (d₁.toRat : ℝ)) * (s - (d₂.toRat : ℝ)) =
      ((d₁.toRat : ℝ) * s + r * (d₂.toRat : ℝ)) - (d₁.toRat : ℝ) * (d₂.toRat : ℝ) := by ring
  rw [hring, hsub, ofRealAux_add, h1, h2, h3]

private theorem ofRealAux_mul (r s : ℝ) :
    ofRealAux.{u} (r * s) = ofRealAux.{u} r * ofRealAux.{u} s := by
  dsimp [ofRealAux]
  rw [← _root_.SetTheory.Surreal.mk_mul]
  refine mk_eq_of_pgame_equiv ?_ ?_
  · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_)
      (_root_.SetTheory.PGame.forall_rightMoves_mul.mpr ⟨fun i₁ j₂ ↦ ?_, fun j₁ i₂ ↦ ?_⟩)
    · let δ := r * s - (i.down.1.toRat : ℝ)
      have hδ : 0 < δ := sub_pos.mpr i.down.2
      obtain ⟨d₁, hd₁L, hd₁R⟩ := exists_dyadic_btwn (show r - 1 < r by linarith)
      obtain ⟨d₂, hd₂L, hd₂R⟩ := exists_dyadic_btwn (show s - δ / 2 < s by linarith)
      let i₁ : (realPGame.{u} r).LeftMoves := ULift.up ⟨d₁, hd₁R⟩
      let i₂ : (realPGame.{u} s).LeftMoves := ULift.up ⟨d₂, hd₂R⟩
      have hprod : (r - (d₁.toRat : ℝ)) * (s - (d₂.toRat : ℝ)) < δ := by
        nlinarith [show 0 < r - (d₁.toRat : ℝ) by linarith,
          show r - (d₁.toRat : ℝ) < 1 by linarith,
          show 0 < s - (d₂.toRat : ℝ) by linarith,
          show s - (d₂.toRat : ℝ) < δ / 2 by linarith]
      have hlt_real : (i.down.1.toRat : ℝ) <
          r * s - (r - (d₁.toRat : ℝ)) * (s - (d₂.toRat : ℝ)) := by dsimp [δ] at hprod; linarith
      have hmv : (realPGame.{u} r * realPGame.{u} s).moveLeft
          (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inl (i₁, i₂))) =
          (realPGame.{u} r).moveLeft i₁ * realPGame.{u} s +
            realPGame.{u} r * (realPGame.{u} s).moveLeft i₂ -
            (realPGame.{u} r).moveLeft i₁ * (realPGame.{u} s).moveLeft i₂ := by simp
      refine _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (lt_trans (_root_.SetTheory.Surreal.mk_lt_mk.mp ?_)
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt (realPGame.{u} r * realPGame.{u} s)
            (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inl (i₁, i₂)))))
      rw [mk_realPGame_moveLeft, surreal_mk_congr hmv,
        _root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, mk_realPGame_moveLeft, mk_realPGame_moveLeft,
        mk_realPGame, mk_realPGame, ofRealAux_mul_move_eq, ← ofRealAux_dyadic]
      exact ofRealAux_strictMono.{u} hlt_real
    · rw [_root_.SetTheory.PGame.mul_moveRight_inl]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, mk_realPGame, mk_realPGame_moveLeft,
        mk_realPGame_moveRight, mk_realPGame, mk_realPGame, ofRealAux_mul_move_eq]
      refine ofRealAux_strictMono.{u} ?_
      have h1 : 0 < r - (i₁.down.1.toRat : ℝ) := sub_pos.mpr i₁.down.2
      have h2 : s - (j₂.down.1.toRat : ℝ) < 0 := sub_neg.mpr j₂.down.2
      nlinarith [mul_neg_of_pos_of_neg h1 h2]
    · rw [_root_.SetTheory.PGame.mul_moveRight_inr]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, mk_realPGame, mk_realPGame_moveRight,
        mk_realPGame_moveLeft, mk_realPGame, mk_realPGame, ofRealAux_mul_move_eq]
      refine ofRealAux_strictMono.{u} ?_
      have h1 : r - (j₁.down.1.toRat : ℝ) < 0 := sub_neg.mpr j₁.down.2
      have h2 : 0 < s - (i₂.down.1.toRat : ℝ) := sub_pos.mpr i₂.down.2
      nlinarith [mul_neg_of_neg_of_pos h1 h2]
  · refine _root_.SetTheory.PGame.le_of_forall_lf
      (_root_.SetTheory.PGame.forall_leftMoves_mul.mpr ⟨fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩)
      (fun j ↦ ?_)
    · rw [_root_.SetTheory.PGame.mul_moveLeft_inl]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, mk_realPGame, mk_realPGame_moveLeft,
        mk_realPGame_moveLeft, mk_realPGame, mk_realPGame, ofRealAux_mul_move_eq]
      exact ofRealAux_strictMono.{u} (by
        nlinarith [mul_pos (sub_pos.mpr i₁.down.2) (sub_pos.mpr i₂.down.2)])
    · rw [_root_.SetTheory.PGame.mul_moveLeft_inr]; refine lf_of_mk_lt_mk ?_
      rw [_root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, mk_realPGame, mk_realPGame_moveRight,
        mk_realPGame_moveRight, mk_realPGame, mk_realPGame, ofRealAux_mul_move_eq]
      exact ofRealAux_strictMono.{u} (by
        nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr j₁.down.2) (sub_neg.mpr j₂.down.2)])
    · let δ := (j.down.1.toRat : ℝ) - r * s
      have hδ : 0 < δ := sub_pos.mpr j.down.2
      obtain ⟨d₁, hd₁L, hd₁R⟩ := exists_dyadic_btwn (show r - 1 < r by linarith)
      obtain ⟨d₂, hd₂L, hd₂R⟩ := exists_dyadic_btwn (show s < s + δ / 2 by linarith)
      let i₁ : (realPGame.{u} r).LeftMoves := ULift.up ⟨d₁, hd₁R⟩
      let j₂ : (realPGame.{u} s).RightMoves := ULift.up ⟨d₂, hd₂L⟩
      have hprod : (r - (d₁.toRat : ℝ)) * ((d₂.toRat : ℝ) - s) < δ := by
        nlinarith [show 0 < r - (d₁.toRat : ℝ) by linarith,
          show r - (d₁.toRat : ℝ) < 1 by linarith,
          show 0 < (d₂.toRat : ℝ) - s by linarith,
          show (d₂.toRat : ℝ) - s < δ / 2 by linarith]
      have hlt_real : r * s - (r - (d₁.toRat : ℝ)) * (s - (d₂.toRat : ℝ)) <
          (j.down.1.toRat : ℝ) := by dsimp [δ] at hprod; linarith
      have hmv : (realPGame.{u} r * realPGame.{u} s).moveRight
          (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inl (i₁, j₂))) =
          (realPGame.{u} r).moveLeft i₁ * realPGame.{u} s +
            realPGame.{u} r * (realPGame.{u} s).moveRight j₂ -
            (realPGame.{u} r).moveLeft i₁ * (realPGame.{u} s).moveRight j₂ := by simp
      refine _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (lt_trans (_root_.SetTheory.PGame.IsNumeric.lt_moveRight (realPGame.{u} r * realPGame.{u} s)
            (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inl (i₁, j₂))))
          (_root_.SetTheory.Surreal.mk_lt_mk.mp ?_))
      rw [surreal_mk_congr hmv, _root_.SetTheory.Surreal.mk_sub,
        _root_.SetTheory.Surreal.mk_add, _root_.SetTheory.Surreal.mk_mul,
        _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
        mk_realPGame_moveLeft, mk_realPGame_moveRight, mk_realPGame, mk_realPGame,
        mk_realPGame_moveRight, ofRealAux_mul_move_eq, ← ofRealAux_dyadic]
      exact ofRealAux_strictMono.{u} hlt_real

/-- Conway's canonical ring homomorphism embedding `ℝ` into `SetTheory.Surreal.{u}`. -/
noncomputable def ofReal : ℝ →+* _root_.SetTheory.Surreal.{u} where
  toFun := ofRealAux.{u}
  map_one' := ofRealAux_one.{u}
  map_mul' := ofRealAux_mul.{u}
  map_zero' := ofRealAux_zero.{u}
  map_add' := ofRealAux_add.{u}

/-- `ofReal r` is the surreal equivalence class of `realPGame r`. -/
theorem realPGame_mk_eq_ofReal (r : ℝ) :
    _root_.SetTheory.Surreal.mk (realPGame.{u} r) = ofReal.{u} r := by
  rfl

/-- Left moves of `realPGame r` evaluate to dyadic surreal numbers `< ofReal r`. -/
theorem realPGame_moveLeft_cases (r : ℝ) (i : (realPGame.{u} r).LeftMoves) :
    ∃ d : Dyadic, (d.toRat : ℝ) < r ∧
      _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveLeft i) =
        ofReal.{u} (d.toRat : ℝ) :=
  ⟨i.down.1, i.down.2, (Dyadic.surrealMk_toPGame i.down.1).trans (ofRealAux_dyadic i.down.1).symm⟩

/-- Right moves of `realPGame r` evaluate to dyadic surreal numbers `> ofReal r`. -/
theorem realPGame_moveRight_cases (r : ℝ) (j : (realPGame.{u} r).RightMoves) :
    ∃ d : Dyadic, r < (d.toRat : ℝ) ∧
      _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveRight j) =
        ofReal.{u} (d.toRat : ℝ) :=
  ⟨j.down.1, j.down.2, (Dyadic.surrealMk_toPGame j.down.1).trans (ofRealAux_dyadic j.down.1).symm⟩

/-- Existence of a Left move of `realPGame r` for any dyadic `d` with `d.toRat < r`. -/
theorem realPGame_exists_moveLeft {r : ℝ} (d : Dyadic) (hd : (d.toRat : ℝ) < r) :
    ∃ i : (realPGame.{u} r).LeftMoves,
      _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveLeft i) =
        ofReal.{u} (d.toRat : ℝ) :=
  ⟨ULift.up ⟨d, hd⟩, (Dyadic.surrealMk_toPGame d).trans (ofRealAux_dyadic d).symm⟩

/-- Existence of a Right move of `realPGame r` for any dyadic `d` with `r < d.toRat`. -/
theorem realPGame_exists_moveRight {r : ℝ} (d : Dyadic) (hd : r < (d.toRat : ℝ)) :
    ∃ j : (realPGame.{u} r).RightMoves,
      _root_.SetTheory.Surreal.mk ((realPGame.{u} r).moveRight j) =
        ofReal.{u} (d.toRat : ℝ) :=
  ⟨ULift.up ⟨d, hd⟩, (Dyadic.surrealMk_toPGame d).trans (ofRealAux_dyadic d).symm⟩

/-- Density of dyadic rationals in `ℝ`: between any `a < b` lies `(d.toRat : ℝ)`. -/
theorem exists_dyadic_btwn_real {a b : ℝ} (hab : a < b) :
    ∃ d : Dyadic, a < (d.toRat : ℝ) ∧ (d.toRat : ℝ) < b :=
  exists_dyadic_btwn hab

/-- Surreal value of a Left-Left Conway product move. -/
theorem mk_mul_moveLeft_inl (X Y : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (i : X.LeftMoves) (j : Y.LeftMoves) :
    _root_.SetTheory.Surreal.mk
        ((X * Y).moveLeft (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inl (i, j)))) =
      _root_.SetTheory.Surreal.mk (X.moveLeft i) * _root_.SetTheory.Surreal.mk Y +
        _root_.SetTheory.Surreal.mk X * _root_.SetTheory.Surreal.mk (Y.moveLeft j) -
        _root_.SetTheory.Surreal.mk (X.moveLeft i) *
          _root_.SetTheory.Surreal.mk (Y.moveLeft j) := by
  rw [surreal_mk_congr (_root_.SetTheory.PGame.mul_moveLeft_inl i j),
    _root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
    _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
    _root_.SetTheory.Surreal.mk_mul]

/-- Surreal value of a Right-Right Conway product move. -/
theorem mk_mul_moveLeft_inr (X Y : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (j : X.RightMoves) (i : Y.RightMoves) :
    _root_.SetTheory.Surreal.mk
        ((X * Y).moveLeft (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inr (j, i)))) =
      _root_.SetTheory.Surreal.mk (X.moveRight j) * _root_.SetTheory.Surreal.mk Y +
        _root_.SetTheory.Surreal.mk X * _root_.SetTheory.Surreal.mk (Y.moveRight i) -
        _root_.SetTheory.Surreal.mk (X.moveRight j) *
          _root_.SetTheory.Surreal.mk (Y.moveRight i) := by
  rw [surreal_mk_congr (_root_.SetTheory.PGame.mul_moveLeft_inr j i),
    _root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
    _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
    _root_.SetTheory.Surreal.mk_mul]

/-- Surreal value of a Left-Right Conway product move. -/
theorem mk_mul_moveRight_inl (X Y : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (i : X.LeftMoves) (j : Y.RightMoves) :
    _root_.SetTheory.Surreal.mk
        ((X * Y).moveRight (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inl (i, j)))) =
      _root_.SetTheory.Surreal.mk (X.moveLeft i) * _root_.SetTheory.Surreal.mk Y +
        _root_.SetTheory.Surreal.mk X * _root_.SetTheory.Surreal.mk (Y.moveRight j) -
        _root_.SetTheory.Surreal.mk (X.moveLeft i) *
          _root_.SetTheory.Surreal.mk (Y.moveRight j) := by
  rw [surreal_mk_congr (_root_.SetTheory.PGame.mul_moveRight_inl i j),
    _root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
    _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
    _root_.SetTheory.Surreal.mk_mul]

/-- Surreal value of a Right-Left Conway product move. -/
theorem mk_mul_moveRight_inr (X Y : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric X] [_root_.SetTheory.PGame.IsNumeric Y]
    (j : X.RightMoves) (i : Y.LeftMoves) :
    _root_.SetTheory.Surreal.mk
        ((X * Y).moveRight (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inr (j, i)))) =
      _root_.SetTheory.Surreal.mk (X.moveRight j) * _root_.SetTheory.Surreal.mk Y +
        _root_.SetTheory.Surreal.mk X * _root_.SetTheory.Surreal.mk (Y.moveLeft i) -
        _root_.SetTheory.Surreal.mk (X.moveRight j) *
          _root_.SetTheory.Surreal.mk (Y.moveLeft i) := by
  rw [surreal_mk_congr (_root_.SetTheory.PGame.mul_moveRight_inr j i),
    _root_.SetTheory.Surreal.mk_sub, _root_.SetTheory.Surreal.mk_add,
    _root_.SetTheory.Surreal.mk_mul, _root_.SetTheory.Surreal.mk_mul,
    _root_.SetTheory.Surreal.mk_mul]

/-- Criterion for `Surreal.mk W = Surreal.mk X * Surreal.mk Y` via Conway product move bounds. -/
theorem mk_eq_mk_mul_of_bounds (W X Y : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric W] [_root_.SetTheory.PGame.IsNumeric X]
    [_root_.SetTheory.PGame.IsNumeric Y]
    (hWL : ∀ i : W.LeftMoves, _root_.SetTheory.PGame.LF (W.moveLeft i) (X * Y))
    (hMR1 : ∀ (i₁ : X.LeftMoves) (j₂ : Y.RightMoves),
      _root_.SetTheory.Surreal.mk W <
        _root_.SetTheory.Surreal.mk
          ((X * Y).moveRight (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inl (i₁, j₂)))))
    (hMR2 : ∀ (j₁ : X.RightMoves) (i₂ : Y.LeftMoves),
      _root_.SetTheory.Surreal.mk W <
        _root_.SetTheory.Surreal.mk
          ((X * Y).moveRight (_root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inr (j₁, i₂)))))
    (hML1 : ∀ (i₁ : X.LeftMoves) (i₂ : Y.LeftMoves),
      _root_.SetTheory.Surreal.mk
          ((X * Y).moveLeft (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inl (i₁, i₂)))) <
        _root_.SetTheory.Surreal.mk W)
    (hML2 : ∀ (j₁ : X.RightMoves) (j₂ : Y.RightMoves),
      _root_.SetTheory.Surreal.mk
          ((X * Y).moveLeft (_root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inr (j₁, j₂)))) <
        _root_.SetTheory.Surreal.mk W)
    (hWR : ∀ j : W.RightMoves, _root_.SetTheory.PGame.LF (X * Y) (W.moveRight j)) :
    _root_.SetTheory.Surreal.mk W =
      _root_.SetTheory.Surreal.mk X * _root_.SetTheory.Surreal.mk Y := by
  rw [← _root_.SetTheory.Surreal.mk_mul]
  exact mk_eq_of_pgame_equiv
    (_root_.SetTheory.PGame.le_of_forall_lf hWL
      (_root_.SetTheory.PGame.forall_rightMoves_mul.mpr
        ⟨fun i₁ j₂ ↦ lf_of_mk_lt_mk (hMR1 i₁ j₂), fun j₁ i₂ ↦ lf_of_mk_lt_mk (hMR2 j₁ i₂)⟩))
    (_root_.SetTheory.PGame.le_of_forall_lf
      (_root_.SetTheory.PGame.forall_leftMoves_mul.mpr
        ⟨fun i₁ i₂ ↦ lf_of_mk_lt_mk (hML1 i₁ i₂), fun j₁ j₂ ↦ lf_of_mk_lt_mk (hML2 j₁ j₂)⟩)
      hWR)

/-- Variant of `omegaPGame s` with an explicit `0` Left move `Sum.inl (ULift.up ())`. -/
@[expose] noncomputable def omegaZeroPGame (s : _root_.SetTheory.SignSeq.{u}) :
    _root_.SetTheory.PGame.{u} :=
  _root_.SetTheory.PGame.mk
    (ULift.{u} Unit ⊕ (_root_.SetTheory.omegaPGame.{u} s).LeftMoves)
    (_root_.SetTheory.omegaPGame.{u} s).RightMoves
    (Sum.elim (fun _ ↦ 0) (_root_.SetTheory.omegaPGame.{u} s).moveLeft)
    (_root_.SetTheory.omegaPGame.{u} s).moveRight

/-- `omegaZeroPGame s` is numeric. -/
instance instIsNumericOmegaZeroPGame (s : _root_.SetTheory.SignSeq.{u}) :
    _root_.SetTheory.PGame.IsNumeric (omegaZeroPGame.{u} s) := by
  refine _root_.SetTheory.PGame.isNumeric_mk_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro (_ | i) j
    · dsimp only [Sum.elim_inl]
      rw [← _root_.SetTheory.Surreal.mk_lt_mk, _root_.SetTheory.Surreal.mk_zero]
      exact (_root_.SetTheory.Surreal.omegaMap_pos s.toSurreal).trans
        (_root_.SetTheory.mk_omegaPGame s ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.lt_moveRight _ j))
    · exact _root_.SetTheory.PGame.IsNumeric.moveLeft_lt_moveRight _ i j
  · rintro (_ | i) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  · intro _; infer_instance

/-- `omegaZeroPGame s` evaluates to `omegaMap s.toSurreal`. -/
theorem mk_omegaZeroPGame (s : _root_.SetTheory.SignSeq.{u}) :
    _root_.SetTheory.Surreal.mk (omegaZeroPGame.{u} s) =
      _root_.SetTheory.Surreal.omegaMap s.toSurreal := by
  rw [← _root_.SetTheory.mk_omegaPGame s]
  refine mk_eq_of_pgame_equiv
    (_root_.SetTheory.PGame.le_of_forall_lf
      (fun k ↦ by
        rcases k with _ | i
        · dsimp only [omegaZeroPGame, _root_.SetTheory.PGame.moveLeft_mk, Sum.elim_inl]
          exact lf_of_mk_lt_mk (by
            rw [_root_.SetTheory.Surreal.mk_zero, _root_.SetTheory.mk_omegaPGame]
            exact _root_.SetTheory.Surreal.omegaMap_pos s.toSurreal)
        · dsimp only [omegaZeroPGame, _root_.SetTheory.PGame.moveLeft_mk, Sum.elim_inr]
          exact _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
            (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt (_root_.SetTheory.omegaPGame.{u} s) i))
      (fun j ↦ _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (_root_.SetTheory.PGame.IsNumeric.lt_moveRight (omegaZeroPGame.{u} s) j)))
    (_root_.SetTheory.PGame.le_of_forall_lf
      (fun i ↦ by
        have ⟨k, hk⟩ : ∃ k : (omegaZeroPGame.{u} s).LeftMoves,
            (omegaZeroPGame.{u} s).moveLeft k = (_root_.SetTheory.omegaPGame.{u} s).moveLeft i :=
          ⟨Sum.inr i, rfl⟩
        rw [← hk]
        exact _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt (omegaZeroPGame.{u} s) k))
      (fun j ↦ _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
        (_root_.SetTheory.PGame.IsNumeric.lt_moveRight (_root_.SetTheory.omegaPGame.{u} s) j)))

/-- `omegaZeroPGame s` always possesses a Left move evaluating to `0 : Surreal.{u}`. -/
theorem omegaZeroPGame_exists_zero_moveLeft (s : _root_.SetTheory.SignSeq.{u}) :
    ∃ k : (omegaZeroPGame.{u} s).LeftMoves,
      _root_.SetTheory.Surreal.mk ((omegaZeroPGame.{u} s).moveLeft k) = 0 := by
  have ⟨k, hk⟩ : ∃ k : (omegaZeroPGame.{u} s).LeftMoves,
      (omegaZeroPGame.{u} s).moveLeft k = 0 := ⟨Sum.inl (ULift.up ()), rfl⟩
  exact ⟨k, (surreal_mk_congr hk).trans _root_.SetTheory.Surreal.mk_zero⟩

/-- Case classification of the Left moves of `omegaZeroPGame s`. -/
theorem omegaZeroPGame_moveLeft_cases {s : _root_.SetTheory.SignSeq.{u}}
    (k : (omegaZeroPGame.{u} s).LeftMoves) :
    _root_.SetTheory.Surreal.mk ((omegaZeroPGame.{u} s).moveLeft k) = 0 ∨
    ∃ α, ∃ hα : α < s.len, ∃ z : ℤ,
      s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = _root_.SetTheory.Sign.plus ∧
      _root_.SetTheory.Surreal.mk ((omegaZeroPGame.{u} s).moveLeft k) =
        (2 : _root_.SetTheory.Surreal.{u}) ^ z *
          _root_.SetTheory.Surreal.mk (_root_.SetTheory.omegaPGame (s.prefix α)) := by
  have hcases :
      (omegaZeroPGame.{u} s).moveLeft k = 0 ∨
      ∃ i : (_root_.SetTheory.omegaPGame.{u} s).LeftMoves,
        (omegaZeroPGame.{u} s).moveLeft k = (_root_.SetTheory.omegaPGame.{u} s).moveLeft i := by
    revert k
    change ∀ k : ULift.{u} Unit ⊕ (_root_.SetTheory.omegaPGame.{u} s).LeftMoves,
      Sum.elim (fun _ ↦ (0 : _root_.SetTheory.PGame.{u}))
        (_root_.SetTheory.omegaPGame.{u} s).moveLeft k = 0 ∨ _
    rintro (_ | i)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  rcases hcases with h0 | ⟨i, hm⟩
  · left
    rw [surreal_mk_congr h0, _root_.SetTheory.Surreal.mk_zero]
  · rw [surreal_mk_congr hm]
    exact _root_.SetTheory.omegaPGame_moveLeft_cases i

/-- Case classification of the Right moves of `omegaZeroPGame s`. -/
theorem omegaZeroPGame_moveRight_cases {s : _root_.SetTheory.SignSeq.{u}}
    (j : (omegaZeroPGame.{u} s).RightMoves) :
    ∃ β, ∃ hβ : β < s.len, ∃ z : ℤ,
      s.seq (Ordinal.ToType.mk ⟨β, hβ⟩) = _root_.SetTheory.Sign.minus ∧
      _root_.SetTheory.Surreal.mk ((omegaZeroPGame.{u} s).moveRight j) =
        (2 : _root_.SetTheory.Surreal.{u}) ^ z *
          _root_.SetTheory.Surreal.mk (_root_.SetTheory.omegaPGame (s.prefix β)) := by
  have ⟨j', hm⟩ : ∃ j' : (_root_.SetTheory.omegaPGame.{u} s).RightMoves,
      (omegaZeroPGame.{u} s).moveRight j = (_root_.SetTheory.omegaPGame.{u} s).moveRight j' :=
    ⟨j, rfl⟩
  rw [surreal_mk_congr hm]
  exact _root_.SetTheory.omegaPGame_moveRight_cases j'

/-- Conway's Simplicity Theorem for an arbitrary numeric pre-game `P`: `Surreal.mk P` fits the
Left/Right move sets of `P` and minimizes `.birthday` among all surreal numbers fitting them. -/
theorem pgame_mk_fits_and_min (P : _root_.SetTheory.PGame.{u})
    [_root_.SetTheory.PGame.IsNumeric P] :
    (_root_.SetTheory.Surreal.mk P).Fits
      (Set.range (fun i : P.LeftMoves ↦ _root_.SetTheory.Surreal.mk (P.moveLeft i)))
      (Set.range (fun j : P.RightMoves ↦ _root_.SetTheory.Surreal.mk (P.moveRight j))) ∧
    ∀ w : _root_.SetTheory.Surreal.{u},
      w.Fits (Set.range (fun i : P.LeftMoves ↦ _root_.SetTheory.Surreal.mk (P.moveLeft i)))
        (Set.range (fun j : P.RightMoves ↦ _root_.SetTheory.Surreal.mk (P.moveRight j))) →
      (_root_.SetTheory.Surreal.mk P).birthday ≤ w.birthday := by
  let LP := Set.range (fun i : P.LeftMoves ↦ _root_.SetTheory.Surreal.mk (P.moveLeft i))
  let RP := Set.range (fun j : P.RightMoves ↦ _root_.SetTheory.Surreal.mk (P.moveRight j))
  have hLR : ∀ l ∈ LP, ∀ r ∈ RP, l < r := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact _root_.SetTheory.Surreal.mk_lt_mk.mpr
      (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt_moveRight P i j)
  obtain ⟨z, ⟨hz, hzmin⟩, _⟩ := _root_.SetTheory.Surreal.exists_simplest_between hLR
  have hz' := _root_.SetTheory.Surreal.fits_iff.mp hz
  let sz := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm z
  have hmk_sz : _root_.SetTheory.Surreal.mk sz.toPGame = z := by
    rw [← _root_.SetTheory.SignSeq.toSurreal_def,
      ← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have hmk_eq : _root_.SetTheory.Surreal.mk P = z := by
    rw [← hmk_sz]
    refine mk_eq_of_pgame_equiv
      (_root_.SetTheory.PGame.le_of_forall_lf
        (fun i ↦ lf_of_mk_lt_mk ((hz'.1 _ ⟨i, rfl⟩).trans_eq hmk_sz.symm))
        (fun j ↦ ?_))
      (_root_.SetTheory.PGame.le_of_forall_lf
        (fun i ↦ ?_)
        (fun j ↦ lf_of_mk_lt_mk (hmk_sz.trans_lt (hz'.2 _ ⟨j, rfl⟩))))
    · let j' := Equiv.cast (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
      have hm := _root_.SetTheory.PGame.moveRight_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def sz)
        (_root_.SetTheory.SignSeq.rightMoves_toPGame sz) j
      let v := (sz.prefix j'.1.toOrd.1).toSurreal
      have hmkv : _root_.SetTheory.Surreal.mk (sz.toPGame.moveRight j) = v :=
        (surreal_mk_congr hm).trans (_root_.SetTheory.SignSeq.toSurreal_def _).symm
      have hzv : z < v :=
        hmk_sz ▸ hmkv ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.lt_moveRight sz.toPGame j)
      have hbdv : v.birthday < z.birthday := by
        rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
          _root_.SetTheory.SignSeq.len_prefix_of_le j'.1.toOrd.2.le,
          ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
        exact j'.1.toOrd.2
      have hnfits : ¬ v.Fits LP RP := fun hf ↦ hbdv.not_ge (hzmin v hf)
      have hex : ∃ j₀ : P.RightMoves, _root_.SetTheory.Surreal.mk (P.moveRight j₀) ≤ v := by
        by_contra hno; push Not at hno
        exact hnfits (_root_.SetTheory.Surreal.fits_iff.mpr
          ⟨fun l hl ↦ (hz'.1 l hl).trans hzv, by rintro _ ⟨j₀, rfl⟩; exact hno j₀⟩)
      obtain ⟨j₀, hj₀⟩ := hex
      exact lf_of_mk_lt_mk ((_root_.SetTheory.Surreal.mk_lt_mk.mpr
        (_root_.SetTheory.PGame.IsNumeric.lt_moveRight P j₀)).trans_le (hmkv ▸ hj₀))
    · let i' := Equiv.cast (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
      have hm := _root_.SetTheory.PGame.moveLeft_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def sz)
        (_root_.SetTheory.SignSeq.leftMoves_toPGame sz) i
      let u := (sz.prefix i'.1.toOrd.1).toSurreal
      have hmku : _root_.SetTheory.Surreal.mk (sz.toPGame.moveLeft i) = u :=
        (surreal_mk_congr hm).trans (_root_.SetTheory.SignSeq.toSurreal_def _).symm
      have huz : u < z :=
        hmk_sz ▸ hmku ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt sz.toPGame i)
      have hbdu : u.birthday < z.birthday := by
        rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
          _root_.SetTheory.SignSeq.len_prefix_of_le i'.1.toOrd.2.le,
          ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
        exact i'.1.toOrd.2
      have hnfits : ¬ u.Fits LP RP := fun hf ↦ hbdu.not_ge (hzmin u hf)
      have hex : ∃ i₀ : P.LeftMoves, u ≤ _root_.SetTheory.Surreal.mk (P.moveLeft i₀) := by
        by_contra hno; push Not at hno
        exact hnfits (_root_.SetTheory.Surreal.fits_iff.mpr
          ⟨by rintro _ ⟨i₀, rfl⟩; exact hno i₀, fun r hr ↦ huz.trans (hz'.2 r hr)⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lf_of_mk_lt_mk ((hmku.trans_le hi₀).trans_lt
        (_root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt P i₀)))
  rw [hmk_eq]
  exact ⟨hz, hzmin⟩

/-- `ofReal` agrees with `Dyadic.toSurreal` on dyadic rationals. -/
theorem ofReal_dyadic (d : Dyadic) :
    ofReal.{u} (d.toRat : ℝ) = Dyadic.toSurreal.{u} d :=
  ofRealAux_dyadic d

/-- `ofReal` agrees with the canonical rational cast on `ℚ`. -/
theorem ofReal_ratCast (q : ℚ) :
    ofReal.{u} (q : ℝ) = (q : _root_.SetTheory.Surreal.{u}) :=
  map_ratCast ofReal.{u} q

/-- `ofReal` is strictly monotone. -/
theorem ofReal_strictMono : StrictMono (ofReal.{u}) :=
  ofRealAux_strictMono

/-- `ofReal` preserves and reflects strict inequality `<`. -/
@[simp, grind =]
theorem ofReal_lt_ofReal_iff {r s : ℝ} : ofReal.{u} r < ofReal.{u} s ↔ r < s :=
  ofReal_strictMono.lt_iff_lt

/-- `ofReal` preserves and reflects non-strict inequality `≤`. -/
@[simp, grind =]
theorem ofReal_le_ofReal_iff {r s : ℝ} : ofReal.{u} r ≤ ofReal.{u} s ↔ r ≤ s :=
  ofReal_strictMono.le_iff_le

/-- `ofReal` is injective. -/
@[simp, grind =]
theorem ofReal_inj {r s : ℝ} : ofReal.{u} r = ofReal.{u} s ↔ r = s :=
  ofReal_strictMono.injective.eq_iff

/-- Real Archimedean dominance: for `r : ℝ` and `x < y`, `ofReal r * ω^x < ω^y`. -/
theorem ofReal_mul_omegaMap_lt_of_lt (r : ℝ) {x y : _root_.SetTheory.Surreal.{u}} (hxy : x < y) :
    ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap x < _root_.SetTheory.Surreal.omegaMap y := by
  obtain ⟨m, hm⟩ := exists_nat_ge r
  have hle : ofReal.{u} r ≤ ((m : ℚ) : _root_.SetTheory.Surreal.{u}) := by
    rw [← ofReal_ratCast, ofReal_le_ofReal_iff]
    exact_mod_cast hm
  exact (surreal_mul_le_mul_of_nonneg_right hle
    (_root_.SetTheory.Surreal.omegaMap_pos x).le).trans_lt
    (_root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (m : ℚ) hxy)

/-! ### 3. Archimedean Omega-Valuation and Leading Monomial Extraction -/

/-- A surreal number `u` is *positive appreciable* if `n⁻¹ ≤ u ≤ n` for some integer `n ≥ 1`. -/
@[expose] def IsAppreciablePos (u : _root_.SetTheory.Surreal.{u}) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ (n : _root_.SetTheory.Surreal.{u})⁻¹ ≤ u ∧ u ≤ n

private theorem isAppreciablePos_pos {u : _root_.SetTheory.Surreal.{u}}
    (hu : IsAppreciablePos u) : 0 < u := by
  obtain ⟨n, hn, hle, _⟩ := hu
  have hn_pos : (0 : _root_.SetTheory.Surreal.{u}) < n := Nat.cast_pos.mpr (by omega)
  exact (inv_pos.mpr hn_pos).trans_le hle

private theorem isAppreciablePos_one : IsAppreciablePos (1 : _root_.SetTheory.Surreal.{u}) :=
  ⟨1, le_rfl, by simp, by simp⟩

private theorem isAppreciablePos_mul {u v : _root_.SetTheory.Surreal.{u}}
    (hu : IsAppreciablePos u) (hv : IsAppreciablePos v) :
    IsAppreciablePos (u * v) := by
  obtain ⟨n₁, hn₁, hL₁, hR₁⟩ := hu
  obtain ⟨n₂, hn₂, hL₂, hR₂⟩ := hv
  have hp₁ : (0 : _root_.SetTheory.Surreal.{u}) < n₁ := Nat.cast_pos.mpr (by omega)
  have hp₂ : (0 : _root_.SetTheory.Surreal.{u}) < n₂ := Nat.cast_pos.mpr (by omega)
  refine ⟨n₁ * n₂, Nat.mul_le_mul hn₁ hn₂, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_inv]
    exact surreal_mul_le_mul hL₁ hL₂ (inv_pos.mpr hp₂).le
      (isAppreciablePos_pos ⟨n₁, hn₁, hL₁, hR₁⟩).le
  · rw [Nat.cast_mul]
    exact surreal_mul_le_mul hR₁ hR₂ (isAppreciablePos_pos ⟨n₂, hn₂, hL₂, hR₂⟩).le hp₁.le

private theorem omegaVal_unique {y c₁ c₂ : _root_.SetTheory.Surreal.{u}}
    (h₁ : IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-c₁)))
    (h₂ : IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-c₂))) : c₁ = c₂ := by
  have hlt_false : ∀ {a b : _root_.SetTheory.Surreal.{u}}, a < b →
      IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-a)) →
      IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-b)) → False := by
    intro a b hab ⟨n₁, _, _, hR₁⟩ ⟨n₂, hn₂, hL₂, _⟩
    have hp₂ : (0 : _root_.SetTheory.Surreal.{u}) < n₂ := Nat.cast_pos.mpr (by omega)
    have hy_le : y ≤ (n₁ : _root_.SetTheory.Surreal.{u}) *
        _root_.SetTheory.Surreal.omegaMap a := by
      have hm := surreal_mul_le_mul_of_nonneg_right hR₁
        (_root_.SetTheory.Surreal.omegaMap_pos a).le
      rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
        _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
    have hy_ge : (n₂ : _root_.SetTheory.Surreal.{u})⁻¹ *
        _root_.SetTheory.Surreal.omegaMap b ≤ y := by
      have hm := surreal_mul_le_mul_of_nonneg_right hL₂
        (_root_.SetTheory.Surreal.omegaMap_pos b).le
      rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
        _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
    have hcomb := hy_ge.trans hy_le
    have hm := surreal_mul_le_mul_of_nonneg_left hcomb hp₂.le
    rw [← mul_assoc, mul_inv_cancel₀ hp₂.ne', one_mul, ← mul_assoc] at hm
    have hdom := _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (n₂ * n₁ : ℚ) hab
    push_cast at hdom
    exact hdom.not_ge hm
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact (hlt_false hlt h₁ h₂).elim
  · rfl
  · exact (hlt_false hgt h₂ h₁).elim

private theorem omegaVal_exists_of_birthday_le (o : Ordinal.{u}) :
    ∀ {y : _root_.SetTheory.Surreal.{u}}, y.birthday ≤ o → 0 < y →
      ∃ c : _root_.SetTheory.Surreal.{u},
        IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-c)) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro y hyo hy_pos
    by_contra hno
    let s := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y
    have hs_eq : s.toSurreal = y := by
      rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
    have hslen : s.len ≤ o := by
      rwa [_root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
    let P := s.toPGame
    have hmkP : _root_.SetTheory.Surreal.mk P = y :=
      (_root_.SetTheory.SignSeq.toSurreal_def s).symm.trans hs_eq
    have hbdL : ∀ i : P.LeftMoves, (_root_.SetTheory.Surreal.mk (P.moveLeft i)).birthday < o := by
      intro i
      let i' := Equiv.cast (_root_.SetTheory.SignSeq.leftMoves_toPGame s) i
      have hm := _root_.SetTheory.PGame.moveLeft_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def s) (_root_.SetTheory.SignSeq.leftMoves_toPGame s) i
      rw [surreal_mk_congr hm, ← _root_.SetTheory.SignSeq.toSurreal_def,
        _root_.SetTheory.SignSeq.birthday_toSurreal,
        _root_.SetTheory.SignSeq.len_prefix_of_le i'.1.toOrd.2.le]
      exact i'.1.toOrd.2.trans_le hslen
    have hbdR : ∀ j : P.RightMoves, (_root_.SetTheory.Surreal.mk (P.moveRight j)).birthday < o := by
      intro j
      let j' := Equiv.cast (_root_.SetTheory.SignSeq.rightMoves_toPGame s) j
      have hm := _root_.SetTheory.PGame.moveRight_of_eq_mk
        (_root_.SetTheory.SignSeq.toPGame_def s) (_root_.SetTheory.SignSeq.rightMoves_toPGame s) j
      rw [surreal_mk_congr hm, ← _root_.SetTheory.SignSeq.toSurreal_def,
        _root_.SetTheory.SignSeq.birthday_toSurreal,
        _root_.SetTheory.SignSeq.len_prefix_of_le j'.1.toOrd.2.le]
      exact j'.1.toOrd.2.trans_le hslen
    let LIdx := {i : P.LeftMoves //
      (0 : _root_.SetTheory.Surreal.{u}) < _root_.SetTheory.Surreal.mk (P.moveLeft i)}
    let cL (i : LIdx) : _root_.SetTheory.Surreal.{u} := (ih _ (hbdL i.1) le_rfl i.2).choose
    have hcL (i : LIdx) :
        IsAppreciablePos (_root_.SetTheory.Surreal.mk (P.moveLeft i) *
          _root_.SetTheory.Surreal.omegaMap (-cL i)) :=
      (ih _ (hbdL i.1) le_rfl i.2).choose_spec
    have hR_pos (j : P.RightMoves) :
        (0 : _root_.SetTheory.Surreal.{u}) < _root_.SetTheory.Surreal.mk (P.moveRight j) :=
      hy_pos.trans (hmkP ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
        (_root_.SetTheory.PGame.IsNumeric.lt_moveRight P j))
    let cR (j : P.RightMoves) : _root_.SetTheory.Surreal.{u} :=
      (ih _ (hbdR j) le_rfl (hR_pos j)).choose
    have hcR (j : P.RightMoves) :
        IsAppreciablePos (_root_.SetTheory.Surreal.mk (P.moveRight j) *
          _root_.SetTheory.Surreal.omegaMap (-cR j)) :=
      (ih _ (hbdR j) le_rfl (hR_pos j)).choose_spec
    have hcL_lt (i : LIdx) (z : ℤ) :
        (2 : _root_.SetTheory.Surreal.{u}) ^ z * _root_.SetTheory.Surreal.omegaMap (cL i) < y := by
      by_contra hge
      have hle : y ≤ (2 : _root_.SetTheory.Surreal.{u}) ^ z *
          _root_.SetTheory.Surreal.omegaMap (cL i) := not_lt.mp hge
      obtain ⟨m, hm1, hmL, _⟩ := hcL i
      have hlt_u : _root_.SetTheory.Surreal.mk (P.moveLeft i) < y :=
        hmkP ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt P i.1)
      let N : ℕ := max m (2 ^ z.natAbs)
      have hN1 : 1 ≤ N := le_trans hm1 (le_max_left _ _)
      have hlow : (N : _root_.SetTheory.Surreal.{u})⁻¹ ≤
          y * _root_.SetTheory.Surreal.omegaMap (-cL i) := by
        have hNm : (N : _root_.SetTheory.Surreal.{u})⁻¹ ≤ (m : _root_.SetTheory.Surreal.{u})⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (le_max_left _ _))
        exact hNm.trans (hmL.trans (surreal_mul_le_mul_of_nonneg_right hlt_u.le
          (_root_.SetTheory.Surreal.omegaMap_pos (-cL i)).le))
      have hhigh : y * _root_.SetTheory.Surreal.omegaMap (-cL i) ≤ N := by
        have hm' := surreal_mul_le_mul_of_nonneg_right hle
          (_root_.SetTheory.Surreal.omegaMap_pos (-cL i)).le
        rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, add_neg_cancel,
          _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm'
        have hzle : (2 : _root_.SetTheory.Surreal.{u}) ^ z ≤ (2 ^ z.natAbs : ℕ) := by
          simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
            (zpow_le_zpow_right₀ (by norm_num) (Int.le_natAbs (a := z)) :
              (2 : _root_.SetTheory.Surreal.{u}) ^ z ≤
                (2 : _root_.SetTheory.Surreal.{u}) ^ (z.natAbs : ℤ))
        exact hm'.trans (hzle.trans (Nat.cast_le.mpr (le_max_right _ _)))
      exact hno ⟨cL i, N, hN1, hlow, hhigh⟩
    have hcR_gt (j : P.RightMoves) (z : ℤ) :
        y < (2 : _root_.SetTheory.Surreal.{u}) ^ z * _root_.SetTheory.Surreal.omegaMap (cR j) := by
      by_contra hle
      have hge : (2 : _root_.SetTheory.Surreal.{u}) ^ z *
          _root_.SetTheory.Surreal.omegaMap (cR j) ≤ y := not_lt.mp hle
      obtain ⟨m, hm1, _, hmR⟩ := hcR j
      have hlt_v : y < _root_.SetTheory.Surreal.mk (P.moveRight j) :=
        hmkP ▸ _root_.SetTheory.Surreal.mk_lt_mk.mpr
          (_root_.SetTheory.PGame.IsNumeric.lt_moveRight P j)
      let N : ℕ := max m (2 ^ z.natAbs)
      have hN1 : 1 ≤ N := le_trans hm1 (le_max_left _ _)
      have hlow : (N : _root_.SetTheory.Surreal.{u})⁻¹ ≤
          y * _root_.SetTheory.Surreal.omegaMap (-cR j) := by
        have hm' := surreal_mul_le_mul_of_nonneg_right hge
          (_root_.SetTheory.Surreal.omegaMap_pos (-cR j)).le
        rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, add_neg_cancel,
          _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm'
        have hzge : ((2 ^ z.natAbs : ℕ) : _root_.SetTheory.Surreal.{u})⁻¹ ≤
            (2 : _root_.SetTheory.Surreal.{u}) ^ z := by
          have h1 : (2 : _root_.SetTheory.Surreal.{u}) ^ (-(z.natAbs : ℤ)) ≤
              (2 : _root_.SetTheory.Surreal.{u}) ^ z :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : (2 : _root_.SetTheory.Surreal.{u}) ^ (-(z.natAbs : ℤ)) =
              ((2 ^ z.natAbs : ℕ) : _root_.SetTheory.Surreal.{u})⁻¹ := by
            rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
          rwa [h2] at h1
        have hNN : (N : _root_.SetTheory.Surreal.{u})⁻¹ ≤
            ((2 ^ z.natAbs : ℕ) : _root_.SetTheory.Surreal.{u})⁻¹ :=
          inv_anti₀ (by positivity) (Nat.cast_le.mpr (le_max_right _ _))
        exact (hNN.trans hzge).trans hm'
      have hhigh : y * _root_.SetTheory.Surreal.omegaMap (-cR j) ≤ N :=
        (surreal_mul_le_mul_of_nonneg_right hlt_v.le
          (_root_.SetTheory.Surreal.omegaMap_pos (-cR j)).le).trans
          (hmR.trans (Nat.cast_le.mpr (le_max_left _ _)))
      exact hno ⟨cR j, N, hN1, hlow, hhigh⟩
    let Lset : Set _root_.SetTheory.Surreal.{u} := Set.range cL
    let Rset : Set _root_.SetTheory.Surreal.{u} := Set.range cR
    have hLR : ∀ l ∈ Lset, ∀ r ∈ Rset, l < r := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [← _root_.SetTheory.Surreal.omegaMap_lt_omegaMap_iff]
      have h1 := hcL_lt i 0; rw [zpow_zero, one_mul] at h1
      have h2 := hcR_gt j 0; rw [zpow_zero, one_mul] at h2
      exact h1.trans h2
    obtain ⟨c, ⟨hc_fits_raw, hc_min⟩, _⟩ := _root_.SetTheory.Surreal.exists_simplest_between hLR
    have hc_fits := _root_.SetTheory.Surreal.fits_iff.mp hc_fits_raw
    let sc := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm c
    have hsc : sc.toSurreal = c := by
      rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
    have hy_eq : y = _root_.SetTheory.Surreal.omegaMap c := by
      rw [← hmkP, ← hsc, ← _root_.SetTheory.mk_omegaPGame]
      refine mk_eq_of_pgame_equiv ?_ ?_
      · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_)
          (fun j ↦ lf_of_mk_lt_mk ?_)
        · rw [_root_.SetTheory.mk_omegaPGame, hsc]
          by_cases hipos :
              (0 : _root_.SetTheory.Surreal.{u}) < _root_.SetTheory.Surreal.mk (P.moveLeft i)
          · let i' : LIdx := ⟨i, hipos⟩
            obtain ⟨m, _, _, hmR⟩ := hcL i'
            have hu : _root_.SetTheory.Surreal.mk (P.moveLeft i) ≤
                (m : _root_.SetTheory.Surreal.{u}) * _root_.SetTheory.Surreal.omegaMap (cL i') := by
              have hm := surreal_mul_le_mul_of_nonneg_right hmR
                (_root_.SetTheory.Surreal.omegaMap_pos (cL i')).le
              rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
                _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
            exact hu.trans_lt (by
              simpa only [Rat.cast_natCast] using
                _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (m : ℚ)
                  (hc_fits.1 _ ⟨i', rfl⟩))
          · exact (not_lt.mp hipos).trans_lt (_root_.SetTheory.Surreal.omegaMap_pos c)
        · rw [hmkP]
          obtain ⟨β, hβ, z, hm, hj⟩ := _root_.SetTheory.omegaPGame_moveRight_cases j
          rw [hj, _root_.SetTheory.mk_omegaPGame]
          have hpre_gt : c < (sc.prefix β).toSurreal :=
            hsc ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
          have hbd_lt : (sc.prefix β).toSurreal.birthday < c.birthday := by
            rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
              _root_.SetTheory.SignSeq.len_prefix_of_le hβ.le,
              ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
            exact hβ
          have hnfits : ¬ (sc.prefix β).toSurreal.Fits Lset Rset :=
            fun hf ↦ hbd_lt.not_ge (hc_min _ hf)
          have hL_ok : ∀ l ∈ Lset, l < (sc.prefix β).toSurreal :=
            fun l hl ↦ (hc_fits.1 l hl).trans hpre_gt
          have hexR : ∃ j₀ : P.RightMoves, cR j₀ ≤ (sc.prefix β).toSurreal := by
            by_contra hnoR; push Not at hnoR
            exact hnfits (_root_.SetTheory.Surreal.fits_iff.mpr
              ⟨hL_ok, by rintro _ ⟨j₀, rfl⟩; exact hnoR j₀⟩)
          obtain ⟨j₀, hj₀⟩ := hexR
          exact (hcR_gt j₀ z).trans_le (surreal_mul_le_mul_of_nonneg_left
            (_root_.SetTheory.Surreal.omegaMap_le_omegaMap_iff.mpr hj₀) (by positivity))
      · refine _root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_)
          (fun j ↦ lf_of_mk_lt_mk ?_)
        · rw [hmkP]
          rcases _root_.SetTheory.omegaPGame_moveLeft_cases i with hi | ⟨α, hα, z, hp, hi⟩
          · rw [hi]; exact hy_pos
          · rw [hi, _root_.SetTheory.mk_omegaPGame]
            have hpre_lt : (sc.prefix α).toSurreal < c :=
              hsc ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
                (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp)
            have hbd_lt : (sc.prefix α).toSurreal.birthday < c.birthday := by
              rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
                _root_.SetTheory.SignSeq.len_prefix_of_le hα.le,
                ← _root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
              exact hα
            have hnfits : ¬ (sc.prefix α).toSurreal.Fits Lset Rset :=
              fun hf ↦ hbd_lt.not_ge (hc_min _ hf)
            have hR_ok : ∀ r ∈ Rset, (sc.prefix α).toSurreal < r :=
              fun r hr ↦ hpre_lt.trans (hc_fits.2 r hr)
            have hexL : ∃ i₀ : LIdx, (sc.prefix α).toSurreal ≤ cL i₀ := by
              by_contra hnoL; push Not at hnoL
              exact hnfits (_root_.SetTheory.Surreal.fits_iff.mpr
                ⟨by rintro _ ⟨i₀, rfl⟩; exact hnoL i₀, hR_ok⟩)
            obtain ⟨i₀, hi₀⟩ := hexL
            exact (surreal_mul_le_mul_of_nonneg_left
              (_root_.SetTheory.Surreal.omegaMap_le_omegaMap_iff.mpr hi₀) (by positivity)).trans_lt
              (hcL_lt i₀ z)
        · rw [_root_.SetTheory.mk_omegaPGame, hsc]
          obtain ⟨m, hm1, hmL, _⟩ := hcR j
          have hv : (m : _root_.SetTheory.Surreal.{u})⁻¹ *
              _root_.SetTheory.Surreal.omegaMap (cR j) ≤
              _root_.SetTheory.Surreal.mk (P.moveRight j) := by
            have hm := surreal_mul_le_mul_of_nonneg_right hmL
              (_root_.SetTheory.Surreal.omegaMap_pos (cR j)).le
            rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
              _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
          have hlt_m : _root_.SetTheory.Surreal.omegaMap c <
              (m : _root_.SetTheory.Surreal.{u})⁻¹ * _root_.SetTheory.Surreal.omegaMap (cR j) := by
            have hmpos : (0 : _root_.SetTheory.Surreal.{u}) < m := Nat.cast_pos.mpr (by omega)
            have hd := _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (m : ℚ)
              (hc_fits.2 _ ⟨j, rfl⟩)
            push_cast at hd
            have hd' := surreal_mul_lt_mul_of_pos_left hd (inv_pos.mpr hmpos)
            rwa [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hd'
          exact hlt_m.trans_le hv
    refine hno ⟨c, ?_⟩
    rw [hy_eq, ← _root_.SetTheory.Surreal.omegaMap_add, add_neg_cancel,
      _root_.SetTheory.Surreal.omegaMap_zero]
    exact isAppreciablePos_one

/-- Every positive surreal number `y > 0` has a unique Archimedean `ω`-valuation `c` such that
`y * ω^(-c)` is positive appreciable. -/
theorem existsUnique_omegaVal {y : _root_.SetTheory.Surreal.{u}} (hy : 0 < y) :
    ∃! c : _root_.SetTheory.Surreal.{u},
      IsAppreciablePos (y * _root_.SetTheory.Surreal.omegaMap (-c)) := by
  obtain ⟨c, hc⟩ := omegaVal_exists_of_birthday_le y.birthday le_rfl hy
  exact ⟨c, hc, fun c' hc' ↦ omegaVal_unique hc' hc⟩

/-- Conway's Archimedean `ω`-valuation `omegaVal ⟨y, hy⟩` of a positive surreal number `y > 0`. -/
noncomputable def omegaVal (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    _root_.SetTheory.Surreal.{u} :=
  (existsUnique_omegaVal y.2).choose

/-- `y * ω^(-omegaVal y)` is positive appreciable for every positive surreal `y`. -/
theorem isAppreciablePos_mul_omegaMap_neg_omegaVal
    (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    IsAppreciablePos (y.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y)) :=
  (existsUnique_omegaVal y.2).choose_spec.1

/-- `omegaVal` of `ω^x` is `x`. -/
@[simp, grind =]
theorem omegaVal_omegaMap (x : _root_.SetTheory.Surreal.{u}) :
    omegaVal ⟨_root_.SetTheory.Surreal.omegaMap x, _root_.SetTheory.Surreal.omegaMap_pos x⟩ = x :=
  (existsUnique_omegaVal (_root_.SetTheory.Surreal.omegaMap_pos x)).choose_spec.2 x
    (by
      dsimp only
      rw [← _root_.SetTheory.Surreal.omegaMap_add, add_neg_cancel,
        _root_.SetTheory.Surreal.omegaMap_zero]
      exact isAppreciablePos_one) |>.symm

/-- `omegaVal` converts multiplication of positive surreals into addition. -/
theorem omegaVal_mul (y₁ y₂ : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    omegaVal ⟨y₁.1 * y₂.1, mul_pos y₁.2 y₂.2⟩ = omegaVal y₁ + omegaVal y₂ := by
  symm
  refine (existsUnique_omegaVal (mul_pos y₁.2 y₂.2)).choose_spec.2 _ ?_
  dsimp only
  have h1 := isAppreciablePos_mul_omegaMap_neg_omegaVal y₁
  have h2 := isAppreciablePos_mul_omegaMap_neg_omegaVal y₂
  have hmul := isAppreciablePos_mul h1 h2
  rwa [show y₁.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y₁) *
      (y₂.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y₂)) =
      (y₁.1 * y₂.1) * (_root_.SetTheory.Surreal.omegaMap (-omegaVal y₁) *
        _root_.SetTheory.Surreal.omegaMap (-omegaVal y₂)) by ring,
    ← _root_.SetTheory.Surreal.omegaMap_add, ← neg_add] at hmul

/-- `omegaVal` is monotone on positive surreal numbers. -/
theorem omegaVal_mono {y₁ y₂ : {y : _root_.SetTheory.Surreal.{u} // 0 < y}} (h : y₁.1 ≤ y₂.1) :
    omegaVal y₁ ≤ omegaVal y₂ := by
  by_contra hgt; rw [not_le] at hgt
  obtain ⟨n₁, hn₁, hL₁, _⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal y₁
  obtain ⟨n₂, _, _, hR₂⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal y₂
  have hp₁ : (0 : _root_.SetTheory.Surreal.{u}) < n₁ := Nat.cast_pos.mpr (by omega)
  have hy₁ : (n₁ : _root_.SetTheory.Surreal.{u})⁻¹ *
      _root_.SetTheory.Surreal.omegaMap (omegaVal y₁) ≤ y₁.1 := by
    have hm := surreal_mul_le_mul_of_nonneg_right hL₁
      (_root_.SetTheory.Surreal.omegaMap_pos (omegaVal y₁)).le
    rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
      _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
  have hy₂ : y₂.1 ≤ (n₂ : _root_.SetTheory.Surreal.{u}) *
      _root_.SetTheory.Surreal.omegaMap (omegaVal y₂) := by
    have hm := surreal_mul_le_mul_of_nonneg_right hR₂
      (_root_.SetTheory.Surreal.omegaMap_pos (omegaVal y₂)).le
    rwa [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
      _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
  have hcomb := (hy₁.trans h).trans hy₂
  have hm := surreal_mul_le_mul_of_nonneg_left hcomb hp₁.le
  rw [← mul_assoc, mul_inv_cancel₀ hp₁.ne', one_mul, ← mul_assoc] at hm
  have hdom := _root_.SetTheory.Surreal.rat_mul_omegaMap_lt_of_lt (n₁ * n₂ : ℚ) hgt
  push_cast at hdom
  exact hdom.not_ge hm

/-- Strict inequality on `omegaVal` implies strict inequality on positive surreal numbers. -/
theorem lt_of_omegaVal_lt {y₁ y₂ : {y : _root_.SetTheory.Surreal.{u} // 0 < y}}
    (h : omegaVal y₁ < omegaVal y₂) : y₁.1 < y₂.1 :=
  not_le.mp fun hle ↦ h.not_ge (omegaVal_mono hle)

/-- Leading real coefficient `leadingReal y` of a positive surreal number `y`. -/
noncomputable def leadingReal (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) : ℝ :=
  sSup {q : ℝ | ofReal.{u} q ≤ y.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y)}

/-- The leading real coefficient of any positive surreal number is strictly positive. -/
theorem leadingReal_pos (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y}) :
    0 < leadingReal y := by
  obtain ⟨n, hn, hL, hR⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal y
  let u := y.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y)
  have hbdd : BddAbove {q : ℝ | ofReal.{u} q ≤ u} := by
    refine ⟨(n : ℝ), fun q hq ↦ ?_⟩
    rw [← ofReal_le_ofReal_iff.{u}]
    have hn_eq : ofReal.{u} (n : ℝ) = (n : _root_.SetTheory.Surreal.{u}) := by simp
    exact hq.trans (hn_eq ▸ hR)
  have hmem : ((n : ℝ)⁻¹) ∈ {q : ℝ | ofReal.{u} q ≤ u} := by
    change ofReal.{u} (n : ℝ)⁻¹ ≤ u
    have hn_eq : ofReal.{u} (n : ℝ)⁻¹ = (n : _root_.SetTheory.Surreal.{u})⁻¹ := by simp
    exact hn_eq ▸ hL
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact hpos.trans_le (le_csSup hbdd hmem)

private theorem leadingReal_approx (y : {y : _root_.SetTheory.Surreal.{u} // 0 < y})
    {q : ℝ} (hq : 0 < q) :
    |y.1 - ofReal.{u} (leadingReal y) * _root_.SetTheory.Surreal.omegaMap (omegaVal y)| <
      ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (omegaVal y) := by
  obtain ⟨n, hn, hL, hR⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal y
  let u := y.1 * _root_.SetTheory.Surreal.omegaMap (-omegaVal y)
  let B := {t : ℝ | ofReal.{u} t ≤ u}
  have hbdd : BddAbove B := by
    refine ⟨(n : ℝ), fun t ht ↦ ofReal_le_ofReal_iff.{u}.mp ?_⟩
    have hn_eq : ofReal.{u} (n : ℝ) = (n : _root_.SetTheory.Surreal.{u}) := by simp
    exact ht.trans (hn_eq ▸ hR)
  have hne : B.Nonempty := ⟨0, by
    change ofReal.{u} 0 ≤ u
    rw [map_zero]
    exact (isAppreciablePos_pos ⟨n, hn, hL, hR⟩).le⟩
  have hlt1 : ofReal.{u} (leadingReal y - q / 2) < u := by
    obtain ⟨t, htB, hlt⟩ := exists_lt_of_lt_csSup hne
      (show leadingReal y - q / 2 < sSup B by change _ < leadingReal y; linarith)
    exact (ofReal_strictMono hlt).trans_le htB
  have hlt2 : u < ofReal.{u} (leadingReal y + q / 2) := by
    by_contra hge
    have hmem : leadingReal y + q / 2 ∈ B := not_lt.mp hge
    have hle := le_csSup hbdd hmem
    change leadingReal y + q / 2 ≤ leadingReal y at hle
    linarith
  have hu_abs : |u - ofReal.{u} (leadingReal y)| < ofReal.{u} q := by
    rw [map_sub] at hlt1
    rw [map_add] at hlt2
    have hq2 : ofReal.{u} (q / 2) < ofReal.{u} q := ofReal_strictMono (by linarith)
    rw [abs_lt]
    exact ⟨by linarith [hlt1, hq2], by linarith [hlt2, hq2]⟩
  have hwpos := _root_.SetTheory.Surreal.omegaMap_pos (omegaVal y)
  have hmul := surreal_mul_lt_mul_of_pos_right hu_abs hwpos
  have hy_eq : u * _root_.SetTheory.Surreal.omegaMap (omegaVal y) = y.1 := by
    dsimp [u]
    rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
      _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
  rwa [← abs_of_pos hwpos, ← abs_mul, sub_mul, hy_eq, abs_of_pos hwpos] at hmul

/-- Every nonzero surreal number `z ≠ 0` admits a leading real `ω`-monomial `ofReal r * ω^c`
(`r ≠ 0`) whose remainder is strictly smaller than `ofReal q * ω^c` for every `q > 0`. -/
theorem exists_leading_monomial {z : _root_.SetTheory.Surreal.{u}} (hz : z ≠ 0) :
    ∃ (c : _root_.SetTheory.Surreal.{u}) (r : ℝ), r ≠ 0 ∧
      (∀ q : ℝ, 0 < q →
        |z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c| <
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap c) ∧
      ∀ hne : 0 < |z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c|,
        omegaVal ⟨|z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c|, hne⟩ < c := by
  have hval_lt : ∀ {c : _root_.SetTheory.Surreal.{u}} {r : ℝ},
      (∀ q : ℝ, 0 < q → |z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c| <
        ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap c) →
      ∀ hne : 0 < |z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c|,
        omegaVal ⟨|z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c|, hne⟩ < c := by
    intro c r happrox hne
    by_contra hge; rw [not_lt] at hge
    let w : {y : _root_.SetTheory.Surreal.{u} // 0 < y} :=
      ⟨|z - ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap c|, hne⟩
    obtain ⟨n, hn, hL, _⟩ := isAppreciablePos_mul_omegaMap_neg_omegaVal w
    have hw_ge : (n : _root_.SetTheory.Surreal.{u})⁻¹ *
        _root_.SetTheory.Surreal.omegaMap c ≤ w.1 := by
      have hm := surreal_mul_le_mul_of_nonneg_right hL
        (_root_.SetTheory.Surreal.omegaMap_pos (omegaVal w)).le
      rw [mul_assoc, ← _root_.SetTheory.Surreal.omegaMap_add, neg_add_cancel,
        _root_.SetTheory.Surreal.omegaMap_zero, mul_one] at hm
      exact (surreal_mul_le_mul_of_nonneg_left
        (_root_.SetTheory.Surreal.omegaMap_le_omegaMap_iff.mpr hge)
        (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hm
    have hqpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hlt := happrox (n : ℝ)⁻¹ hqpos
    have hcast : ofReal.{u} (n : ℝ)⁻¹ = (n : _root_.SetTheory.Surreal.{u})⁻¹ := by simp
    rw [hcast] at hlt
    exact hlt.not_ge hw_ge
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · let y : {y : _root_.SetTheory.Surreal.{u} // 0 < y} := ⟨-z, neg_pos.mpr hneg⟩
    have happ : ∀ q : ℝ, 0 < q →
        |z - ofReal.{u} (-leadingReal y) * _root_.SetTheory.Surreal.omegaMap (omegaVal y)| <
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (omegaVal y) := by
      intro q hq
      have heq : z - ofReal.{u} (-leadingReal y) * _root_.SetTheory.Surreal.omegaMap (omegaVal y) =
          -(y.1 - ofReal.{u} (leadingReal y) * _root_.SetTheory.Surreal.omegaMap (omegaVal y)) := by
        dsimp [y]; rw [map_neg]; ring
      rw [heq, abs_neg]
      exact leadingReal_approx y hq
    exact ⟨omegaVal y, -leadingReal y, neg_ne_zero.mpr (leadingReal_pos y).ne', happ, hval_lt happ⟩
  · let y : {y : _root_.SetTheory.Surreal.{u} // 0 < y} := ⟨z, hpos⟩
    have happ : ∀ q : ℝ, 0 < q →
        |z - ofReal.{u} (leadingReal y) * _root_.SetTheory.Surreal.omegaMap (omegaVal y)| <
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (omegaVal y) :=
      fun q hq ↦ leadingReal_approx y hq
    exact ⟨omegaVal y, leadingReal y, (leadingReal_pos y).ne', happ, hval_lt happ⟩

end PaperLib.SetTheory.Surreal
