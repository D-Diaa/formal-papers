module

public import PaperLib.SetTheory.Game.SurrealHahnSeries
public import PaperLib.SetTheory.Game.SurrealReal

import PaperLib.SetTheory.Ordinal.Hessenberg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway Normal Form Isomorphism on Surreal Numbers

This module constructs Conway's normal-form evaluation map `evalSurreal` from the universe-`u`
small-support Hahn field `SurrealHahnSeries.{u}` onto `SetTheory.Surreal.{u}`, proves that it is a
surjective, strictly monotone ring isomorphism sending each monomial `single y r` to
`ofReal r * omegaMap y`, and packages the resulting ring and order isomorphisms
`normalFormRingEquiv` and `normalFormOrderIso`.

## Main definitions

* `PaperLib.SetTheory.Surreal.evalSurreal`: Conway normal-form evaluation into `Surreal.{u}`.
* `PaperLib.SetTheory.Surreal.normalFormRingEquiv`: ring isomorphism onto `Surreal.{u}`.
* `PaperLib.SetTheory.Surreal.normalFormOrderIso`: order isomorphism onto `Surreal.{u}`.

## Main results

* `PaperLib.SetTheory.Surreal.evalSurreal_single`: `evalSurreal (single y r) = ofReal r * ω^y`.
* `PaperLib.SetTheory.Surreal.evalSurreal_strictMono`: `evalSurreal` is strictly monotone.
* `PaperLib.SetTheory.Surreal.evalSurreal_add`: `evalSurreal` preserves addition.
* `PaperLib.SetTheory.Surreal.evalSurreal_mul`: `evalSurreal` preserves multiplication.
* `PaperLib.SetTheory.Surreal.evalSurreal_surjective`: `evalSurreal` is surjective onto `Surreal`.

## References

* [J. H. Conway, *On Numbers and Games*][conway2001]
* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
* [L. van den Dries and P. Ehrlich, *Fields of surreal numbers and exponentiation*][vandendries2001]
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace PaperLib.SetTheory.Surreal

open SurrealHahnSeries

private theorem surreal_mul_lt_mul_of_pos_left {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

private theorem surreal_mul_lt_mul_of_pos_right {a b c : _root_.SetTheory.Surreal.{u}}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [← sub_pos, ← sub_mul]; exact mul_pos (sub_pos.mpr h) hc

private theorem surreal_mul_left_cancel {a b c : _root_.SetTheory.Surreal.{u}}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (a⁻¹ * ·) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, one_mul] at h1

private theorem ofReal_pos {r : ℝ} (hr : 0 < r) :
    (0 : _root_.SetTheory.Surreal.{u}) < ofReal.{u} r := by
  simpa using ofReal_strictMono.{u} hr

private theorem ofReal_lt_zero {r : ℝ} (hr : r < 0) :
    ofReal.{u} r < (0 : _root_.SetTheory.Surreal.{u}) := by
  simpa using ofReal_strictMono.{u} hr

private theorem two_zpow_eq_ofReal (z : ℤ) :
    (2 : _root_.SetTheory.Surreal.{u}) ^ z = ofReal.{u} ((2 : ℝ) ^ z) := by
  have h := ofReal_ratCast.{u} ((2 : ℚ) ^ z)
  push_cast at h
  exact h.symm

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

/-! ### 1. Conway Normal-Form Pre-Game, Numericity, and Truncation Sandwich -/

private noncomputable def toRepPGame (s : _root_.SetTheory.Surreal.{u}) :
    _root_.SetTheory.PGame.{u} :=
  (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm s).toPGame

private instance instIsNumericToRepPGame (s : _root_.SetTheory.Surreal.{u}) :
    _root_.SetTheory.PGame.IsNumeric (toRepPGame.{u} s) :=
  inferInstanceAs (_root_.SetTheory.PGame.IsNumeric
    (_root_.SetTheory.SignSeq.toSurrealOrderIso.symm s).toPGame)

@[simp] private theorem mk_toRepPGame (s : _root_.SetTheory.Surreal.{u}) :
    _root_.SetTheory.Surreal.mk (toRepPGame.{u} s) = s := by
  dsimp only [toRepPGame]
  rw [← _root_.SetTheory.SignSeq.toSurreal_def,
    ← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]

private noncomputable def suppExp (f : SurrealHahnSeries.{u}) :
    @Shrink.{u} ↥(ofLex f.toLex).support f.small_support → _root_.SetTheory.Surreal.{u} :=
  fun k ↦ OrderDual.ofDual ((@equivShrink ↥(ofLex f.toLex).support f.small_support).symm k).1

private theorem coeff_suppExp_ne_zero (f : SurrealHahnSeries.{u})
    (k : @Shrink.{u} ↥(ofLex f.toLex).support f.small_support) :
    f.coeff (suppExp f k) ≠ 0 :=
  ((@equivShrink ↥(ofLex f.toLex).support f.small_support).symm k).2

private noncomputable def LMoveIdx (f : SurrealHahnSeries.{u}) : Type u :=
  {p : @Shrink.{u} ↥(ofLex f.toLex).support f.small_support × ULift.{u} Dyadic //
    (p.2.down.toRat : ℝ) < f.coeff (suppExp f p.1)}

private noncomputable def RMoveIdx (f : SurrealHahnSeries.{u}) : Type u :=
  {p : @Shrink.{u} ↥(ofLex f.toLex).support f.small_support × ULift.{u} Dyadic //
    f.coeff (suppExp f p.1) < (p.2.down.toRat : ℝ)}

private noncomputable def normalFormPGameAux (f : SurrealHahnSeries.{u})
    (ih : ∀ g : SurrealHahnSeries.{u}, InvImage (· < ·) ordType g f →
      _root_.SetTheory.Surreal.{u}) : _root_.SetTheory.PGame.{u} :=
  _root_.SetTheory.PGame.mk (LMoveIdx f) (RMoveIdx f)
    (fun p ↦ toRepPGame.{u}
      (ih (truncGT (suppExp f p.1.1) f) (ordType_truncGT_lt (coeff_suppExp_ne_zero f p.1.1)) +
        ofReal.{u} (p.1.2.down.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap (suppExp f p.1.1)))
    (fun p ↦ toRepPGame.{u}
      (ih (truncGT (suppExp f p.1.1) f) (ordType_truncGT_lt (coeff_suppExp_ne_zero f p.1.1)) +
        ofReal.{u} (p.1.2.down.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap (suppExp f p.1.1)))

private noncomputable def evalSurrealStep (f : SurrealHahnSeries.{u})
    (ih : ∀ g : SurrealHahnSeries.{u}, InvImage (· < ·) ordType g f →
      _root_.SetTheory.Surreal.{u}) : _root_.SetTheory.Surreal.{u} := by
  classical
  let P := normalFormPGameAux f ih
  exact if hP : _root_.SetTheory.PGame.IsNumeric P then @SetTheory.Surreal.mk P hP else 0

/-- Conway normal-form evaluation map sending a universe-small surreal Hahn series `f` to the
surreal number represented by its recursive dyadic-perturbation pre-game. -/
noncomputable def evalSurreal : SurrealHahnSeries.{u} → _root_.SetTheory.Surreal.{u} :=
  (InvImage.wf ordType wellFounded_lt).fix evalSurrealStep

private theorem evalSurreal_eq (f : SurrealHahnSeries.{u}) :
    evalSurreal f = evalSurrealStep f (fun g _ ↦ evalSurreal g) :=
  WellFounded.fix_eq (InvImage.wf ordType wellFounded_lt) evalSurrealStep f

private noncomputable def normalFormPGame (f : SurrealHahnSeries.{u}) :
    _root_.SetTheory.PGame.{u} :=
  normalFormPGameAux f (fun g _ ↦ evalSurreal g)

private theorem ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap {a b : ℝ} (hb : 0 < b)
    {x y : _root_.SetTheory.Surreal.{u}} (hxy : x < y) :
    ofReal.{u} a * _root_.SetTheory.Surreal.omegaMap x <
      ofReal.{u} b * _root_.SetTheory.Surreal.omegaMap y := by
  have hd := ofReal_mul_omegaMap_lt_of_lt (a / b) hxy
  have hm := surreal_mul_lt_mul_of_pos_left hd (ofReal_pos hb)
  rwa [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hb.ne'] at hm

private theorem evalSurreal_spec_of_ordType_le (o : Ordinal.{u + 1}) :
    ∀ f : SurrealHahnSeries.{u}, ordType f ≤ o →
      _root_.SetTheory.PGame.IsNumeric (normalFormPGame f) ∧
      (∀ y₀ : _root_.SetTheory.Surreal.{u}, ∀ r₁ : ℝ, r₁ < f.coeff y₀ →
        evalSurreal (truncGT y₀ f) + ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ <
          evalSurreal f) ∧
      (∀ y₀ : _root_.SetTheory.Surreal.{u}, ∀ r₂ : ℝ, f.coeff y₀ < r₂ →
        evalSurreal f <
          evalSurreal (truncGT y₀ f) + ofReal.{u} r₂ * _root_.SetTheory.Surreal.omegaMap y₀) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro f hfo
    have hnum : _root_.SetTheory.PGame.IsNumeric (normalFormPGame f) := by
      refine _root_.SetTheory.PGame.isNumeric_mk_iff.mpr
        ⟨fun i j ↦ ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
      rw [← _root_.SetTheory.Surreal.mk_lt_mk]
      dsimp only
      rw [mk_toRepPGame, mk_toRepPGame]
      let y₁ := suppExp f i.1.1
      let y₂ := suppExp f j.1.1
      let q₁ : ℝ := (i.1.2.down.toRat : ℝ)
      let q₂ : ℝ := (j.1.2.down.toRat : ℝ)
      have hq₁ : q₁ < f.coeff y₁ := i.2
      have hq₂ : f.coeff y₂ < q₂ := j.2
      have hy₁_ne : f.coeff y₁ ≠ 0 := coeff_suppExp_ne_zero f i.1.1
      have hy₂_ne : f.coeff y₂ ≠ 0 := coeff_suppExp_ne_zero f j.1.1
      change evalSurreal (truncGT y₁ f) + ofReal.{u} q₁ * _root_.SetTheory.Surreal.omegaMap y₁ <
        evalSurreal (truncGT y₂ f) + ofReal.{u} q₂ * _root_.SetTheory.Surreal.omegaMap y₂
      rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
      · have hot : ordType (truncGT y₁ f) < o := (ordType_truncGT_lt hy₁_ne).trans_le hfo
        have hc_eq : (truncGT y₁ f).coeff y₂ = f.coeff y₂ := by
          rw [coeff_truncGT]; simp [hlt]
        have hm_gt : (truncGT y₁ f).coeff y₂ < (f.coeff y₂ + q₂) / 2 := by
          rw [hc_eq]; linarith
        have hup := (ih _ hot (truncGT y₁ f) le_rfl).2.2 y₂ ((f.coeff y₂ + q₂) / 2) hm_gt
        rw [truncGT_truncGT_of_le hlt.le] at hup
        have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
          (a := q₁) (b := (q₂ - f.coeff y₂) / 2) (by linarith) hlt
        have hsum := add_lt_add hup hdom
        have hrhs : ofReal.{u} ((f.coeff y₂ + q₂) / 2) * _root_.SetTheory.Surreal.omegaMap y₂ +
            ofReal.{u} ((q₂ - f.coeff y₂) / 2) * _root_.SetTheory.Surreal.omegaMap y₂ =
            ofReal.{u} q₂ * _root_.SetTheory.Surreal.omegaMap y₂ := by
          have h1 : q₂ = (f.coeff y₂ + q₂) / 2 + (q₂ - f.coeff y₂) / 2 := by ring
          nth_rw 3 [h1]; rw [map_add]; ring
        rwa [add_assoc, hrhs] at hsum
      · rw [heq]
        exact add_lt_add_right (surreal_mul_lt_mul_of_pos_right
          (ofReal_strictMono.{u} ((heq ▸ hq₁).trans hq₂))
          (_root_.SetTheory.Surreal.omegaMap_pos y₂)) _
      · have hot : ordType (truncGT y₂ f) < o := (ordType_truncGT_lt hy₂_ne).trans_le hfo
        have hc_eq : (truncGT y₂ f).coeff y₁ = f.coeff y₁ := by
          rw [coeff_truncGT]; simp [hgt]
        have hm_lt : (q₁ + f.coeff y₁) / 2 < (truncGT y₂ f).coeff y₁ := by
          rw [hc_eq]; linarith
        have hlow := (ih _ hot (truncGT y₂ f) le_rfl).2.1 y₁ ((q₁ + f.coeff y₁) / 2) hm_lt
        rw [truncGT_truncGT_of_le hgt.le] at hlow
        have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
          (a := -q₂) (b := (f.coeff y₁ - q₁) / 2) (by linarith) hgt
        have hneg : -(ofReal.{u} ((f.coeff y₁ - q₁) / 2) * _root_.SetTheory.Surreal.omegaMap y₁) <
            ofReal.{u} q₂ * _root_.SetTheory.Surreal.omegaMap y₂ := by
          have h1 : ofReal.{u} (-q₂) * _root_.SetTheory.Surreal.omegaMap y₂ =
              -(ofReal.{u} q₂ * _root_.SetTheory.Surreal.omegaMap y₂) := by
            rw [map_neg]; ring
          rw [h1] at hdom; linarith
        have hsum := add_lt_add hlow hneg
        have hlhs : ofReal.{u} ((q₁ + f.coeff y₁) / 2) * _root_.SetTheory.Surreal.omegaMap y₁ +
            -(ofReal.{u} ((f.coeff y₁ - q₁) / 2) * _root_.SetTheory.Surreal.omegaMap y₁) =
            ofReal.{u} q₁ * _root_.SetTheory.Surreal.omegaMap y₁ := by
          have h1 : q₁ = (q₁ + f.coeff y₁) / 2 - (f.coeff y₁ - q₁) / 2 := by ring
          nth_rw 3 [h1]; rw [map_sub]; ring
        rwa [add_assoc, hlhs] at hsum
    have heval_mk : evalSurreal f = @SetTheory.Surreal.mk (normalFormPGame f) hnum := by
      classical
      rw [evalSurreal_eq]; unfold evalSurrealStep
      change (if hP : _root_.SetTheory.PGame.IsNumeric (normalFormPGame f) then
        @SetTheory.Surreal.mk (normalFormPGame f) hP else 0) = _
      split_ifs; rfl
    have hsuppL : ∀ {y₀ : _root_.SetTheory.Surreal.{u}}, f.coeff y₀ ≠ 0 → ∀ r₁ : ℝ,
        r₁ < f.coeff y₀ →
        evalSurreal (truncGT y₀ f) + ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ <
          evalSurreal f := by
      intro y₀ hy₀ r₁ hr₁
      obtain ⟨d, hdr₁, hdf⟩ := exists_dyadic_btwn_real hr₁
      let k := @equivShrink ↥(ofLex f.toLex).support f.small_support ⟨OrderDual.toDual y₀, hy₀⟩
      have hk : suppExp f k = y₀ := by simp [suppExp, k]
      let i : (normalFormPGame f).LeftMoves := ⟨(k, ULift.up d), hk ▸ hdf⟩
      have hmv : @SetTheory.Surreal.mk ((normalFormPGame f).moveLeft i)
          (@SetTheory.PGame.IsNumeric.moveLeft _ hnum i) < evalSurreal f := by
        rw [heval_mk]
        exact (@SetTheory.Surreal.mk_lt_mk _ _ _ hnum).mpr
          (@SetTheory.PGame.IsNumeric.moveLeft_lt _ hnum i)
      have hmk_i : @SetTheory.Surreal.mk ((normalFormPGame f).moveLeft i)
          (@SetTheory.PGame.IsNumeric.moveLeft _ hnum i) =
          evalSurreal (truncGT y₀ f) +
            ofReal.{u} (d.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y₀ := by
        change _root_.SetTheory.Surreal.mk (toRepPGame.{u} _) = _
        rw [mk_toRepPGame]; dsimp only [i]; rw [hk]
      have hlt_d : ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ <
          ofReal.{u} (d.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y₀ :=
        surreal_mul_lt_mul_of_pos_right (ofReal_strictMono.{u} hdr₁)
          (_root_.SetTheory.Surreal.omegaMap_pos y₀)
      exact (add_lt_add_right hlt_d _).trans (hmk_i ▸ hmv)
    have hsuppR : ∀ {y₀ : _root_.SetTheory.Surreal.{u}}, f.coeff y₀ ≠ 0 → ∀ r₂ : ℝ,
        f.coeff y₀ < r₂ →
        evalSurreal f <
          evalSurreal (truncGT y₀ f) + ofReal.{u} r₂ * _root_.SetTheory.Surreal.omegaMap y₀ := by
      intro y₀ hy₀ r₂ hr₂
      obtain ⟨d, hdf, hdr₂⟩ := exists_dyadic_btwn_real hr₂
      let k := @equivShrink ↥(ofLex f.toLex).support f.small_support ⟨OrderDual.toDual y₀, hy₀⟩
      have hk : suppExp f k = y₀ := by simp [suppExp, k]
      let j : (normalFormPGame f).RightMoves := ⟨(k, ULift.up d), hk ▸ hdf⟩
      have hmv : evalSurreal f < @SetTheory.Surreal.mk ((normalFormPGame f).moveRight j)
          (@SetTheory.PGame.IsNumeric.moveRight _ hnum j) := by
        rw [heval_mk]
        exact (@SetTheory.Surreal.mk_lt_mk _ _ hnum _).mpr
          (@SetTheory.PGame.IsNumeric.lt_moveRight _ hnum j)
      have hmk_j : @SetTheory.Surreal.mk ((normalFormPGame f).moveRight j)
          (@SetTheory.PGame.IsNumeric.moveRight _ hnum j) =
          evalSurreal (truncGT y₀ f) +
            ofReal.{u} (d.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y₀ := by
        change _root_.SetTheory.Surreal.mk (toRepPGame.{u} _) = _
        rw [mk_toRepPGame]; dsimp only [j]; rw [hk]
      have hlt_d : ofReal.{u} (d.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y₀ <
          ofReal.{u} r₂ * _root_.SetTheory.Surreal.omegaMap y₀ :=
        surreal_mul_lt_mul_of_pos_right (ofReal_strictMono.{u} hdr₂)
          (_root_.SetTheory.Surreal.omegaMap_pos y₀)
      exact (hmv.trans_eq hmk_j).trans (add_lt_add_right hlt_d _)
    refine ⟨hnum, fun y₀ r₁ hr₁ ↦ ?_, fun y₀ r₂ hr₂ ↦ ?_⟩
    · by_cases hy₀ : f.coeff y₀ ≠ 0
      · exact hsuppL hy₀ r₁ hr₁
      · rw [not_not] at hy₀
        have hr₁_neg : r₁ < 0 := hy₀ ▸ hr₁
        let Slow : Set (OrderDual _root_.SetTheory.Surreal.{u}) :=
          {w ∈ (ofLex f.toLex).support | OrderDual.toDual y₀ < w}
        by_cases hne : Slow.Nonempty
        · have hwf : Slow.IsWF := (ofLex f.toLex).isWF_support.subset (fun _ hw ↦ hw.1)
          let w₁ := hwf.min hne
          have hw₁_mem : w₁ ∈ Slow := hwf.min_mem hne
          let y₁ := OrderDual.ofDual w₁
          have hy₁_ne : f.coeff y₁ ≠ 0 := hw₁_mem.1
          have hy₁_lt : y₁ < y₀ := hw₁_mem.2
          have htrunc_eq : truncGT y₁ f = truncGT y₀ f := by
            refine ext_coeff fun z ↦ ?_
            rw [coeff_truncGT, coeff_truncGT]
            rcases lt_trichotomy y₀ z with h1 | rfl | h2
            · simp [hy₁_lt.trans h1, h1]
            · simp [hy₁_lt, hy₀]
            · simp only [h2.not_gt, ↓reduceIte]; split_ifs with h3
              · by_contra hcz; exact h3.not_ge (hwf.min_le hne ⟨hcz, h2⟩)
              · rfl
          have hlow := hsuppL hy₁_ne (f.coeff y₁ - 1) (by linarith)
          rw [htrunc_eq] at hlow
          have hm := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
            (a := 1 - f.coeff y₁) (b := -r₁) (neg_pos.mpr hr₁_neg) hy₁_lt
          have heq1 : ofReal.{u} (1 - f.coeff y₁) * _root_.SetTheory.Surreal.omegaMap y₁ =
              -(ofReal.{u} (f.coeff y₁ - 1) * _root_.SetTheory.Surreal.omegaMap y₁) := by
            rw [show 1 - f.coeff y₁ = -(f.coeff y₁ - 1) by ring, map_neg]; ring
          have heq2 : ofReal.{u} (-r₁) * _root_.SetTheory.Surreal.omegaMap y₀ =
              -(ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀) := by
            rw [map_neg]; ring
          rw [heq1, heq2] at hm
          exact (add_lt_add_right (show ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ <
            ofReal.{u} (f.coeff y₁ - 1) * _root_.SetTheory.Surreal.omegaMap y₁ by linarith)
            _).trans hlow
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have htrunc_self : truncGT y₀ f = f := by
            refine ext_coeff fun z ↦ ?_
            rw [coeff_truncGT]; split_ifs with hz
            · rfl
            · symm; by_contra hcz
              rcases (not_lt.mp hz).eq_or_lt with rfl | hlt
              · exact hcz hy₀
              · have hmem : OrderDual.toDual z ∈ Slow := ⟨hcz, hlt⟩
                rw [hne] at hmem; exact hmem
          rw [htrunc_self]
          have hneg : ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ < 0 := by
            have h1 := surreal_mul_lt_mul_of_pos_right (ofReal_lt_zero hr₁_neg)
              (_root_.SetTheory.Surreal.omegaMap_pos y₀)
            rwa [zero_mul] at h1
          linarith
    · by_cases hy₀ : f.coeff y₀ ≠ 0
      · exact hsuppR hy₀ r₂ hr₂
      · rw [not_not] at hy₀
        have hr₂_pos : 0 < r₂ := hy₀ ▸ hr₂
        let Slow : Set (OrderDual _root_.SetTheory.Surreal.{u}) :=
          {w ∈ (ofLex f.toLex).support | OrderDual.toDual y₀ < w}
        by_cases hne : Slow.Nonempty
        · have hwf : Slow.IsWF := (ofLex f.toLex).isWF_support.subset (fun _ hw ↦ hw.1)
          let w₁ := hwf.min hne
          have hw₁_mem : w₁ ∈ Slow := hwf.min_mem hne
          let y₁ := OrderDual.ofDual w₁
          have hy₁_ne : f.coeff y₁ ≠ 0 := hw₁_mem.1
          have hy₁_lt : y₁ < y₀ := hw₁_mem.2
          have htrunc_eq : truncGT y₁ f = truncGT y₀ f := by
            refine ext_coeff fun z ↦ ?_
            rw [coeff_truncGT, coeff_truncGT]
            rcases lt_trichotomy y₀ z with h1 | rfl | h2
            · simp [hy₁_lt.trans h1, h1]
            · simp [hy₁_lt, hy₀]
            · simp only [h2.not_gt, ↓reduceIte]; split_ifs with h3
              · by_contra hcz; exact h3.not_ge (hwf.min_le hne ⟨hcz, h2⟩)
              · rfl
          have hhigh := hsuppR hy₁_ne (f.coeff y₁ + 1) (by linarith)
          rw [htrunc_eq] at hhigh
          have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
            (a := f.coeff y₁ + 1) hr₂_pos hy₁_lt
          exact hhigh.trans (add_lt_add_right hdom _)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have htrunc_self : truncGT y₀ f = f := by
            refine ext_coeff fun z ↦ ?_
            rw [coeff_truncGT]; split_ifs with hz
            · rfl
            · symm; by_contra hcz
              rcases (not_lt.mp hz).eq_or_lt with rfl | hlt
              · exact hcz hy₀
              · have hmem : OrderDual.toDual z ∈ Slow := ⟨hcz, hlt⟩
                rw [hne] at hmem; exact hmem
          rw [htrunc_self]
          have hpos : 0 < ofReal.{u} r₂ * _root_.SetTheory.Surreal.omegaMap y₀ :=
            mul_pos (ofReal_pos hr₂_pos) (_root_.SetTheory.Surreal.omegaMap_pos y₀)
          linarith

private instance instIsNumericNormalFormPGame (f : SurrealHahnSeries.{u}) :
    _root_.SetTheory.PGame.IsNumeric (normalFormPGame f) :=
  (evalSurreal_spec_of_ordType_le (ordType f) f le_rfl).1

private theorem evalSurreal_eq_mk (f : SurrealHahnSeries.{u}) :
    evalSurreal f = _root_.SetTheory.Surreal.mk (normalFormPGame f) := by
  classical
  rw [evalSurreal_eq]; unfold evalSurrealStep
  change (if hP : _root_.SetTheory.PGame.IsNumeric (normalFormPGame f) then
    @SetTheory.Surreal.mk (normalFormPGame f) hP else 0) = _
  split_ifs with hP
  · rfl
  · exact (hP (instIsNumericNormalFormPGame f)).elim

private theorem evalSurreal_gt_of_lt_coeff (f : SurrealHahnSeries.{u})
    (y₀ : _root_.SetTheory.Surreal.{u}) {r₁ : ℝ} (h : r₁ < f.coeff y₀) :
    evalSurreal (truncGT y₀ f) + ofReal.{u} r₁ * _root_.SetTheory.Surreal.omegaMap y₀ <
      evalSurreal f :=
  (evalSurreal_spec_of_ordType_le (ordType f) f le_rfl).2.1 y₀ r₁ h

private theorem evalSurreal_lt_of_coeff_lt (f : SurrealHahnSeries.{u})
    (y₀ : _root_.SetTheory.Surreal.{u}) {r₂ : ℝ} (h : f.coeff y₀ < r₂) :
    evalSurreal f <
      evalSurreal (truncGT y₀ f) + ofReal.{u} r₂ * _root_.SetTheory.Surreal.omegaMap y₀ :=
  (evalSurreal_spec_of_ordType_le (ordType f) f le_rfl).2.2 y₀ r₂ h

private theorem mk_normalFormPGame_moveLeft (f : SurrealHahnSeries.{u})
    (i : (normalFormPGame f).LeftMoves) :
    _root_.SetTheory.Surreal.mk ((normalFormPGame f).moveLeft i) =
      evalSurreal (truncGT (suppExp f i.1.1) f) +
        ofReal.{u} (i.1.2.down.toRat : ℝ) *
          _root_.SetTheory.Surreal.omegaMap (suppExp f i.1.1) :=
  mk_toRepPGame _

private theorem mk_normalFormPGame_moveRight (f : SurrealHahnSeries.{u})
    (j : (normalFormPGame f).RightMoves) :
    _root_.SetTheory.Surreal.mk ((normalFormPGame f).moveRight j) =
      evalSurreal (truncGT (suppExp f j.1.1) f) +
        ofReal.{u} (j.1.2.down.toRat : ℝ) *
          _root_.SetTheory.Surreal.omegaMap (suppExp f j.1.1) :=
  mk_toRepPGame _

/-- `evalSurreal` is strictly monotone on `SurrealHahnSeries.{u}`. -/
theorem evalSurreal_strictMono : StrictMono (evalSurreal.{u}) := by
  intro f g hfg
  obtain ⟨w₀, hpre, hlt⟩ := (HahnSeries.lt_iff f.toLex g.toLex).mp hfg
  let y₀ := OrderDual.ofDual w₀
  have htrunc : truncGT y₀ f = truncGT y₀ g := by
    refine ext_coeff fun z ↦ ?_
    rw [coeff_truncGT, coeff_truncGT]; split_ifs with hz
    · exact hpre (OrderDual.toDual z) hz
    · rfl
  have hlt' : f.coeff y₀ < g.coeff y₀ := hlt
  let m := (f.coeff y₀ + g.coeff y₀) / 2
  have h1 := evalSurreal_lt_of_coeff_lt f y₀ (show f.coeff y₀ < m by dsimp [m]; linarith)
  have h2 := evalSurreal_gt_of_lt_coeff g y₀ (show m < g.coeff y₀ by dsimp [m]; linarith)
  exact (h1.trans_eq (by rw [htrunc])).trans h2

@[simp] private theorem evalSurreal_zero : evalSurreal (0 : SurrealHahnSeries.{u}) = 0 := by
  rw [evalSurreal_eq_mk, ← _root_.SetTheory.Surreal.mk_zero]
  refine mk_eq_of_pgame_equiv
    (_root_.SetTheory.PGame.le_of_forall_lf
      (fun i ↦ (coeff_suppExp_ne_zero 0 i.1.1 rfl).elim) isEmptyElim)
    (_root_.SetTheory.PGame.le_of_forall_lf isEmptyElim
      (fun j ↦ (coeff_suppExp_ne_zero 0 j.1.1 rfl).elim))

/-! ### 2. Monomials, Additivity, and Factored Conway Product Multiplicativity -/

/-- Evaluation of a monomial Hahn series `single y r` equals `ofReal r * omegaMap y`. -/
@[simp]
theorem evalSurreal_single (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    evalSurreal (single y r) =
      ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap y := by
  let sy := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm y
  have hsy : sy.toSurreal = y := by
    rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have hmk_om : _root_.SetTheory.Surreal.omegaMap y =
      _root_.SetTheory.Surreal.mk (_root_.SetTheory.omegaPGame sy) := by
    rw [_root_.SetTheory.mk_omegaPGame, hsy]
  rw [evalSurreal_eq_mk, ← realPGame_mk_eq_ofReal.{u} r, hmk_om]
  refine mk_eq_mk_mul_of_bounds _ _ _
    (fun i ↦ lf_of_mk_lt_mk ?_) (fun i₁ j₂ ↦ ?_) (fun j₁ i₂ ↦ ?_)
    (fun i₁ i₂ ↦ ?_) (fun j₁ j₂ ↦ ?_) (fun j ↦ lf_of_mk_lt_mk ?_)
  · rw [mk_normalFormPGame_moveLeft, _root_.SetTheory.Surreal.mk_mul, realPGame_mk_eq_ofReal,
      ← hmk_om]
    have hz : suppExp (single y r) i.1.1 = y := by
      by_contra hne; exact coeff_suppExp_ne_zero _ i.1.1 (coeff_single_of_ne hne r)
    have hq : (i.1.2.down.toRat : ℝ) < r := by have h := i.2; rwa [hz, coeff_single_same] at h
    rw [hz, truncGT_single_self, evalSurreal_zero, zero_add]
    exact surreal_mul_lt_mul_of_pos_right (ofReal_strictMono.{u} hq)
      (_root_.SetTheory.Surreal.omegaMap_pos y)
  · rw [← evalSurreal_eq_mk, mk_mul_moveRight_inl, realPGame_mk_eq_ofReal,
      _root_.SetTheory.mk_omegaPGame, hsy]
    obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveLeft_cases r i₁
    obtain ⟨β, hβ, z, hm, hmk₂⟩ := _root_.SetTheory.omegaPGame_moveRight_cases j₂
    rw [hmk₁, hmk₂, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal]
    have hy_lt : y < (sy.prefix β).toSurreal :=
      hsy ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
        (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
    have hup := evalSurreal_lt_of_coeff_lt (single y r) y
      (r₂ := r + 1) (by rw [coeff_single_same]; linarith)
    rw [truncGT_single_self, evalSurreal_zero, zero_add] at hup
    have hpos : 0 < (r - (d₁.toRat : ℝ)) * (2 : ℝ) ^ z :=
      mul_pos (sub_pos.mpr hd₁) (zpow_pos (by norm_num) z)
    have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
      (a := r + 1 - (d₁.toRat : ℝ)) hpos hy_lt
    have halg1 : ofReal.{u} (r + 1) * _root_.SetTheory.Surreal.omegaMap y =
        ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} (r + 1 - (d₁.toRat : ℝ)) * _root_.SetTheory.Surreal.omegaMap y := by
      rw [map_sub, map_add, map_one]; ring
    have halg2 : ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
        ofReal.{u} r * (ofReal.{u} ((2 : ℝ) ^ z) *
          _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal) -
        ofReal.{u} (d₁.toRat : ℝ) * (ofReal.{u} ((2 : ℝ) ^ z) *
          _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal) =
        ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} ((r - (d₁.toRat : ℝ)) * (2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal := by
      rw [map_mul, map_sub]; ring
    rw [halg2]; exact hup.trans (halg1 ▸ add_lt_add_right hdom _)
  · rw [← evalSurreal_eq_mk, mk_mul_moveRight_inr, realPGame_mk_eq_ofReal,
      _root_.SetTheory.mk_omegaPGame, hsy]
    obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveRight_cases r j₁
    rw [hmk₁]
    rcases _root_.SetTheory.omegaPGame_moveLeft_cases i₂ with h0 | ⟨α, hα, z, hp, hmk₂⟩
    · rw [h0, mul_zero, mul_zero, add_zero, sub_zero]
      have hup := evalSurreal_lt_of_coeff_lt (single y r) y
        (r₂ := (d₁.toRat : ℝ)) (by rw [coeff_single_same]; exact hd₁)
      rwa [truncGT_single_self, evalSurreal_zero, zero_add] at hup
    · rw [hmk₂, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal]
      have hy_gt : (sy.prefix α).toSurreal < y :=
        hsy ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
          (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp)
      let m := (r + (d₁.toRat : ℝ)) / 2
      have hup := evalSurreal_lt_of_coeff_lt (single y r) y
        (r₂ := m) (by rw [coeff_single_same]; dsimp [m]; linarith)
      rw [truncGT_single_self, evalSurreal_zero, zero_add] at hup
      have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
        (a := ((d₁.toRat : ℝ) - r) * (2 : ℝ) ^ z)
        (b := ((d₁.toRat : ℝ) - r) / 2) (by linarith) hy_gt
      have halg : ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} r * (ofReal.{u} ((2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) -
          ofReal.{u} (d₁.toRat : ℝ) * (ofReal.{u} ((2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) =
          ofReal.{u} m * _root_.SetTheory.Surreal.omegaMap y +
            (ofReal.{u} (((d₁.toRat : ℝ) - r) / 2) * _root_.SetTheory.Surreal.omegaMap y -
              ofReal.{u} (((d₁.toRat : ℝ) - r) * (2 : ℝ) ^ z) *
                _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) := by
        have hm_eq : (d₁.toRat : ℝ) = m + ((d₁.toRat : ℝ) - r) / 2 := by dsimp [m]; ring
        rw [map_mul, map_sub]; nth_rw 1 [hm_eq]; rw [map_add]; ring
      rw [halg]; exact hup.trans (lt_add_of_pos_right _ (sub_pos.mpr hdom))
  · rw [← evalSurreal_eq_mk, mk_mul_moveLeft_inl, realPGame_mk_eq_ofReal,
      _root_.SetTheory.mk_omegaPGame, hsy]
    obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveLeft_cases r i₁
    rw [hmk₁]
    rcases _root_.SetTheory.omegaPGame_moveLeft_cases i₂ with h0 | ⟨α, hα, z, hp, hmk₂⟩
    · rw [h0, mul_zero, mul_zero, add_zero, sub_zero]
      have hlow := evalSurreal_gt_of_lt_coeff (single y r) y
        (r₁ := (d₁.toRat : ℝ)) (by rw [coeff_single_same]; exact hd₁)
      rwa [truncGT_single_self, evalSurreal_zero, zero_add] at hlow
    · rw [hmk₂, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal]
      have hy_gt : (sy.prefix α).toSurreal < y :=
        hsy ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
          (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp)
      let m := ((d₁.toRat : ℝ) + r) / 2
      have hlow := evalSurreal_gt_of_lt_coeff (single y r) y
        (r₁ := m) (by rw [coeff_single_same]; dsimp [m]; linarith)
      rw [truncGT_single_self, evalSurreal_zero, zero_add] at hlow
      have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
        (a := (r - (d₁.toRat : ℝ)) * (2 : ℝ) ^ z)
        (b := (r - (d₁.toRat : ℝ)) / 2) (by linarith) hy_gt
      have halg : ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} r * (ofReal.{u} ((2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) -
          ofReal.{u} (d₁.toRat : ℝ) * (ofReal.{u} ((2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) =
          ofReal.{u} m * _root_.SetTheory.Surreal.omegaMap y -
            (ofReal.{u} ((r - (d₁.toRat : ℝ)) / 2) * _root_.SetTheory.Surreal.omegaMap y -
              ofReal.{u} ((r - (d₁.toRat : ℝ)) * (2 : ℝ) ^ z) *
                _root_.SetTheory.Surreal.omegaMap (sy.prefix α).toSurreal) := by
        have hm_eq : (d₁.toRat : ℝ) = m - (r - (d₁.toRat : ℝ)) / 2 := by dsimp [m]; ring
        rw [map_mul, map_sub]; nth_rw 1 [hm_eq]; rw [map_sub]; ring
      rw [halg]; exact (sub_lt_self _ (sub_pos.mpr hdom)).trans hlow
  · rw [← evalSurreal_eq_mk, mk_mul_moveLeft_inr, realPGame_mk_eq_ofReal,
      _root_.SetTheory.mk_omegaPGame, hsy]
    obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveRight_cases r j₁
    obtain ⟨β, hβ, z, hm, hmk₂⟩ := _root_.SetTheory.omegaPGame_moveRight_cases j₂
    rw [hmk₁, hmk₂, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal]
    have hy_lt : y < (sy.prefix β).toSurreal :=
      hsy ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
        (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
    have hlow := evalSurreal_gt_of_lt_coeff (single y r) y
      (r₁ := r - 1) (by rw [coeff_single_same]; linarith)
    rw [truncGT_single_self, evalSurreal_zero, zero_add] at hlow
    have hpos : 0 < ((d₁.toRat : ℝ) - r) * (2 : ℝ) ^ z :=
      mul_pos (sub_pos.mpr hd₁) (zpow_pos (by norm_num) z)
    have hdom := ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u}
      (a := (d₁.toRat : ℝ) - (r - 1)) hpos hy_lt
    have halg : ofReal.{u} (d₁.toRat : ℝ) * _root_.SetTheory.Surreal.omegaMap y +
        ofReal.{u} r * (ofReal.{u} ((2 : ℝ) ^ z) *
          _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal) -
        ofReal.{u} (d₁.toRat : ℝ) * (ofReal.{u} ((2 : ℝ) ^ z) *
          _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal) =
        ofReal.{u} (r - 1) * _root_.SetTheory.Surreal.omegaMap y -
          (ofReal.{u} (((d₁.toRat : ℝ) - r) * (2 : ℝ) ^ z) *
            _root_.SetTheory.Surreal.omegaMap (sy.prefix β).toSurreal -
            ofReal.{u} ((d₁.toRat : ℝ) - (r - 1)) *
              _root_.SetTheory.Surreal.omegaMap y) := by
      have h1 : ofReal.{u} (d₁.toRat : ℝ) =
          ofReal.{u} (r - 1) + ofReal.{u} ((d₁.toRat : ℝ) - (r - 1)) := by
        rw [← map_add]; congr 1; ring
      have h2 : ofReal.{u} (((d₁.toRat : ℝ) - r) * (2 : ℝ) ^ z) =
          (ofReal.{u} (d₁.toRat : ℝ) - ofReal.{u} r) * ofReal.{u} ((2 : ℝ) ^ z) := by
        rw [map_mul, map_sub]
      rw [h2]; nth_rw 1 [h1]; ring
    rw [halg]; exact (sub_lt_self _ (sub_pos.mpr hdom)).trans hlow
  · rw [mk_normalFormPGame_moveRight, _root_.SetTheory.Surreal.mk_mul, realPGame_mk_eq_ofReal,
      ← hmk_om]
    have hz : suppExp (single y r) j.1.1 = y := by
      by_contra hne; exact coeff_suppExp_ne_zero _ j.1.1 (coeff_single_of_ne hne r)
    have hq : r < (j.1.2.down.toRat : ℝ) := by have h := j.2; rwa [hz, coeff_single_same] at h
    rw [hz, truncGT_single_self, evalSurreal_zero, zero_add]
    exact surreal_mul_lt_mul_of_pos_right (ofReal_strictMono.{u} hq)
      (_root_.SetTheory.Surreal.omegaMap_pos y)

@[simp] private theorem evalSurreal_one : evalSurreal (1 : SurrealHahnSeries.{u}) = 1 := by
  rw [← single_zero_one, evalSurreal_single, map_one, _root_.SetTheory.Surreal.omegaMap_zero,
    mul_one]

/-- `evalSurreal` preserves addition on `SurrealHahnSeries.{u}`. -/
theorem evalSurreal_add (f g : SurrealHahnSeries.{u}) :
    evalSurreal (f + g) = evalSurreal f + evalSurreal g := by
  suffices ∀ (o : Ordinal.{u + 1}) (f g : SurrealHahnSeries.{u}),
      Ordinal.nadd (ordType f) (ordType g) ≤ o →
      evalSurreal (f + g) = evalSurreal f + evalSurreal g from
    this _ f g le_rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro f g hfg
    have hih_trunc : ∀ y : _root_.SetTheory.Surreal.{u},
        f.coeff y ≠ 0 ∨ g.coeff y ≠ 0 →
        evalSurreal (truncGT y (f + g)) =
          evalSurreal (truncGT y f) + evalSurreal (truncGT y g) := by
      intro y hy
      rw [truncGT_add]
      refine ih _ (lt_of_lt_of_le ?_ hfg) _ _ le_rfl
      rcases hy with hfy | hgy
      · exact Ordinal.nadd_lt_nadd_of_lt_of_le (ordType_truncGT_lt hfy) (ordType_truncGT_le y g)
      · exact Ordinal.nadd_lt_nadd_of_le_of_lt (ordType_truncGT_le y f) (ordType_truncGT_lt hgy)
    have hor_of_add : ∀ {y : _root_.SetTheory.Surreal.{u}},
        (f + g).coeff y ≠ 0 → f.coeff y ≠ 0 ∨ g.coeff y ≠ 0 := by
      intro y hy; by_contra h; push Not at h
      exact hy (by rw [coeff_add, h.1, h.2, add_zero])
    have hleft_step : ∀ (a b : SurrealHahnSeries.{u})
        (_hih : ∀ y, a.coeff y ≠ 0 →
          evalSurreal (truncGT y (a + b)) =
            evalSurreal (truncGT y a) + evalSurreal (truncGT y b))
        (i₁ : (normalFormPGame a).LeftMoves),
        evalSurreal (truncGT (suppExp a i₁.1.1) a) +
          ofReal.{u} (i₁.1.2.down.toRat : ℝ) *
            _root_.SetTheory.Surreal.omegaMap (suppExp a i₁.1.1) + evalSurreal b <
          evalSurreal (a + b) := by
      intro a b hih i₁
      let y := suppExp a i₁.1.1
      let q₁ : ℝ := (i₁.1.2.down.toRat : ℝ)
      let δ := (a.coeff y - q₁) / 2
      have hlow := evalSurreal_gt_of_lt_coeff (a + b) y
        (r₁ := a.coeff y + b.coeff y - δ) (by rw [coeff_add]; dsimp [δ]; linarith [i₁.2])
      rw [hih y (coeff_suppExp_ne_zero a i₁.1.1)] at hlow
      have hup := evalSurreal_lt_of_coeff_lt b y
        (r₂ := b.coeff y + δ) (by dsimp [δ]; linarith [i₁.2])
      have halg : ofReal.{u} (a.coeff y + b.coeff y - δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} q₁ * _root_.SetTheory.Surreal.omegaMap y +
            ofReal.{u} (b.coeff y + δ) * _root_.SetTheory.Surreal.omegaMap y := by
        have heq : a.coeff y + b.coeff y - δ = q₁ + (b.coeff y + δ) := by dsimp [δ]; ring
        rw [heq, map_add]; ring
      linarith [hlow, hup, halg]
    have hright_step : ∀ (a b : SurrealHahnSeries.{u})
        (_hih : ∀ y, a.coeff y ≠ 0 →
          evalSurreal (truncGT y (a + b)) =
            evalSurreal (truncGT y a) + evalSurreal (truncGT y b))
        (j₁ : (normalFormPGame a).RightMoves),
        evalSurreal (a + b) <
          evalSurreal (truncGT (suppExp a j₁.1.1) a) +
            ofReal.{u} (j₁.1.2.down.toRat : ℝ) *
              _root_.SetTheory.Surreal.omegaMap (suppExp a j₁.1.1) + evalSurreal b := by
      intro a b hih j₁
      let y := suppExp a j₁.1.1
      let q₁ : ℝ := (j₁.1.2.down.toRat : ℝ)
      let δ := (q₁ - a.coeff y) / 2
      have hup := evalSurreal_lt_of_coeff_lt (a + b) y
        (r₂ := a.coeff y + b.coeff y + δ) (by rw [coeff_add]; dsimp [δ]; linarith [j₁.2])
      rw [hih y (coeff_suppExp_ne_zero a j₁.1.1)] at hup
      have hlow := evalSurreal_gt_of_lt_coeff b y
        (r₁ := b.coeff y - δ) (by dsimp [δ]; linarith [j₁.2])
      have halg : ofReal.{u} (a.coeff y + b.coeff y + δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} q₁ * _root_.SetTheory.Surreal.omegaMap y +
            ofReal.{u} (b.coeff y - δ) * _root_.SetTheory.Surreal.omegaMap y := by
        have heq : a.coeff y + b.coeff y + δ = q₁ + (b.coeff y - δ) := by dsimp [δ]; ring
        rw [heq, map_add]; ring
      linarith [hup, hlow, halg]
    rw [evalSurreal_eq_mk (f + g), evalSurreal_eq_mk f, evalSurreal_eq_mk g,
      ← _root_.SetTheory.Surreal.mk_add]
    refine mk_eq_of_pgame_equiv
      (_root_.SetTheory.PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_)
        (_root_.SetTheory.PGame.forall_rightMoves_add.mpr
          ⟨fun j₁ ↦ lf_of_mk_lt_mk ?_, fun j₂ ↦ lf_of_mk_lt_mk ?_⟩))
      (_root_.SetTheory.PGame.le_of_forall_lf
        (_root_.SetTheory.PGame.forall_leftMoves_add.mpr
          ⟨fun i₁ ↦ lf_of_mk_lt_mk ?_, fun i₂ ↦ lf_of_mk_lt_mk ?_⟩)
        (fun j ↦ lf_of_mk_lt_mk ?_))
    · rw [mk_normalFormPGame_moveLeft, _root_.SetTheory.Surreal.mk_add,
        ← evalSurreal_eq_mk f, ← evalSurreal_eq_mk g]
      let y := suppExp (f + g) i.1.1
      let q : ℝ := (i.1.2.down.toRat : ℝ)
      have hq : q < f.coeff y + g.coeff y := by simpa [y, q] using i.2
      rw [hih_trunc y (hor_of_add (coeff_suppExp_ne_zero (f + g) i.1.1))]
      let δ := (f.coeff y + g.coeff y - q) / 2
      have h1 := evalSurreal_gt_of_lt_coeff f y (r₁ := f.coeff y - δ) (by dsimp [δ]; linarith)
      have h2 := evalSurreal_gt_of_lt_coeff g y (r₁ := g.coeff y - δ) (by dsimp [δ]; linarith)
      have hsum := add_lt_add h1 h2
      have halg : ofReal.{u} (f.coeff y - δ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} (g.coeff y - δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap y := by
        have hq_eq : (f.coeff y - δ) + (g.coeff y - δ) = q := by dsimp [δ]; ring
        rw [← hq_eq, map_add]; ring
      linarith [hsum, halg]
    · rw [← evalSurreal_eq_mk (f + g),
        surreal_mk_congr (@_root_.SetTheory.PGame.add_moveRight_inl _ _ j₁),
        _root_.SetTheory.Surreal.mk_add, mk_normalFormPGame_moveRight, ← evalSurreal_eq_mk g]
      exact hright_step f g (fun y hy ↦ hih_trunc y (Or.inl hy)) j₁
    · rw [← evalSurreal_eq_mk (f + g),
        surreal_mk_congr (@_root_.SetTheory.PGame.add_moveRight_inr _ _ j₂),
        _root_.SetTheory.Surreal.mk_add, mk_normalFormPGame_moveRight, ← evalSurreal_eq_mk f,
        add_comm (evalSurreal f), add_comm f g]
      refine hright_step g f (fun y hy ↦ ?_) j₂
      rw [add_comm g f, add_comm (evalSurreal (truncGT y g))]
      exact hih_trunc y (Or.inr hy)
    · rw [← evalSurreal_eq_mk (f + g),
        surreal_mk_congr (@_root_.SetTheory.PGame.add_moveLeft_inl _ _ i₁),
        _root_.SetTheory.Surreal.mk_add, mk_normalFormPGame_moveLeft, ← evalSurreal_eq_mk g]
      exact hleft_step f g (fun y hy ↦ hih_trunc y (Or.inl hy)) i₁
    · rw [← evalSurreal_eq_mk (f + g),
        surreal_mk_congr (@_root_.SetTheory.PGame.add_moveLeft_inr _ _ i₂),
        _root_.SetTheory.Surreal.mk_add, mk_normalFormPGame_moveLeft, ← evalSurreal_eq_mk f,
        add_comm (evalSurreal f), add_comm f g]
      refine hleft_step g f (fun y hy ↦ ?_) i₂
      rw [add_comm g f, add_comm (evalSurreal (truncGT y g))]
      exact hih_trunc y (Or.inr hy)
    · rw [mk_normalFormPGame_moveRight, _root_.SetTheory.Surreal.mk_add,
        ← evalSurreal_eq_mk f, ← evalSurreal_eq_mk g]
      let y := suppExp (f + g) j.1.1
      let q : ℝ := (j.1.2.down.toRat : ℝ)
      have hq : f.coeff y + g.coeff y < q := by simpa [y, q] using j.2
      rw [hih_trunc y (hor_of_add (coeff_suppExp_ne_zero (f + g) j.1.1))]
      let δ := (q - (f.coeff y + g.coeff y)) / 2
      have h1 := evalSurreal_lt_of_coeff_lt f y (r₂ := f.coeff y + δ) (by dsimp [δ]; linarith)
      have h2 := evalSurreal_lt_of_coeff_lt g y (r₂ := g.coeff y + δ) (by dsimp [δ]; linarith)
      have hsum := add_lt_add h1 h2
      have halg : ofReal.{u} (f.coeff y + δ) * _root_.SetTheory.Surreal.omegaMap y +
          ofReal.{u} (g.coeff y + δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap y := by
        have hq_eq : ofReal.{u} q =
            ofReal.{u} (f.coeff y + δ) + ofReal.{u} (g.coeff y + δ) := by
          rw [← map_add]; congr 1; dsimp [δ]; ring
        rw [hq_eq]; ring
      linarith [hsum, halg]

@[simp] private theorem evalSurreal_neg (f : SurrealHahnSeries.{u}) :
    evalSurreal (-f) = -evalSurreal f :=
  eq_neg_of_add_eq_zero_left (by rw [← evalSurreal_add, neg_add_cancel, evalSurreal_zero])

@[simp] private theorem evalSurreal_sub (f g : SurrealHahnSeries.{u}) :
    evalSurreal (f - g) = evalSurreal f - evalSurreal g := by
  rw [sub_eq_add_neg, evalSurreal_add, evalSurreal_neg, sub_eq_add_neg]

private theorem evalSurreal_natCast_smul (n : ℕ) (f : SurrealHahnSeries.{u}) :
    evalSurreal ((n : ℝ) • f) = (n : _root_.SetTheory.Surreal.{u}) * evalSurreal f := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, evalSurreal_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, evalSurreal_add, ih, Nat.cast_succ]
    ring

private theorem evalSurreal_intCast_smul (z : ℤ) (f : SurrealHahnSeries.{u}) :
    evalSurreal ((z : ℝ) • f) = (z : _root_.SetTheory.Surreal.{u}) * evalSurreal f := by
  rcases z with n | n
  · change evalSurreal (((n : ℕ) : ℝ) • f) = ((n : ℕ) : _root_.SetTheory.Surreal.{u}) * _
    exact evalSurreal_natCast_smul n f
  · rw [Int.cast_negSucc, neg_smul, evalSurreal_neg, evalSurreal_natCast_smul,
      Int.cast_negSucc]
    ring

private theorem evalSurreal_rat_smul (q : ℚ) (f : SurrealHahnSeries.{u}) :
    evalSurreal ((q : ℝ) • f) = ofReal.{u} (q : ℝ) * evalSurreal f := by
  rw [ofReal_ratCast]
  have hdenR : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdenS : (q.den : _root_.SetTheory.Surreal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  refine surreal_mul_left_cancel hdenS ?_
  rw [← evalSurreal_natCast_smul, smul_smul,
    show (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) by
      nth_rw 2 [← Rat.num_div_den q]; push_cast; exact mul_div_cancel₀ _ hdenR,
    evalSurreal_intCast_smul, ← mul_assoc,
    show (q.den : _root_.SetTheory.Surreal.{u}) * (q : _root_.SetTheory.Surreal.{u}) =
        (q.num : _root_.SetTheory.Surreal.{u}) by
      nth_rw 2 [← Rat.num_div_den q]; push_cast; exact mul_div_cancel₀ _ hdenS]

private theorem evalSurreal_optSeries (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) (q : ℝ) :
    evalSurreal (optSeries f y q) =
      evalSurreal (truncGT y f) + ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap y := by
  rw [optSeries, evalSurreal_add, evalSurreal_single]

/-- Unified Conway-product comparison for `evalSurreal (f * g) = evalSurreal f * evalSurreal g`
when `g` has no minimum surreal exponent and `PA` is a numeric pre-game representing `evalSurreal f`
whose Left/Right moves already satisfy multiplicativity with series of order-type `≤ ordType g`. -/
private theorem evalSurreal_mul_of_limit_right (f g : SurrealHahnSeries.{u})
    (hlimg : ∀ b₀ : _root_.SetTheory.Surreal.{u}, g.coeff b₀ ≠ 0 →
      ∃ y₂ : _root_.SetTheory.Surreal.{u}, g.coeff y₂ ≠ 0 ∧ y₂ < b₀)
    (PA : _root_.SetTheory.PGame.{u}) [_root_.SetTheory.PGame.IsNumeric PA]
    (hPA : _root_.SetTheory.Surreal.mk PA = evalSurreal f)
    (hih_opt : ∀ {y : _root_.SetTheory.Surreal.{u}}, g.coeff y ≠ 0 → ∀ q : ℝ,
      evalSurreal (f * optSeries g y q) = evalSurreal f * evalSurreal (optSeries g y q))
    (hma_left : ∀ i₁ : PA.LeftMoves, ∃ m : SurrealHahnSeries.{u}, m < f ∧
      _root_.SetTheory.Surreal.mk (PA.moveLeft i₁) = evalSurreal m ∧
      ∀ h : SurrealHahnSeries.{u}, ordType h ≤ ordType g →
        evalSurreal (m * h) = evalSurreal m * evalSurreal h)
    (hma_right : ∀ j₁ : PA.RightMoves, ∃ m : SurrealHahnSeries.{u}, f < m ∧
      _root_.SetTheory.Surreal.mk (PA.moveRight j₁) = evalSurreal m ∧
      ∀ h : SurrealHahnSeries.{u}, ordType h ≤ ordType g →
        evalSurreal (m * h) = evalSurreal m * evalSurreal h)
    (hex_dom : ∀ {w : _root_.SetTheory.Surreal.{u}}, (f * g).coeff w ≠ 0 →
      ∃ (i₁ : PA.LeftMoves) (m : SurrealHahnSeries.{u})
        (y₁ y₂ : _root_.SetTheory.Surreal.{u}),
        g.coeff y₂ ≠ 0 ∧ y₁ + y₂ < w ∧
        _root_.SetTheory.Surreal.mk (PA.moveLeft i₁) = evalSurreal m ∧
        (∀ u, y₁ < u → (f - m).coeff u = 0) ∧
        ∀ h : SurrealHahnSeries.{u}, ordType h ≤ ordType g →
          evalSurreal (m * h) = evalSurreal m * evalSurreal h) :
    evalSurreal (f * g) = evalSurreal f * evalSurreal g := by
  have hprod_val : ∀ {m : SurrealHahnSeries.{u}}
      (_hm : ∀ h : SurrealHahnSeries.{u}, ordType h ≤ ordType g →
        evalSurreal (m * h) = evalSurreal m * evalSurreal h)
      {y : _root_.SetTheory.Surreal.{u}} (_hy : g.coeff y ≠ 0) (q₂ : ℝ),
      evalSurreal m * evalSurreal g + evalSurreal f * evalSurreal (optSeries g y q₂) -
          evalSurreal m * evalSurreal (optSeries g y q₂) =
        evalSurreal (f * g - (f - m) * (g - optSeries g y q₂)) := by
    intro m hm y hy q₂
    obtain ⟨y', hy', hlt'⟩ := hlimg y hy
    have hot_le : ordType (optSeries g y q₂) ≤ ordType g :=
      (ordType_opt_lt_of_exists_lt hy hy' hlt' q₂).le
    rw [← hm g le_rfl, ← hm (optSeries g y q₂) hot_le, ← hih_opt hy q₂, ← evalSurreal_add,
      ← evalSurreal_sub]
    congr 1; ring
  rw [evalSurreal_eq_mk (f * g), ← hPA, evalSurreal_eq_mk g]
  refine mk_eq_mk_mul_of_bounds _ _ _
    (fun i ↦ ?_) (fun i₁ j₂ ↦ ?_) (fun j₁ i₂ ↦ ?_)
    (fun i₁ i₂ ↦ ?_) (fun j₁ j₂ ↦ ?_) (fun j ↦ ?_)
  · let w := suppExp (f * g) i.1.1
    obtain ⟨i₁, m, y₁, y₂, hy₂, hy12_lt, hmk_i₁, hvan, hm_mul⟩ :=
      hex_dom (coeff_suppExp_ne_zero (f * g) i.1.1)
    obtain ⟨d₂, _, hd₂g⟩ := exists_dyadic_btwn_real
      (show g.coeff y₂ - 1 < g.coeff y₂ by linarith)
    let k₂ := @equivShrink ↥(ofLex g.toLex).support g.small_support ⟨OrderDual.toDual y₂, hy₂⟩
    have hk₂ : suppExp g k₂ = y₂ := by simp [suppExp, k₂]
    let i₂ : (normalFormPGame g).LeftMoves := ⟨(k₂, ULift.up d₂), hk₂ ▸ hd₂g⟩
    let rem := (f - m) * (g - optSeries g y₂ (d₂.toRat : ℝ))
    have hrem_zero : ∀ z, y₁ + y₂ < z → rem.coeff z = 0 := fun z hz ↦
      coeff_mul_eq_zero_of_gt hvan (fun u hu ↦ coeff_sub_optSeries_of_gt g _ hu) hz
    let P := f * g - rem
    have htruncP : truncGT w P = truncGT w (f * g) :=
      truncGT_sub_eq_of_coeff_zero (f * g) rem (fun z hz ↦ hrem_zero z (hy12_lt.trans hz))
    have hcP : P.coeff w = (f * g).coeff w := by rw [coeff_sub, hrem_zero w hy12_lt, sub_zero]
    have hlt_P := evalSurreal_gt_of_lt_coeff P w (r₁ := (i.1.2.down.toRat : ℝ)) (hcP ▸ i.2)
    rw [htruncP] at hlt_P
    let mL := _root_.SetTheory.PGame.toLeftMovesMul.symm (Sum.inl (i₁, i₂))
    have hmk_mL : _root_.SetTheory.Surreal.mk ((PA * normalFormPGame g).moveLeft mL) =
        evalSurreal P := by
      rw [mk_mul_moveLeft_inl, hmk_i₁, hPA, ← evalSurreal_eq_mk g, mk_normalFormPGame_moveLeft]
      dsimp only [i₂]; rw [hk₂, ← evalSurreal_optSeries]
      exact hprod_val hm_mul hy₂ (d₂.toRat : ℝ)
    exact _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
      ((_root_.SetTheory.Surreal.mk_lt_mk.mp
        ((mk_normalFormPGame_moveLeft _ i).trans_lt (hlt_P.trans_eq hmk_mL.symm))).trans
        (_root_.SetTheory.PGame.IsNumeric.moveLeft_lt _ mL))
  · rw [← evalSurreal_eq_mk, mk_mul_moveRight_inl, hPA, ← evalSurreal_eq_mk g,
      mk_normalFormPGame_moveRight, ← evalSurreal_optSeries]
    obtain ⟨m, hm_lt, hmk_m, hm_mul⟩ := hma_left i₁
    rw [hmk_m, hprod_val hm_mul (coeff_suppExp_ne_zero g j₂.1.1) (j₂.1.2.down.toRat : ℝ)]
    refine evalSurreal_strictMono (lt_sub_iff_add_lt.mpr ?_)
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hm_lt) (sub_optSeries_neg g j₂.2)
    linarith
  · rw [← evalSurreal_eq_mk, mk_mul_moveRight_inr, hPA, ← evalSurreal_eq_mk g,
      mk_normalFormPGame_moveLeft, ← evalSurreal_optSeries]
    obtain ⟨m, hm_gt, hmk_m, hm_mul⟩ := hma_right j₁
    rw [hmk_m, hprod_val hm_mul (coeff_suppExp_ne_zero g i₂.1.1) (i₂.1.2.down.toRat : ℝ)]
    refine evalSurreal_strictMono (lt_sub_iff_add_lt.mpr ?_)
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hm_gt) (sub_optSeries_pos g i₂.2)
    linarith
  · rw [← evalSurreal_eq_mk, mk_mul_moveLeft_inl, hPA, ← evalSurreal_eq_mk g,
      mk_normalFormPGame_moveLeft, ← evalSurreal_optSeries]
    obtain ⟨m, hm_lt, hmk_m, hm_mul⟩ := hma_left i₁
    rw [hmk_m, hprod_val hm_mul (coeff_suppExp_ne_zero g i₂.1.1) (i₂.1.2.down.toRat : ℝ)]
    exact evalSurreal_strictMono
      (sub_lt_self _ (mul_pos (sub_pos.mpr hm_lt) (sub_optSeries_pos g i₂.2)))
  · rw [← evalSurreal_eq_mk, mk_mul_moveLeft_inr, hPA, ← evalSurreal_eq_mk g,
      mk_normalFormPGame_moveRight, ← evalSurreal_optSeries]
    obtain ⟨m, hm_gt, hmk_m, hm_mul⟩ := hma_right j₁
    rw [hmk_m, hprod_val hm_mul (coeff_suppExp_ne_zero g j₂.1.1) (j₂.1.2.down.toRat : ℝ)]
    exact evalSurreal_strictMono
      (sub_lt_self _ (mul_pos_of_neg_of_neg (sub_neg.mpr hm_gt) (sub_optSeries_neg g j₂.2)))
  · let w := suppExp (f * g) j.1.1
    obtain ⟨i₁, m, y₁, y₂, hy₂, hy12_lt, hmk_i₁, hvan, hm_mul⟩ :=
      hex_dom (coeff_suppExp_ne_zero (f * g) j.1.1)
    obtain ⟨d₂, hd₂g, _⟩ := exists_dyadic_btwn_real
      (show g.coeff y₂ < g.coeff y₂ + 1 by linarith)
    let k₂ := @equivShrink ↥(ofLex g.toLex).support g.small_support ⟨OrderDual.toDual y₂, hy₂⟩
    have hk₂ : suppExp g k₂ = y₂ := by simp [suppExp, k₂]
    let j₂ : (normalFormPGame g).RightMoves := ⟨(k₂, ULift.up d₂), hk₂ ▸ hd₂g⟩
    let rem := (f - m) * (g - optSeries g y₂ (d₂.toRat : ℝ))
    have hrem_zero : ∀ z, y₁ + y₂ < z → rem.coeff z = 0 := fun z hz ↦
      coeff_mul_eq_zero_of_gt hvan (fun u hu ↦ coeff_sub_optSeries_of_gt g _ hu) hz
    let P := f * g - rem
    have htruncP : truncGT w P = truncGT w (f * g) :=
      truncGT_sub_eq_of_coeff_zero (f * g) rem (fun z hz ↦ hrem_zero z (hy12_lt.trans hz))
    have hcP : P.coeff w = (f * g).coeff w := by rw [coeff_sub, hrem_zero w hy12_lt, sub_zero]
    have hgt_P := evalSurreal_lt_of_coeff_lt P w (r₂ := (j.1.2.down.toRat : ℝ)) (hcP ▸ j.2)
    rw [htruncP] at hgt_P
    let mR := _root_.SetTheory.PGame.toRightMovesMul.symm (Sum.inl (i₁, j₂))
    have hmk_mR : _root_.SetTheory.Surreal.mk ((PA * normalFormPGame g).moveRight mR) =
        evalSurreal P := by
      rw [mk_mul_moveRight_inl, hmk_i₁, hPA, ← evalSurreal_eq_mk g, mk_normalFormPGame_moveRight]
      dsimp only [j₂]; rw [hk₂, ← evalSurreal_optSeries]
      exact hprod_val hm_mul hy₂ (d₂.toRat : ℝ)
    exact _root_.SetTheory.PGame.IsNumeric.lf_iff_lt.mpr
      ((_root_.SetTheory.PGame.IsNumeric.lt_moveRight _ mR).trans
        (_root_.SetTheory.Surreal.mk_lt_mk.mp
          (hmk_mR.trans_lt (hgt_P.trans_eq (mk_normalFormPGame_moveRight _ j).symm))))

private theorem evalSurreal_smul (r : ℝ) (h : SurrealHahnSeries.{u}) :
    evalSurreal (r • h) = ofReal.{u} r * evalSurreal h := by
  suffices ∀ (o : Ordinal.{u + 1}) (h : SurrealHahnSeries.{u}), ordType h ≤ o →
      evalSurreal (r • h) = ofReal.{u} r * evalSurreal h from
    this _ h le_rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro h hho
    rcases eq_or_ne r 0 with rfl | _hr0
    · rw [zero_smul, evalSurreal_zero, map_zero, zero_mul]
    rcases eq_or_ne h 0 with rfl | _hh0
    · rw [smul_zero, evalSurreal_zero, mul_zero]
    rcases exists_min_or_forall_exists_lt h with ⟨bₘ, hbₘ, hmin⟩ | hlim
    · have hdecomp := eq_truncGT_add_single_of_min hmin
      have hot : ordType (truncGT bₘ h) < o := (ordType_truncGT_lt hbₘ).trans_le hho
      conv_lhs => rw [hdecomp, smul_add, smul_single_eq]
      rw [evalSurreal_add, ih _ hot _ le_rfl, evalSurreal_single, map_mul,
        show ofReal.{u} r * evalSurreal h =
          ofReal.{u} r * evalSurreal (truncGT bₘ h) +
            ofReal.{u} r * ofReal.{u} (h.coeff bₘ) *
              _root_.SetTheory.Surreal.omegaMap bₘ by
          conv_lhs => rw [hdecomp]
          rw [evalSurreal_add, evalSurreal_single]; ring]
    · have heval_r : evalSurreal (single 0 r) = ofReal.{u} r := by
        rw [evalSurreal_single, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
      rw [← single_zero_mul_eq_smul, ← heval_r]
      refine evalSurreal_mul_of_limit_right (single 0 r) h hlim (realPGame.{u} r)
        ((realPGame_mk_eq_ofReal.{u} r).trans heval_r.symm)
        (fun {y} hy q ↦ ?_) (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) (fun {w} hw ↦ ?_)
      · obtain ⟨y₂, hy₂, hlt⟩ := hlim y hy
        rw [single_zero_mul_eq_smul, heval_r]
        exact ih _ ((ordType_opt_lt_of_exists_lt hy hy₂ hlt q).trans_le hho) _ le_rfl
      · obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveLeft_cases r i₁
        refine ⟨single 0 (d₁.toRat : ℝ), ?_, ?_, fun g' _ ↦ ?_⟩
        · rw [← sub_pos, show single 0 r - single 0 (d₁.toRat : ℝ) =
            single 0 (r - (d₁.toRat : ℝ)) by rw [sub_eq_add_neg, ← single_neg, ← single_add_single,
              sub_eq_add_neg]]
          exact single_pos_of_pos 0 (sub_pos.mpr hd₁)
        · rw [hmk₁, evalSurreal_single, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
        · rw [single_zero_mul_eq_smul, evalSurreal_rat_smul, evalSurreal_single,
            _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
      · obtain ⟨d₁, hd₁, hmk₁⟩ := realPGame_moveRight_cases r j₁
        refine ⟨single 0 (d₁.toRat : ℝ), ?_, ?_, fun g' _ ↦ ?_⟩
        · rw [← sub_pos, show single 0 (d₁.toRat : ℝ) - single 0 r =
            single 0 ((d₁.toRat : ℝ) - r) by rw [sub_eq_add_neg, ← single_neg, ← single_add_single,
              sub_eq_add_neg]]
          exact single_pos_of_pos 0 (sub_pos.mpr hd₁)
        · rw [hmk₁, evalSurreal_single, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
        · rw [single_zero_mul_eq_smul, evalSurreal_rat_smul, evalSurreal_single,
            _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
      · rw [single_zero_mul_eq_smul] at hw
        have hw_h : h.coeff w ≠ 0 := fun hz ↦ hw (by rw [coeff_smul, hz, mul_zero])
        obtain ⟨y₂, hy₂, hyw⟩ := hlim w hw_h
        obtain ⟨d₁, _, hd₁r⟩ := exists_dyadic_btwn_real (show r - 1 < r by linarith)
        obtain ⟨i₁, hi₁⟩ := realPGame_exists_moveLeft.{u} d₁ hd₁r
        refine ⟨i₁, single 0 (d₁.toRat : ℝ), 0, y₂, hy₂, by simpa using hyw, ?_, ?_,
          fun g' _ ↦ ?_⟩
        · rw [hi₁, evalSurreal_single, _root_.SetTheory.Surreal.omegaMap_zero, mul_one]
        · intro u hu
          rw [coeff_sub, coeff_single_of_ne hu.ne', coeff_single_of_ne hu.ne', sub_zero]
        · rw [single_zero_mul_eq_smul, evalSurreal_rat_smul, evalSurreal_single,
            _root_.SetTheory.Surreal.omegaMap_zero, mul_one]

private theorem evalSurreal_single_one_mul (a : _root_.SetTheory.Surreal.{u})
    (g : SurrealHahnSeries.{u}) :
    evalSurreal (single a 1 * g) =
      _root_.SetTheory.Surreal.omegaMap a * evalSurreal g := by
  suffices ∀ (oa : Ordinal.{u}) (a : _root_.SetTheory.Surreal.{u}), a.birthday ≤ oa →
      ∀ (og : Ordinal.{u + 1}) (g : SurrealHahnSeries.{u}), ordType g ≤ og →
        evalSurreal (single a 1 * g) =
          _root_.SetTheory.Surreal.omegaMap a * evalSurreal g from
    this _ a le_rfl _ g le_rfl
  intro oa
  induction oa using WellFoundedLT.induction with
  | ind oa iha =>
    intro a hao og
    have hprev_a : ∀ {a' : _root_.SetTheory.Surreal.{u}}, a'.birthday < oa →
        ∀ (r : ℝ) (h : SurrealHahnSeries.{u}),
          evalSurreal (single a' r * h) =
            (ofReal.{u} r * _root_.SetTheory.Surreal.omegaMap a') * evalSurreal h := by
      intro a' ha' r h
      have hsr : single a' r * h = r • (single a' 1 * h) := by
        rw [← single_zero_mul_eq_smul, ← mul_assoc, single_mul_single_eq, zero_add, mul_one]
      rw [hsr, evalSurreal_smul, iha _ ha' a' le_rfl _ h le_rfl, mul_assoc]
    induction og using WellFoundedLT.induction with
    | ind og ihg =>
      intro g hgo
      rcases eq_or_ne g 0 with rfl | _hg0
      · rw [mul_zero, evalSurreal_zero, mul_zero]
      rcases exists_min_or_forall_exists_lt g with ⟨bₘ, hbₘ, hmin⟩ | hlim
      · have hdecomp := eq_truncGT_add_single_of_min hmin
        have hot : ordType (truncGT bₘ g) < og := (ordType_truncGT_lt hbₘ).trans_le hgo
        conv_lhs => rw [hdecomp, mul_add, single_mul_single_eq, one_mul]
        rw [evalSurreal_add, ihg _ hot _ le_rfl, evalSurreal_single,
          _root_.SetTheory.Surreal.omegaMap_add,
          show _root_.SetTheory.Surreal.omegaMap a * evalSurreal g =
            _root_.SetTheory.Surreal.omegaMap a * evalSurreal (truncGT bₘ g) +
              ofReal.{u} (g.coeff bₘ) *
                (_root_.SetTheory.Surreal.omegaMap a *
                  _root_.SetTheory.Surreal.omegaMap bₘ) by
            conv_lhs => rw [hdecomp]
            rw [evalSurreal_add, evalSurreal_single]; ring]
      · let sa := _root_.SetTheory.SignSeq.toSurrealOrderIso.symm a
        have hsa : sa.toSurreal = a := by
          rw [← _root_.SetTheory.SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
        have hsa_len : sa.len ≤ oa := by
          rwa [_root_.SetTheory.Surreal.birthday_toSurrealOrderIso_symm]
        have heval_a : evalSurreal (single a 1) = _root_.SetTheory.Surreal.omegaMap a := by
          rw [evalSurreal_single, map_one, one_mul]
        rw [← heval_a]
        refine evalSurreal_mul_of_limit_right (single a 1) g hlim (omegaZeroPGame.{u} sa)
          ((mk_omegaZeroPGame sa).trans (hsa ▸ heval_a.symm))
          (fun {y} hy q ↦ ?_) (fun k₁ ↦ ?_) (fun j₁ ↦ ?_) (fun {w} hw ↦ ?_)
        · obtain ⟨y₂, hy₂, hlt⟩ := hlim y hy
          rw [heval_a]
          exact ihg _ ((ordType_opt_lt_of_exists_lt hy hy₂ hlt q).trans_le hgo) _ le_rfl
        · rcases omegaZeroPGame_moveLeft_cases k₁ with h0 | ⟨α, hα, z, hp, hi⟩
          · exact ⟨0, single_pos_of_pos a zero_lt_one, by rw [h0, evalSurreal_zero],
              fun h _ ↦ by simp⟩
          · let a' := (sa.prefix α).toSurreal
            have ha'_lt : a' < a :=
              hsa ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
                (_root_.SetTheory.SignSeq.prefix_lt_of_eq_plus hα hp)
            have ha'_bd : a'.birthday < oa := by
              rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
                _root_.SetTheory.SignSeq.len_prefix_of_le hα.le]
              exact hα.trans_le hsa_len
            refine ⟨single a' ((2 : ℝ) ^ z), ?_, ?_, fun h _ ↦ ?_⟩
            · refine evalSurreal_strictMono.lt_iff_lt.mp ?_
              rw [evalSurreal_single, evalSurreal_single, map_one, one_mul]
              simpa [two_zpow_eq_ofReal] using
                _root_.SetTheory.Surreal.two_zpow_mul_omegaMap_lt_of_lt z ha'_lt
            · rw [hi, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal, evalSurreal_single]
            · rw [evalSurreal_single]; exact hprev_a ha'_bd ((2 : ℝ) ^ z) h
        · obtain ⟨β, hβ, z, hm, hj⟩ := omegaZeroPGame_moveRight_cases j₁
          let a'' := (sa.prefix β).toSurreal
          have ha''_gt : a < a'' :=
            hsa ▸ _root_.SetTheory.SignSeq.strictMono_toSurreal
              (_root_.SetTheory.SignSeq.lt_prefix_of_eq_minus hβ hm)
          have ha''_bd : a''.birthday < oa := by
            rw [_root_.SetTheory.SignSeq.birthday_toSurreal,
              _root_.SetTheory.SignSeq.len_prefix_of_le hβ.le]
            exact hβ.trans_le hsa_len
          refine ⟨single a'' ((2 : ℝ) ^ z), ?_, ?_, fun h _ ↦ ?_⟩
          · refine evalSurreal_strictMono.lt_iff_lt.mp ?_
            rw [evalSurreal_single, evalSurreal_single, map_one, one_mul]
            exact ofReal_mul_omegaMap_lt_ofReal_mul_omegaMap.{u} (a := 1)
              (zpow_pos (by norm_num) z) ha''_gt |>.trans_eq' (by rw [map_one, one_mul])
          · rw [hj, _root_.SetTheory.mk_omegaPGame, two_zpow_eq_ofReal, evalSurreal_single]
          · rw [evalSurreal_single]; exact hprev_a ha''_bd ((2 : ℝ) ^ z) h
        · obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := HahnSeries.support_mul_subset (x := _) (y := _) hw
          have hu₁_eq : OrderDual.ofDual u₁ = a := by
            by_contra hne; exact hu₁ (coeff_single_of_ne hne 1)
          let b₀ := OrderDual.ofDual u₂
          have hw_eq : a + b₀ = w := by simpa [hu₁_eq, b₀] using congrArg OrderDual.ofDual heq
          obtain ⟨y₂, hy₂, hyb⟩ := hlim b₀ hu₂
          obtain ⟨k₀, hk₀⟩ := omegaZeroPGame_exists_zero_moveLeft sa
          refine ⟨k₀, 0, a, y₂, hy₂, hw_eq ▸ add_lt_add_right hyb a, ?_,
            fun u hu ↦ ?_, fun h _ ↦ by simp⟩
          · rw [hk₀, evalSurreal_zero]
          · rw [sub_zero]; exact coeff_single_of_ne hu.ne' 1

private theorem evalSurreal_single_mul (a : _root_.SetTheory.Surreal.{u}) (r : ℝ)
    (g : SurrealHahnSeries.{u}) :
    evalSurreal (single a r * g) =
      evalSurreal (single a r) * evalSurreal g := by
  have hsr : single a r * g = r • (single a 1 * g) := by
    rw [← single_zero_mul_eq_smul, ← mul_assoc, single_mul_single_eq, zero_add, mul_one]
  rw [hsr, evalSurreal_smul, evalSurreal_single_one_mul, evalSurreal_single, mul_assoc]

/-- `evalSurreal` preserves multiplication on `SurrealHahnSeries.{u}`. -/
theorem evalSurreal_mul (f g : SurrealHahnSeries.{u}) :
    evalSurreal (f * g) = evalSurreal f * evalSurreal g := by
  suffices ∀ (o : Ordinal.{u + 1}) (f g : SurrealHahnSeries.{u}),
      Ordinal.nadd (ordType f) (ordType g) ≤ o →
      evalSurreal (f * g) = evalSurreal f * evalSurreal g from
    this _ f g le_rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro f g hfg
    rcases eq_or_ne f 0 with rfl | _hf0
    · rw [zero_mul, evalSurreal_zero, zero_mul]
    rcases eq_or_ne g 0 with rfl | _hg0
    · rw [mul_zero, evalSurreal_zero, mul_zero]
    rcases exists_min_or_forall_exists_lt f with ⟨aₘ, haₘ, hminf⟩ | hlimf
    · have hdecomp := eq_truncGT_add_single_of_min hminf
      have hot : Ordinal.nadd (ordType (truncGT aₘ f)) (ordType g) < o :=
        (Ordinal.nadd_lt_nadd_of_lt_of_le (ordType_truncGT_lt haₘ) le_rfl).trans_le hfg
      have hevf : evalSurreal f =
          evalSurreal (truncGT aₘ f) + evalSurreal (single aₘ (f.coeff aₘ)) := by
        nth_rw 1 [hdecomp]; exact evalSurreal_add _ _
      conv_lhs => rw [hdecomp, add_mul]
      rw [evalSurreal_add, ih _ hot _ _ le_rfl, evalSurreal_single_mul, hevf]
      ring
    rcases exists_min_or_forall_exists_lt g with ⟨bₘ, hbₘ, hming⟩ | hlimg
    · have hdecomp := eq_truncGT_add_single_of_min hming
      have hot : Ordinal.nadd (ordType f) (ordType (truncGT bₘ g)) < o :=
        (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl (ordType_truncGT_lt hbₘ)).trans_le hfg
      have hevg : evalSurreal g =
          evalSurreal (truncGT bₘ g) + evalSurreal (single bₘ (g.coeff bₘ)) := by
        nth_rw 1 [hdecomp]; exact evalSurreal_add _ _
      conv_lhs => rw [hdecomp, mul_add]
      rw [evalSurreal_add, ih _ hot _ _ le_rfl, mul_comm f, evalSurreal_single_mul, hevg]
      ring
    have hopt_f : ∀ {y : _root_.SetTheory.Surreal.{u}}, f.coeff y ≠ 0 → ∀ q : ℝ,
        ordType (optSeries f y q) < ordType f := by
      intro y hy q; obtain ⟨y', hy', hlt⟩ := hlimf y hy
      exact ordType_opt_lt_of_exists_lt hy hy' hlt q
    have hopt_g : ∀ {y : _root_.SetTheory.Surreal.{u}}, g.coeff y ≠ 0 → ∀ q : ℝ,
        ordType (optSeries g y q) < ordType g := by
      intro y hy q; obtain ⟨y', hy', hlt⟩ := hlimg y hy
      exact ordType_opt_lt_of_exists_lt hy hy' hlt q
    have hih_f_opt : ∀ {y : _root_.SetTheory.Surreal.{u}}, f.coeff y ≠ 0 → ∀ (q : ℝ)
        (h : SurrealHahnSeries.{u}), ordType h ≤ ordType g →
        evalSurreal (optSeries f y q * h) = evalSurreal (optSeries f y q) * evalSurreal h := by
      intro y hy q h hle
      exact ih _ ((Ordinal.nadd_lt_nadd_of_lt_of_le (hopt_f hy q) hle).trans_le hfg) _ _ le_rfl
    refine evalSurreal_mul_of_limit_right f g hlimg (normalFormPGame f)
      (evalSurreal_eq_mk f).symm
      (fun {y} hy q ↦ ih _ ((Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
        (hopt_g hy q)).trans_le hfg) _ _ le_rfl)
      (fun i₁ ↦ ⟨optSeries f (suppExp f i₁.1.1) (i₁.1.2.down.toRat : ℝ),
        sub_pos.mp (sub_optSeries_pos f i₁.2),
        (mk_normalFormPGame_moveLeft f i₁).trans (evalSurreal_optSeries _ _ _).symm,
        hih_f_opt (coeff_suppExp_ne_zero f i₁.1.1) _⟩)
      (fun j₁ ↦ ⟨optSeries f (suppExp f j₁.1.1) (j₁.1.2.down.toRat : ℝ),
        sub_neg.mp (sub_optSeries_neg f j₁.2),
        (mk_normalFormPGame_moveRight f j₁).trans (evalSurreal_optSeries _ _ _).symm,
        hih_f_opt (coeff_suppExp_ne_zero f j₁.1.1) _⟩)
      (fun {w} hw ↦ ?_)
    obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := HahnSeries.support_mul_subset (x := _) (y := _) hw
    obtain ⟨y₁, hy₁, hlt₁⟩ := hlimf (OrderDual.ofDual u₁) hu₁
    obtain ⟨y₂, hy₂, hlt₂⟩ := hlimg (OrderDual.ofDual u₂) hu₂
    obtain ⟨d₁, _, hd₁f⟩ := exists_dyadic_btwn_real
      (show f.coeff y₁ - 1 < f.coeff y₁ by linarith)
    let k₁ := @equivShrink ↥(ofLex f.toLex).support f.small_support ⟨OrderDual.toDual y₁, hy₁⟩
    have hk₁ : suppExp f k₁ = y₁ := by simp [suppExp, k₁]
    let i₁ : (normalFormPGame f).LeftMoves := ⟨(k₁, ULift.up d₁), hk₁ ▸ hd₁f⟩
    refine ⟨i₁, optSeries f y₁ (d₁.toRat : ℝ), y₁, y₂, hy₂,
      (add_lt_add hlt₁ hlt₂).trans_eq (congrArg OrderDual.ofDual heq), ?_,
      fun u hu ↦ coeff_sub_optSeries_of_gt f _ hu, hih_f_opt hy₁ _⟩
    rw [mk_normalFormPGame_moveLeft]; dsimp only [i₁]
    rw [hk₁, evalSurreal_optSeries]

/-! ### 3. Surjectivity via Simplicity Birthday Growth and Conway Normal Form Isomorphisms -/

private theorem birthday_evalSurreal_lt_of_small_rem (f : SurrealHahnSeries.{u})
    {e : _root_.SetTheory.Surreal.{u}} (he : e ≠ 0)
    (hsmall : ∀ y : _root_.SetTheory.Surreal.{u}, f.coeff y ≠ 0 → ∀ q : ℝ, 0 < q →
      |e| < ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap y) :
    (evalSurreal f).birthday < (evalSurreal f + e).birthday := by
  let P := normalFormPGame f
  obtain ⟨hfitsP, hminP⟩ := pgame_mk_fits_and_min P
  have heval : _root_.SetTheory.Surreal.mk P = evalSurreal f := (evalSurreal_eq_mk f).symm
  have hfits_add : (evalSurreal f + e).Fits
      (Set.range (fun i : P.LeftMoves ↦ _root_.SetTheory.Surreal.mk (P.moveLeft i)))
      (Set.range (fun j : P.RightMoves ↦ _root_.SetTheory.Surreal.mk (P.moveRight j))) := by
    refine _root_.SetTheory.Surreal.fits_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [mk_normalFormPGame_moveLeft]
      let y := suppExp f i.1.1
      let d : ℝ := (i.1.2.down.toRat : ℝ)
      let δ := (f.coeff y - d) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith [i.2]
      have hlow := evalSurreal_gt_of_lt_coeff f y (r₁ := d + δ) (by dsimp [δ]; linarith [i.2])
      have he_gt : -(ofReal.{u} δ * _root_.SetTheory.Surreal.omegaMap y) < e :=
        neg_lt_of_abs_lt (hsmall y (coeff_suppExp_ne_zero f i.1.1) δ hδ)
      have halg : ofReal.{u} (d + δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} d * _root_.SetTheory.Surreal.omegaMap y +
            ofReal.{u} δ * _root_.SetTheory.Surreal.omegaMap y := by rw [map_add]; ring
      linarith [hlow, he_gt, halg]
    · rintro _ ⟨j, rfl⟩
      dsimp only
      rw [mk_normalFormPGame_moveRight]
      let y := suppExp f j.1.1
      let d : ℝ := (j.1.2.down.toRat : ℝ)
      let δ := (d - f.coeff y) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith [j.2]
      have hup := evalSurreal_lt_of_coeff_lt f y (r₂ := d - δ) (by dsimp [δ]; linarith [j.2])
      have he_lt : e < ofReal.{u} δ * _root_.SetTheory.Surreal.omegaMap y :=
        (le_abs_self e).trans_lt (hsmall y (coeff_suppExp_ne_zero f j.1.1) δ hδ)
      have halg : ofReal.{u} (d - δ) * _root_.SetTheory.Surreal.omegaMap y =
          ofReal.{u} d * _root_.SetTheory.Surreal.omegaMap y -
            ofReal.{u} δ * _root_.SetTheory.Surreal.omegaMap y := by rw [map_sub]; ring
      linarith [hup, he_lt, halg]
  by_contra hge
  have heq := (_root_.SetTheory.Surreal.simplicity_birthday_le hfitsP hminP).2
    (evalSurreal f + e) hfits_add (heval.symm ▸ not_lt.mp hge)
  rw [heval] at heq
  exact he (by simpa using heq)

private theorem evalSurreal_abs_lt_of_forall_lt (h : SurrealHahnSeries.{u})
    {c : _root_.SetTheory.Surreal.{u}} (hc : ∀ z, h.coeff z ≠ 0 → z < c)
    {q : ℝ} (hq : 0 < q) :
    |evalSurreal h| < ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap c := by
  have htrunc : truncGT c h = 0 := by
    refine ext_coeff fun z ↦ ?_
    rw [coeff_truncGT, coeff_zero]; split_ifs with hcz
    · by_contra hne; exact (hc z hne).not_gt hcz
    · rfl
  have hc0 : h.coeff c = 0 := by by_contra hne; exact (hc c hne).false
  have hup := evalSurreal_lt_of_coeff_lt h c (r₂ := q) (hc0 ▸ hq)
  have hlow := evalSurreal_gt_of_lt_coeff h c (r₁ := -q) (hc0 ▸ neg_lt_zero.mpr hq)
  rw [htrunc, evalSurreal_zero, zero_add] at hup hlow
  rw [map_neg] at hlow
  exact abs_lt.mpr ⟨by linarith, hup⟩

/-- Conway's Normal Form Theorem (surjectivity): every surreal number `x` is the evaluation of a
universe-small surreal Hahn series. -/
theorem evalSurreal_surjective :
    Function.Surjective (evalSurreal.{u}) := by
  intro x
  by_contra hno
  have hne_x : ∀ f : SurrealHahnSeries.{u}, x - evalSurreal f ≠ 0 :=
    fun f hf ↦ hno ⟨f, (sub_eq_zero.mp hf).symm⟩
  let step (α : Ordinal.{u})
      (seq : ∀ β : Ordinal.{u}, InvImage (· < ·) id β α →
        _root_.SetTheory.Surreal.{u} × ℝ) :
      _root_.SetTheory.Surreal.{u} × ℝ := by
    classical
    exact if hanti : IsStrictAntiSeq α seq then
      let f := seriesOfSeq α seq hanti
      let ex := exists_leading_monomial (hne_x f)
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let tseq : Ordinal.{u} → _root_.SetTheory.Surreal.{u} × ℝ :=
    (InvImage.wf id (wellFounded_lt (α := Ordinal.{u}))).fix step
  have htseq_eq : ∀ α : Ordinal.{u}, tseq α = step α (fun β _ ↦ tseq β) :=
    WellFounded.fix_eq (InvImage.wf id (wellFounded_lt (α := Ordinal.{u}))) step
  have hspec_at : ∀ {α : Ordinal.{u}} (hanti : IsStrictAntiSeq α (fun β _ ↦ tseq β)),
      let f := seriesOfSeq α (fun β _ ↦ tseq β) hanti
      (tseq α).2 ≠ 0 ∧ ∀ q : ℝ, 0 < q →
        |(x - evalSurreal f) - ofReal.{u} (tseq α).2 *
          _root_.SetTheory.Surreal.omegaMap (tseq α).1| <
          ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (tseq α).1 := by
    intro α hanti
    have heq : tseq α =
        let f := seriesOfSeq α (fun β _ ↦ tseq β) hanti
        let ex := exists_leading_monomial (hne_x f)
        (ex.choose, ex.choose_spec.choose) := by
      classical
      rw [htseq_eq α]; dsimp only [step]
      split_ifs with h
      · rfl
      · exact (h hanti).elim
    let f := seriesOfSeq α (fun β _ ↦ tseq β) hanti
    let ex := exists_leading_monomial (hne_x f)
    have hsp := ex.choose_spec.choose_spec
    rw [heq]; exact ⟨hsp.1, hsp.2.1⟩
  have hrem_bound : ∀ {β α : Ordinal.{u}} (_hβα : β < α)
      (hanti_α : IsStrictAntiSeq α (fun γ _ ↦ tseq γ))
      (_hprev : ∀ γ : Ordinal.{u}, β < γ → γ < α → (tseq γ).1 < (tseq β).1)
      {q : ℝ}, 0 < q →
      |x - evalSurreal (seriesOfSeq α (fun γ _ ↦ tseq γ) hanti_α)| <
        ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (tseq β).1 := by
    intro β α hβα hanti_α hprev q hq
    have hb1_le : β + 1 ≤ α := Order.succ_eq_add_one β ▸ Order.succ_le_of_lt hβα
    have hanti_b : IsStrictAntiSeq β (fun γ _ ↦ tseq γ) :=
      fun γ₁ h₁ γ₂ h₂ h12 ↦ hanti_α γ₁ (h₁.trans hβα) γ₂ (h₂.trans hβα) h12
    have hanti_b1 : IsStrictAntiSeq (β + 1) (fun γ _ ↦ tseq γ) :=
      fun γ₁ h₁ γ₂ h₂ h12 ↦ hanti_α γ₁ (h₁.trans_le hb1_le) γ₂ (h₂.trans_le hb1_le) h12
    have h1 := (hspec_at hanti_b).2 (q / 2) (by linarith)
    have hf_b1 : evalSurreal (seriesOfSeq (β + 1) (fun γ _ ↦ tseq γ) hanti_b1) =
        evalSurreal (seriesOfSeq β (fun γ _ ↦ tseq γ) hanti_b) +
          ofReal.{u} (tseq β).2 * _root_.SetTheory.Surreal.omegaMap (tseq β).1 := by
      rw [seriesOfSeq_succ_eq tseq hanti_b hanti_b1, evalSurreal_add, evalSurreal_single]
    have h2 : |evalSurreal (seriesOfSeq α (fun γ _ ↦ tseq γ) hanti_α -
        seriesOfSeq (β + 1) (fun γ _ ↦ tseq γ) hanti_b1)| <
        ofReal.{u} (q / 2) * _root_.SetTheory.Surreal.omegaMap (tseq β).1 := by
      refine evalSurreal_abs_lt_of_forall_lt _ (fun z hz ↦ ?_) (by linarith)
      obtain ⟨γ, hγ, hb1γ, rfl⟩ :=
        exists_of_coeff_sub_seriesOfSeq_ne_zero tseq hb1_le hanti_b1 hanti_α hz
      exact hprev γ ((lt_add_one β).trans_le hb1γ) hγ
    rw [evalSurreal_sub] at h2
    have hsplit : x - evalSurreal (seriesOfSeq α (fun γ _ ↦ tseq γ) hanti_α) =
        ((x - evalSurreal (seriesOfSeq β (fun γ _ ↦ tseq γ) hanti_b)) -
          ofReal.{u} (tseq β).2 * _root_.SetTheory.Surreal.omegaMap (tseq β).1) -
        (evalSurreal (seriesOfSeq α (fun γ _ ↦ tseq γ) hanti_α) -
          evalSurreal (seriesOfSeq (β + 1) (fun γ _ ↦ tseq γ) hanti_b1)) := by
      rw [hf_b1]; ring
    have halg : ofReal.{u} (q / 2) * _root_.SetTheory.Surreal.omegaMap (tseq β).1 +
        ofReal.{u} (q / 2) * _root_.SetTheory.Surreal.omegaMap (tseq β).1 =
        ofReal.{u} q * _root_.SetTheory.Surreal.omegaMap (tseq β).1 := by
      have hq_eq : q = q / 2 + q / 2 := by ring
      nth_rw 3 [hq_eq]; rw [map_add]; ring
    rw [hsplit]
    exact (abs_sub _ _).trans_lt ((add_lt_add h1 h2).trans_eq halg)
  have hanti_all : ∀ α : Ordinal.{u}, IsStrictAntiSeq α (fun γ _ ↦ tseq γ) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ihα =>
      intro β₁ _h₁ β₂ h₂
      induction β₂ using WellFoundedLT.induction with
      | ind β₂ ihβ₂ =>
        intro h12
        have hanti_b2 : IsStrictAntiSeq β₂ (fun γ _ ↦ tseq γ) := ihα β₂ h₂
        obtain ⟨hr₂_ne, hsp₂⟩ := hspec_at hanti_b2
        have hr₂_pos : 0 < |(tseq β₂).2| / 2 := div_pos (abs_pos.mpr hr₂_ne) (by norm_num)
        have hnear := hsp₂ (|(tseq β₂).2| / 2) hr₂_pos
        have hfar := hrem_bound h12 hanti_b2
          (fun γ h1γ hγ2 ↦ ihβ₂ γ hγ2 (hγ2.trans h₂) h1γ) hr₂_pos
        let z₂ := x - evalSurreal (seriesOfSeq β₂ (fun γ _ ↦ tseq γ) hanti_b2)
        have hmon_abs : |ofReal.{u} (tseq β₂).2 *
            _root_.SetTheory.Surreal.omegaMap (tseq β₂).1| =
            ofReal.{u} |(tseq β₂).2| * _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 := by
          rw [abs_mul, abs_of_pos (_root_.SetTheory.Surreal.omegaMap_pos _)]
          congr 1
          rcases le_or_gt 0 (tseq β₂).2 with hge | hlt
          · rw [abs_of_nonneg hge, abs_of_nonneg (by simpa using ofReal_le_ofReal_iff.{u}.mpr hge)]
          · rw [abs_of_neg hlt, map_neg, abs_of_neg (ofReal_lt_zero hlt)]
        have hlow_z₂ : ofReal.{u} (|(tseq β₂).2| / 2) *
            _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 < |z₂| := by
          have htri := abs_sub_abs_le_abs_sub
            (ofReal.{u} (tseq β₂).2 * _root_.SetTheory.Surreal.omegaMap (tseq β₂).1) z₂
          rw [abs_sub_comm _ z₂, hmon_abs] at htri
          have hlt := htri.trans_lt hnear
          have hdouble : ofReal.{u} |(tseq β₂).2| *
              _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 =
              ofReal.{u} (|(tseq β₂).2| / 2) * _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 +
                ofReal.{u} (|(tseq β₂).2| / 2) *
                  _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 := by
            have heq : |(tseq β₂).2| = |(tseq β₂).2| / 2 + |(tseq β₂).2| / 2 := by ring
            nth_rw 1 [heq]; rw [map_add]; ring
          linarith [hlt, hdouble]
        have hcmp := hlow_z₂.trans hfar
        by_contra hge
        have hle_om : _root_.SetTheory.Surreal.omegaMap (tseq β₁).1 ≤
            _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 :=
          _root_.SetTheory.Surreal.omegaMap_le_omegaMap_iff.mpr (not_lt.mp hge)
        have hmul_le : ofReal.{u} (|(tseq β₂).2| / 2) *
              _root_.SetTheory.Surreal.omegaMap (tseq β₁).1 ≤
            ofReal.{u} (|(tseq β₂).2| / 2) *
              _root_.SetTheory.Surreal.omegaMap (tseq β₂).1 := by
          rw [← sub_nonneg, ← mul_sub]
          exact mul_nonneg (ofReal_pos hr₂_pos).le (sub_nonneg.mpr hle_om)
        exact hcmp.not_ge hmul_le
  let F (α : Ordinal.{u}) : SurrealHahnSeries.{u} :=
    seriesOfSeq α (fun γ _ ↦ tseq γ) (hanti_all α)
  have hbd_lt_x : ∀ α : Ordinal.{u}, (evalSurreal (F α)).birthday < x.birthday := by
    intro α
    have hbd := birthday_evalSurreal_lt_of_small_rem (F α) (hne_x (F α)) fun y hy q hq ↦ by
      by_cases hex : ∃ β < α, (tseq β).1 = y
      · obtain ⟨β, hβ, rfl⟩ := hex
        exact hrem_bound hβ (hanti_all α)
          (fun γ h1γ hγα ↦ hanti_all α β hβ γ hγα h1γ) hq
      · push Not at hex
        exact (hy (coeff_seriesOfSeq_eq_zero α _ (hanti_all α) hex)).elim
    rwa [add_sub_cancel] at hbd
  have hF_bd_strictMono : StrictMono (fun α : Ordinal.{u} ↦ (evalSurreal (F α)).birthday) := by
    intro α₁ α₂ h12
    have hne12 : evalSurreal (F α₂ - F α₁) ≠ 0 := by
      intro heq0
      have hfeq : F α₂ = F α₁ := sub_eq_zero.mp
        (evalSurreal_strictMono.injective (heq0.trans evalSurreal_zero.symm))
      have hc1 : (F α₁).coeff (tseq α₁).1 = 0 :=
        coeff_seriesOfSeq_eq_zero α₁ _ (hanti_all α₁)
          (fun δ hδ ↦ (hanti_all α₂ δ (hδ.trans h12) α₁ h12 hδ).ne')
      have hc2 : (F α₂).coeff (tseq α₁).1 = (tseq α₁).2 :=
        coeff_seriesOfSeq_at α₂ _ (hanti_all α₂) h12
      exact (hspec_at (hanti_all α₁)).1
        (hc2.symm.trans ((congrArg (SurrealHahnSeries.coeff · _) hfeq).trans hc1))
    have hbd := birthday_evalSurreal_lt_of_small_rem (F α₁) hne12 fun y hy q hq ↦ by
      by_cases hex : ∃ β < α₁, (tseq β).1 = y
      · obtain ⟨β, hβ, rfl⟩ := hex
        refine evalSurreal_abs_lt_of_forall_lt _ (fun z hz ↦ ?_) hq
        obtain ⟨γ, hγ, hα1γ, rfl⟩ :=
          exists_of_coeff_sub_seriesOfSeq_ne_zero tseq h12.le (hanti_all α₁) (hanti_all α₂) hz
        exact hanti_all α₂ β (hβ.trans h12) γ hγ (hβ.trans_le hα1γ)
      · push Not at hex
        exact (hy (coeff_seriesOfSeq_eq_zero α₁ _ (hanti_all α₁) hex)).elim
    rwa [evalSurreal_sub, add_sub_cancel] at hbd
  let B : Ordinal.{u} → Ordinal.{u} := fun α ↦ (evalSurreal (F α)).birthday
  have hid_le : ∀ α : Ordinal.{u}, α ≤ B α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      exact not_lt.mp fun (hlt : B α < α) ↦ (hF_bd_strictMono hlt).not_ge (ih (B α) hlt)
  exact (hbd_lt_x x.birthday).not_ge (hid_le x.birthday)

/-- Conway's Normal Form ring isomorphism between universe-small surreal Hahn series
`SurrealHahnSeries.{u}` and `SetTheory.Surreal.{u}`. -/
noncomputable def normalFormRingEquiv :
    SurrealHahnSeries.{u} ≃+* _root_.SetTheory.Surreal.{u} where
  toEquiv := Equiv.ofBijective evalSurreal.{u}
    ⟨evalSurreal_strictMono.injective, evalSurreal_surjective⟩
  map_mul' := evalSurreal_mul
  map_add' := evalSurreal_add

/-- Forward application of `normalFormRingEquiv` is `evalSurreal`. -/
@[simp]
theorem normalFormRingEquiv_apply (f : SurrealHahnSeries.{u}) :
    normalFormRingEquiv.{u} f = evalSurreal.{u} f := by rfl

/-- Conway's Normal Form order isomorphism between universe-small surreal Hahn series
`SurrealHahnSeries.{u}` and `SetTheory.Surreal.{u}`. -/
noncomputable def normalFormOrderIso :
    SurrealHahnSeries.{u} ≃o _root_.SetTheory.Surreal.{u} where
  toEquiv := (normalFormRingEquiv.{u}).toEquiv
  map_rel_iff' := evalSurreal_strictMono.le_iff_le

/-- Forward application of `normalFormOrderIso` is `evalSurreal`. -/
@[simp]
theorem normalFormOrderIso_apply (f : SurrealHahnSeries.{u}) :
    normalFormOrderIso.{u} f = evalSurreal.{u} f := by rfl

/-- Inverse application of `normalFormOrderIso` agrees with `normalFormRingEquiv.symm`. -/
@[simp]
theorem normalFormOrderIso_symm_apply (x : _root_.SetTheory.Surreal.{u}) :
    normalFormOrderIso.{u}.symm x = normalFormRingEquiv.{u}.symm x := by rfl

end PaperLib.SetTheory.Surreal
