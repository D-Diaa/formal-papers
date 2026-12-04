module

public import PaperLib.SetTheory.Game.SurrealField
public import Mathlib.SetTheory.Ordinal.Exponential

import PaperLib.SetTheory.Ordinal.Hessenberg
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway's Omega-Map on Surreal Numbers

This module constructs Conway's `ω`-power map `SetTheory.Surreal.omegaMap` (`x ↦ ω^x`) on
`SetTheory.Surreal.{u}` by well-founded recursion on Gonshor sign-expansion length, exposes the
canonical pre-game realization `SetTheory.omegaPGame` with its numeric and move-classification
API, and proves positivity, strict monotonicity, Archimedean dominance (`q * ω^x < ω^y` for
`x < y`), and exponential homomorphism laws (`ω^0 = 1`, `ω^(-x) = (ω^x)⁻¹`,
`ω^(x + y) = ω^x * ω^y`, `ω^(x - y) = ω^x / ω^y`, and `ω^o = (ω₀ ^ o).toSurreal` on ordinals)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace SetTheory

/-! ### 1. Conway's Omega-Map on `SetTheory.Surreal` -/

private noncomputable def twoPowPGame (z : ℤ) : PGame.{u} :=
  (Quotient.out ((2 : Surreal.{u}) ^ z)).1

private instance instIsNumericTwoPowPGame (z : ℤ) : PGame.IsNumeric (twoPowPGame.{u} z) :=
  (Quotient.out ((2 : Surreal.{u}) ^ z)).2

private theorem mk_twoPowPGame (z : ℤ) : Surreal.mk (twoPowPGame.{u} z) = (2 : Surreal.{u}) ^ z :=
  Quotient.out_eq ((2 : Surreal.{u}) ^ z)

private theorem two_zpow_pos (z : ℤ) : (0 : Surreal.{u}) < (2 : Surreal.{u}) ^ z :=
  zpow_pos (by norm_num) z

private theorem two_zpow_mul_two_zpow (a b : ℤ) :
    (2 : Surreal.{u}) ^ a * (2 : Surreal.{u}) ^ b = (2 : Surreal.{u}) ^ (a + b) :=
  (zpow_add₀ (by norm_num) a b).symm

private theorem surreal_mul_lt_mul_of_pos_left {a b c : Surreal.{u}} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

private theorem surreal_mul_lt_mul_of_pos_right {a b c : Surreal.{u}} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by rw [← sub_pos, ← sub_mul]; exact mul_pos (sub_pos.mpr h) hc

private theorem surreal_mul_le_mul_of_nonneg_left {a b c : Surreal.{u}} (h : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

private theorem surreal_mul_le_mul_of_nonneg_right {a b c : Surreal.{u}} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by rw [← sub_nonneg, ← sub_mul]; exact mul_nonneg (sub_nonneg.mpr h) hc

private theorem two_mul_eq_zpow_add_one (z : ℤ) (x : Surreal.{u}) :
    (2 : Surreal.{u}) * ((2 : Surreal.{u}) ^ z * x) = (2 : Surreal.{u}) ^ (z + 1) * x := by
  rw [← mul_assoc]
  nth_rw 1 [show (2 : Surreal.{u}) = (2 : Surreal.{u}) ^ (1 : ℤ) from (zpow_one 2).symm]
  rw [two_zpow_mul_two_zpow, add_comm 1 z]

private theorem four_mul_eq_zpow_add_two (z : ℤ) (x : Surreal.{u}) :
    (4 : Surreal.{u}) * ((2 : Surreal.{u}) ^ z * x) = (2 : Surreal.{u}) ^ (z + 2) * x := by
  rw [show (4 : Surreal.{u}) = (2 : Surreal.{u}) ^ (2 : ℤ) by norm_num,
    ← mul_assoc, two_zpow_mul_two_zpow, add_comm 2 z]

private theorem lt_twoPow_mul_of_neg_zpow_mul_lt {a b : Surreal.{u}} (z : ℤ)
    (h : (2 : Surreal.{u}) ^ (-z) * a < b) : a < (2 : Surreal.{u}) ^ z * b := by
  have hm := surreal_mul_lt_mul_of_pos_left h (two_zpow_pos z)
  rwa [← mul_assoc, two_zpow_mul_two_zpow, add_neg_cancel, zpow_zero, one_mul] at hm

private theorem twoPow_mul_lt_of_lt_neg_zpow_mul {a b : Surreal.{u}} (z : ℤ)
    (h : a < (2 : Surreal.{u}) ^ (-z) * b) : (2 : Surreal.{u}) ^ z * a < b := by
  have hm := surreal_mul_lt_mul_of_pos_left h (two_zpow_pos z)
  rwa [← mul_assoc, two_zpow_mul_two_zpow, add_neg_cancel, zpow_zero, one_mul] at hm

private theorem two_mul_lt_twoPow_mul_of_sub_zpow_lt {a b : Surreal.{u}} (z : ℤ)
    (h : (2 : Surreal.{u}) ^ (1 - z) * a < b) : 2 * a < (2 : Surreal.{u}) ^ z * b := by
  have hm := surreal_mul_lt_mul_of_pos_left h (two_zpow_pos z)
  rwa [← mul_assoc, two_zpow_mul_two_zpow, add_sub_cancel, zpow_one] at hm

private theorem surreal_mk_congr {x y : PGame.{u}} [PGame.IsNumeric x] [PGame.IsNumeric y]
    (h : x = y) : Surreal.mk x = Surreal.mk y := by subst h; rfl

private theorem lf_of_mk_lt_mk {X Y : PGame.{u}} [PGame.IsNumeric X] [PGame.IsNumeric Y]
    (h : Surreal.mk X < Surreal.mk Y) : PGame.LF X Y :=
  PGame.IsNumeric.lf_iff_lt.mpr (Surreal.mk_lt_mk.mp h)

private theorem mk_moveLeft_lt_mk {X : PGame.{u}} [PGame.IsNumeric X] (i : X.LeftMoves) :
    Surreal.mk (X.moveLeft i) < Surreal.mk X :=
  Surreal.mk_lt_mk.mpr (PGame.IsNumeric.moveLeft_lt X i)

private theorem mk_lt_mk_moveRight {X : PGame.{u}} [PGame.IsNumeric X] (j : X.RightMoves) :
    Surreal.mk X < Surreal.mk (X.moveRight j) :=
  Surreal.mk_lt_mk.mpr (PGame.IsNumeric.lt_moveRight X j)

private theorem mk_eq_of_pgame_equiv {X Y : PGame.{u}} [PGame.IsNumeric X] [PGame.IsNumeric Y]
    (h1 : X ≤ Y) (h2 : Y ≤ X) : Surreal.mk X = Surreal.mk Y :=
  Surreal.mk_eq_mk.mpr (PGame.equiv_iff_le_and_ge.mpr ⟨h1, h2⟩)

private theorem surreal_lt_of_two_mul_lt {a b : Surreal.{u}} (h : 2 * a < 2 * b) : a < b :=
  by_contra fun hle ↦ h.not_ge (surreal_mul_le_mul_of_nonneg_left (not_lt.mp hle) (by norm_num))

private theorem surreal_add_sub_lt_one {x y w : Surreal.{u}}
    (hx : 4 * x < 1) (hy : 4 * y < 1) (hw : 0 ≤ w) : x + y - w < 1 := by
  have h4 : (4 : Surreal.{u}) * (x + y) < 4 * 1 := by
    rw [show (4 : Surreal.{u}) * (x + y) = 4 * x + 4 * y by ring, mul_one]
    exact (add_lt_add hx hy).trans (by norm_num)
  exact (sub_le_self (x + y) hw).trans_lt (by_contra fun hle ↦
    h4.not_ge (surreal_mul_le_mul_of_nonneg_left (not_lt.mp hle) (by norm_num)))

private theorem surreal_add_sub_lt_of_two_mul {x y w c : Surreal.{u}}
    (hx : 2 * x ≤ c) (hy : 2 * y < c) (hw : 0 ≤ w) : x + y - w < c :=
  (sub_le_self (x + y) hw).trans_lt (surreal_lt_of_two_mul_lt
    (by rw [show (2 : Surreal.{u}) * (x + y) = 2 * x + 2 * y by ring, two_mul c]
        exact add_lt_add_of_le_of_lt hx hy))

private theorem surreal_add_sub_lt_of_prod_lt {a b c x y : Surreal.{u}}
    (hc : 0 < c) (h1 : 0 < x * (y - 2 * b)) (h2 : 0 < y * (x - 2 * a)) :
    x * b + a * y - x * y < c := by
  have hd : 0 < x * y - x * b - a * y := surreal_lt_of_two_mul_lt
    (by simpa [show 2 * (x * y - x * b - a * y) = x * (y - 2 * b) + y * (x - 2 * a) by ring] using
      add_pos h1 h2)
  rw [show x * b + a * y - x * y = -(x * y - x * b - a * y) by ring]
  exact (neg_lt_zero.mpr hd).trans hc

private theorem surreal_lt_add_sub {a b c x y : Surreal.{u}}
    (hxb : 0 ≤ x * b) (hc : 2 * c < a * y) (haxy : 0 < (a - 2 * x) * y) :
    c < x * b + a * y - x * y := by
  refine surreal_lt_of_two_mul_lt ?_
  rw [show 2 * (x * b + a * y - x * y) = 2 * x * b + a * y + (a - 2 * x) * y by ring]
  have h0 : (0 : Surreal.{u}) ≤ 2 * x * b := by rw [mul_assoc]; exact mul_nonneg (by norm_num) hxb
  exact (by simpa using add_lt_add_of_le_of_lt h0 hc : 2 * c < 2 * x * b + a * y).trans
    (lt_add_of_pos_right _ haxy)

private theorem surreal_lt_add_sub_of_cases {a b c x y : Surreal.{u}}
    (hc : 2 * c < a * y) (ha : 0 < a) (hb : 0 ≤ b) (hy : 0 < y)
    (hx0 : 0 ≤ x) (hx : x = 0 ∨ 2 * x < a) : c < x * b + a * y - x * y := by
  rcases hx with rfl | h2x
  · rw [zero_mul, zero_mul, zero_add, sub_zero]
    rcases lt_or_ge 0 c with hc0 | hc0
    · exact (by simpa using surreal_mul_lt_mul_of_pos_right one_lt_two hc0 : c < 2 * c).trans hc
    · exact hc0.trans_lt (mul_pos ha hy)
  · exact surreal_lt_add_sub (mul_nonneg hx0 hb) hc (mul_pos (sub_pos.mpr h2x) hy)

private noncomputable def omegaPGameStep (s : SignSeq.{u})
    (ih : ∀ y : SignSeq.{u}, InvImage (· < ·) SignSeq.len y s → PGame.{u}) : PGame.{u} :=
  PGame.mk (PUnit.{u + 1} ⊕ ({i : s.len.ToType // s.seq i = .plus} × ULift.{u} ℤ))
    ({j : s.len.ToType // s.seq j = .minus} × ULift.{u} ℤ)
    (Sum.elim (fun _ ↦ 0) fun ⟨i, z⟩ ↦ twoPowPGame.{u} z.down * ih (s.prefix i.1.toOrd.1)
      (by change (s.prefix i.1.toOrd.1).len < s.len
          rw [SignSeq.len_prefix_of_le i.1.toOrd.2.le]; exact i.1.toOrd.2))
    (fun ⟨j, z⟩ ↦ twoPowPGame.{u} z.down * ih (s.prefix j.1.toOrd.1)
      (by change (s.prefix j.1.toOrd.1).len < s.len
          rw [SignSeq.len_prefix_of_le j.1.toOrd.2.le]; exact j.1.toOrd.2))

/-- Canonical Conway pre-game `omegaPGame s` realizing `ω^[s]` for a Gonshor sign-expansion
`s`, defined by well-founded recursion on `s.len`. -/
noncomputable def omegaPGame (s : SignSeq.{u}) : PGame.{u} :=
  (InvImage.wf SignSeq.len wellFounded_lt).fix omegaPGameStep s

private theorem omegaPGame_eq (s : SignSeq.{u}) : omegaPGame.{u} s = PGame.mk
    (PUnit.{u + 1} ⊕ ({i : s.len.ToType // s.seq i = .plus} × ULift.{u} ℤ))
    ({j : s.len.ToType // s.seq j = .minus} × ULift.{u} ℤ)
    (Sum.elim (fun _ ↦ 0) fun ⟨i, z⟩ ↦
      twoPowPGame.{u} z.down * omegaPGame.{u} (s.prefix i.1.toOrd.1))
    (fun ⟨j, z⟩ ↦ twoPowPGame.{u} z.down * omegaPGame.{u} (s.prefix j.1.toOrd.1)) :=
  WellFounded.fix_eq (InvImage.wf SignSeq.len wellFounded_lt) omegaPGameStep s

private theorem omegaPGame_zero_mem_leftMoves (s : SignSeq.{u}) :
    ∃ i : (omegaPGame.{u} s).LeftMoves, (omegaPGame.{u} s).moveLeft i = 0 := by
  let hL := (congrArg PGame.LeftMoves (omegaPGame_eq s)).trans (PGame.leftMoves_mk _ _ _ _)
  let i := (Equiv.cast hL).symm (Sum.inl PUnit.unit)
  exact ⟨i, by simpa [i] using PGame.moveLeft_of_eq_mk (omegaPGame_eq s) hL i⟩

private theorem omegaPGame_moveLeft_of_plus {s : SignSeq.{u}} {α : Ordinal.{u}} (hα : α < s.len)
    (hp : s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .plus) (z : ℤ) :
    ∃ i : (omegaPGame.{u} s).LeftMoves,
      (omegaPGame.{u} s).moveLeft i = twoPowPGame.{u} z * omegaPGame.{u} (s.prefix α) := by
  let hL := (congrArg PGame.LeftMoves (omegaPGame_eq s)).trans (PGame.leftMoves_mk _ _ _ _)
  let i := (Equiv.cast hL).symm (Sum.inr (⟨Ordinal.ToType.mk ⟨α, hα⟩, hp⟩, ⟨z⟩))
  exact ⟨i, by simpa [i] using PGame.moveLeft_of_eq_mk (omegaPGame_eq s) hL i⟩

private theorem omegaPGame_moveLeft_cases_aux {s : SignSeq.{u}} (i : (omegaPGame.{u} s).LeftMoves) :
    (omegaPGame.{u} s).moveLeft i = 0 ∨ ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
      s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .plus ∧
      (omegaPGame.{u} s).moveLeft i = twoPowPGame.{u} z * omegaPGame.{u} (s.prefix α) := by
  let hL := (congrArg PGame.LeftMoves (omegaPGame_eq s)).trans (PGame.leftMoves_mk _ _ _ _)
  have hm := PGame.moveLeft_of_eq_mk (omegaPGame_eq s) hL i
  rcases h : Equiv.cast hL i with _ | ⟨⟨k, hk⟩, ⟨z⟩⟩
  · exact Or.inl (by rw [hm, h]; rfl)
  · obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
    exact Or.inr ⟨α, hα, z, hk, by rw [hm, h]; simp⟩

private theorem omegaPGame_moveRight_of_minus_aux {s : SignSeq.{u}} {α : Ordinal.{u}}
    (hα : α < s.len) (hm : s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus) (z : ℤ) :
    ∃ j : (omegaPGame.{u} s).RightMoves,
      (omegaPGame.{u} s).moveRight j = twoPowPGame.{u} z * omegaPGame.{u} (s.prefix α) := by
  let hR := (congrArg PGame.RightMoves (omegaPGame_eq s)).trans (PGame.rightMoves_mk _ _ _ _)
  let j := (Equiv.cast hR).symm (⟨Ordinal.ToType.mk ⟨α, hα⟩, hm⟩, ⟨z⟩)
  exact ⟨j, by simpa [j] using PGame.moveRight_of_eq_mk (omegaPGame_eq s) hR j⟩

private theorem omegaPGame_moveRight_cases_aux {s : SignSeq.{u}}
    (j : (omegaPGame.{u} s).RightMoves) :
    ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
      s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus ∧
      (omegaPGame.{u} s).moveRight j = twoPowPGame.{u} z * omegaPGame.{u} (s.prefix α) := by
  let hR := (congrArg PGame.RightMoves (omegaPGame_eq s)).trans (PGame.rightMoves_mk _ _ _ _)
  have hm := PGame.moveRight_of_eq_mk (omegaPGame_eq s) hR j
  rcases h : Equiv.cast hR j with ⟨⟨k, hk⟩, ⟨z⟩⟩
  obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
  exact ⟨α, hα, z, hk, by rw [hm, h]; simp⟩

private theorem omegaPGame_lt_of_prefix_plus {s t : SignSeq.{u}}
    [PGame.IsNumeric (omegaPGame.{u} t)] {α : Ordinal.{u}} (hα : α < t.len)
    (hp : t.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .plus) (hs : s = t.prefix α) (z : ℤ) :
    twoPowPGame.{u} z * omegaPGame.{u} s < omegaPGame.{u} t := by
  subst hs; obtain ⟨i, hi⟩ := omegaPGame_moveLeft_of_plus hα hp z
  exact hi ▸ PGame.IsNumeric.moveLeft_lt (omegaPGame.{u} t) i

private theorem omegaPGame_lt_of_prefix_minus {s t : SignSeq.{u}}
    [PGame.IsNumeric (omegaPGame.{u} s)] [PGame.IsNumeric (omegaPGame.{u} t)]
    {α : Ordinal.{u}} (hα : α < s.len) (hm : s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus)
    (ht : t = s.prefix α) (z : ℤ) :
    (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} s) < Surreal.mk (omegaPGame.{u} t) := by
  subst ht; obtain ⟨j, hj⟩ := omegaPGame_moveRight_of_minus_aux hα hm (-z)
  exact twoPow_mul_lt_of_lt_neg_zpow_mul z ((mk_lt_mk_moveRight j).trans_eq
    (by rw [surreal_mk_congr hj, Surreal.mk_mul, mk_twoPowPGame]))

private theorem prefix_eq_of_lt_signSeq {s t : SignSeq.{u}} {α : Ordinal.{u}}
    (hpre : ∀ β < α, s.at β = t.at β) (ha : s.at α = none) : s = t.prefix α :=
  SignSeq.ext_iff_at.mpr fun β ↦ by
    rw [SignSeq.at_prefix]; split_ifs with hβα
    exacts [hpre β hβα, SignSeq.at_of_le ((SignSeq.at_eq_none_iff.mp ha).trans (not_lt.mp hβα))]

private theorem omegaPGame_lt_of_signSeq_lt_aux {s t : SignSeq.{u}}
    (hnum : ∀ w : SignSeq.{u}, w.len < max s.len t.len → PGame.IsNumeric (omegaPGame.{u} w))
    [PGame.IsNumeric (omegaPGame.{u} s)] [PGame.IsNumeric (omegaPGame.{u} t)]
    (hlt : s < t) (z : ℤ) :
    (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} s) < Surreal.mk (omegaPGame.{u} t) := by
  obtain ⟨α, hpre, hdiff⟩ := SignSeq.lt_iff.mp hlt
  have hlt_len : ∀ {w : SignSeq.{u}} {c : Sign}, w.at α = some c → α < w.len := fun ha ↦
    not_le.mp fun hle ↦ by rw [SignSeq.at_of_le hle] at ha; cases ha
  rcases SignSeq.optLt_iff.mp hdiff with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
  · have hα₁ := hlt_len ha₁
    exact omegaPGame_lt_of_prefix_minus hα₁ (Option.some.inj (SignSeq.at_of_lt hα₁ ▸ ha₁))
      (prefix_eq_of_lt_signSeq (fun β hβ ↦ (hpre β hβ).symm) ha₂) z
  · have hα₂ := hlt_len ha₂
    have hpg := Surreal.mk_lt_mk.mpr (omegaPGame_lt_of_prefix_plus hα₂
      (Option.some.inj (SignSeq.at_of_lt hα₂ ▸ ha₂)) (prefix_eq_of_lt_signSeq hpre ha₁) z)
    rwa [Surreal.mk_mul, mk_twoPowPGame] at hpg
  · have hα₁ := hlt_len ha₁; have hα₂ := hlt_len ha₂
    have _ := hnum (s.prefix α)
      (by rw [SignSeq.len_prefix_of_le hα₁.le]; exact lt_max_of_lt_left hα₁)
    have hw_eq : s.prefix α = t.prefix α := SignSeq.ext_iff_at.mpr fun β ↦ by
      rw [SignSeq.at_prefix, SignSeq.at_prefix]; split_ifs with hβα <;> [exact hpre β hβα; rfl]
    have h2 := Surreal.mk_lt_mk.mpr (omegaPGame_lt_of_prefix_plus hα₂
      (Option.some.inj (SignSeq.at_of_lt hα₂ ▸ ha₂)) hw_eq 0)
    rw [Surreal.mk_mul, mk_twoPowPGame, zpow_zero, one_mul] at h2
    exact (omegaPGame_lt_of_prefix_minus hα₁
      (Option.some.inj (SignSeq.at_of_lt hα₁ ▸ ha₁)) rfl z).trans h2

private theorem isNumeric_omegaPGame_of_len_le (o : Ordinal.{u}) :
    ∀ s : SignSeq.{u}, s.len ≤ o → PGame.IsNumeric (omegaPGame.{u} s) := by
  induction o using WellFoundedLT.induction with | ind o ih =>
  intro s hs
  have hnum_lt : ∀ w : SignSeq.{u}, w.len < o → PGame.IsNumeric (omegaPGame.{u} w) :=
    fun w hw ↦ ih w.len hw w le_rfl
  refine PGame.isNumeric_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨β, hβ, z₂, hm, hj⟩ := omegaPGame_moveRight_cases_aux j
    have hβo : (s.prefix β).len < o := by rw [SignSeq.len_prefix_of_le hβ.le]; exact hβ.trans_le hs
    have _ := hnum_lt _ hβo
    rcases omegaPGame_moveLeft_cases_aux i with hi | ⟨α, hα, z₁, hp, hi⟩
    · rw [hi, hj, ← Surreal.mk_lt_mk, Surreal.mk_zero, Surreal.mk_mul, mk_twoPowPGame]
      obtain ⟨i₀, hi₀⟩ := omegaPGame_zero_mem_leftMoves (s.prefix β)
      exact mul_pos (two_zpow_pos z₂)
        (by rw [← Surreal.mk_zero, ← surreal_mk_congr hi₀]; exact mk_moveLeft_lt_mk i₀)
    · have hαo : (s.prefix α).len < o := by
        rw [SignSeq.len_prefix_of_le hα.le]; exact hα.trans_le hs
      have _ := hnum_lt _ hαo
      rw [hi, hj, ← Surreal.mk_lt_mk, Surreal.mk_mul, Surreal.mk_mul, mk_twoPowPGame,
        mk_twoPowPGame]
      have hbase := omegaPGame_lt_of_signSeq_lt_aux
        (fun w hw ↦ hnum_lt w (hw.trans (max_lt hαo hβo)))
        ((SignSeq.prefix_lt_of_eq_plus hα hp).trans (SignSeq.lt_prefix_of_eq_minus hβ hm)) (z₁ - z₂)
      rw [sub_eq_add_neg z₁ z₂, add_comm z₁ (-z₂), ← two_zpow_mul_two_zpow, mul_assoc] at hbase
      exact lt_twoPow_mul_of_neg_zpow_mul_lt z₂ hbase
  · rcases omegaPGame_moveLeft_cases_aux i with hi | ⟨α, hα, z₁, _, hi⟩
    · rw [hi]; infer_instance
    · rw [hi]; exact @PGame.IsNumeric.mul _ _ (instIsNumericTwoPowPGame z₁)
        (hnum_lt _ (by rw [SignSeq.len_prefix_of_le hα.le]; exact hα.trans_le hs))
  · obtain ⟨β, hβ, z₂, _, hj⟩ := omegaPGame_moveRight_cases_aux j
    rw [hj]; exact @PGame.IsNumeric.mul _ _ (instIsNumericTwoPowPGame z₂)
      (hnum_lt _ (by rw [SignSeq.len_prefix_of_le hβ.le]; exact hβ.trans_le hs))

/-- Every canonical pre-game `omegaPGame s` is numeric. -/
instance instIsNumericOmegaPGame (s : SignSeq.{u}) : PGame.IsNumeric (omegaPGame.{u} s) :=
  isNumeric_omegaPGame_of_len_le s.len s le_rfl

private noncomputable def omegaSeq (s : SignSeq.{u}) : Surreal.{u} := Surreal.mk (omegaPGame.{u} s)

private theorem omegaSeq_pos (s : SignSeq.{u}) : (0 : Surreal.{u}) < omegaSeq s := by
  obtain ⟨i, hi⟩ := omegaPGame_zero_mem_leftMoves s
  rw [omegaSeq, ← Surreal.mk_zero, ← surreal_mk_congr hi]; exact mk_moveLeft_lt_mk i

/-- Left moves of `omegaPGame s` evaluate in `Surreal` either to `0` or to
`(2 : Surreal.{u}) ^ z * (omegaPGame (s.prefix α)).mk` for some `+` entry at `α < s.len`. -/
theorem omegaPGame_moveLeft_cases {s : SignSeq.{u}} (i : (omegaPGame.{u} s).LeftMoves) :
    Surreal.mk ((omegaPGame.{u} s).moveLeft i) = 0 ∨
      ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
        s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .plus ∧
        Surreal.mk ((omegaPGame.{u} s).moveLeft i) =
          (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} (s.prefix α)) :=
  (omegaPGame_moveLeft_cases_aux i).imp surreal_mk_congr fun ⟨α, hα, z, hp, hi⟩ ↦
    ⟨α, hα, z, hp, (surreal_mk_congr hi).trans (by rw [Surreal.mk_mul, mk_twoPowPGame])⟩

/-- Right moves of `omegaPGame s` evaluate in `Surreal` to
`(2 : Surreal.{u}) ^ z * (omegaPGame (s.prefix α)).mk` for some `-` entry at `α < s.len`. -/
theorem omegaPGame_moveRight_cases {s : SignSeq.{u}} (j : (omegaPGame.{u} s).RightMoves) :
    ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
      s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus ∧
      Surreal.mk ((omegaPGame.{u} s).moveRight j) =
        (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} (s.prefix α)) := by
  obtain ⟨α, hα, z, hm, hj⟩ := omegaPGame_moveRight_cases_aux j
  exact ⟨α, hα, z, hm,
    (surreal_mk_congr hj).trans (by rw [Surreal.mk_mul, mk_twoPowPGame])⟩

/-- Existence of a right move of `omegaPGame s` realizing
`(2 : Surreal.{u}) ^ z * (omegaPGame (s.prefix α)).mk` for any `-` entry at `α < s.len`. -/
theorem omegaPGame_moveRight_of_minus {s : SignSeq.{u}} {α : Ordinal.{u}} (hα : α < s.len)
    (hm : s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus) (z : ℤ) :
    ∃ j : (omegaPGame.{u} s).RightMoves,
      Surreal.mk ((omegaPGame.{u} s).moveRight j) =
        (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} (s.prefix α)) := by
  obtain ⟨j, hj⟩ := omegaPGame_moveRight_of_minus_aux hα hm z
  exact ⟨j, (surreal_mk_congr hj).trans (by rw [Surreal.mk_mul, mk_twoPowPGame])⟩

private theorem omegaSeq_moveLeft_cases {s : SignSeq.{u}} (i : (omegaPGame.{u} s).LeftMoves) :
    Surreal.mk ((omegaPGame.{u} s).moveLeft i) = 0 ∨
      ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
        s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .plus ∧
        Surreal.mk ((omegaPGame.{u} s).moveLeft i) =
          (2 : Surreal.{u}) ^ z * omegaSeq (s.prefix α) :=
  omegaPGame_moveLeft_cases i

private theorem omegaSeq_moveRight_cases {s : SignSeq.{u}} (j : (omegaPGame.{u} s).RightMoves) :
    ∃ (α : Ordinal.{u}) (hα : α < s.len) (z : ℤ),
      s.seq (Ordinal.ToType.mk ⟨α, hα⟩) = .minus ∧
      Surreal.mk ((omegaPGame.{u} s).moveRight j) =
        (2 : Surreal.{u}) ^ z * omegaSeq (s.prefix α) :=
  omegaPGame_moveRight_cases j

private theorem twoPow_mul_omegaSeq_lt {s t : SignSeq.{u}} (hlt : s < t) (z : ℤ) :
    (2 : Surreal.{u}) ^ z * omegaSeq s < omegaSeq t :=
  omegaPGame_lt_of_signSeq_lt_aux (fun w _ ↦ instIsNumericOmegaPGame w) hlt z

private theorem omegaSeq_lt_twoPow_mul {s t : SignSeq.{u}} (hlt : s < t) (z : ℤ) :
    omegaSeq s < (2 : Surreal.{u}) ^ z * omegaSeq t :=
  lt_twoPow_mul_of_neg_zpow_mul_lt z (twoPow_mul_omegaSeq_lt hlt (-z))

namespace Surreal

/-- Conway's `ω`-map `x ↦ ω^x` on `SetTheory.Surreal.{u}`, defined via well-founded recursion on
Gonshor sign-expansion length `SignSeq.len`. -/
noncomputable def omegaMap (x : Surreal.{u}) : Surreal.{u} :=
  omegaSeq (SignSeq.toSurrealOrderIso.symm x)

/-- `Surreal.omegaMap x` is strictly positive for every surreal number `x`. -/
theorem omegaMap_pos (x : Surreal.{u}) : (0 : Surreal.{u}) < omegaMap x := omegaSeq_pos _

/-- `Surreal.omegaMap x` is nonzero for every surreal number `x`. -/
theorem omegaMap_ne_zero (x : Surreal.{u}) : omegaMap x ≠ 0 := (omegaMap_pos x).ne'

/-- `Surreal.omegaMap 0 = 1`. -/
@[simp, grind =]
theorem omegaMap_zero : omegaMap (0 : Surreal.{u}) = 1 := by
  have hs_len : (SignSeq.toSurrealOrderIso.symm (0 : Surreal.{u})).len = 0 := by
    rw [← Ordinal.toSurreal_zero, birthday_toSurrealOrderIso_symm, Ordinal.birthday_toSurreal]
  let s := SignSeq.toSurrealOrderIso.symm (0 : Surreal.{u})
  have hemp : IsEmpty s.len.ToType := by rw [hs_len]; infer_instance
  refine mk_eq_of_pgame_equiv (PGame.le_of_forall_lf (fun i ↦ ?_) isEmptyElim)
    (PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_))
  · rcases omegaPGame_moveLeft_cases_aux i with hi | ⟨α, hα, _, _, _⟩
    · rw [hi]; exact PGame.IsNumeric.lf_iff_lt.mpr PGame.zero_lt_one
    · exact hemp.elim (Ordinal.ToType.mk ⟨α, hα⟩)
  · obtain rfl : i = default := Unique.eq_default i; rw [PGame.one_moveLeft]
    exact lf_of_mk_lt_mk (by rw [mk_zero]; exact omegaSeq_pos s)
  · obtain ⟨β, hβ, _, _, _⟩ := omegaPGame_moveRight_cases_aux j
    exact hemp.elim (Ordinal.ToType.mk ⟨β, hβ⟩)

/-- `Surreal.omegaMap` is strictly monotone. -/
theorem omegaMap_strictMono : StrictMono (omegaMap : Surreal.{u} → Surreal.{u}) := by
  intro x y hxy
  have h1 := twoPow_mul_omegaSeq_lt (SignSeq.toSurrealOrderIso.symm.strictMono hxy) 0
  rwa [zpow_zero, one_mul] at h1

@[simp, grind =]
theorem omegaMap_lt_omegaMap_iff {x y : Surreal.{u}} : omegaMap x < omegaMap y ↔ x < y :=
  omegaMap_strictMono.lt_iff_lt

@[simp, grind =]
theorem omegaMap_le_omegaMap_iff {x y : Surreal.{u}} : omegaMap x ≤ omegaMap y ↔ x ≤ y :=
  omegaMap_strictMono.le_iff_le

@[simp, grind =]
theorem omegaMap_inj {x y : Surreal.{u}} : omegaMap x = omegaMap y ↔ x = y :=
  omegaMap_strictMono.injective.eq_iff

/-- For any integer `z` and `x < y`, `(2 : Surreal.{u}) ^ z * omegaMap x < omegaMap y`. -/
theorem two_zpow_mul_omegaMap_lt_of_lt (z : ℤ) {x y : Surreal.{u}} (hxy : x < y) :
    (2 : Surreal.{u}) ^ z * omegaMap x < omegaMap y :=
  twoPow_mul_omegaSeq_lt (SignSeq.toSurrealOrderIso.symm.strictMono hxy) z

/-- Archimedean dominance: for any rational `q : ℚ` and `x < y`, `q * omegaMap x < omegaMap y`. -/
theorem rat_mul_omegaMap_lt_of_lt (q : ℚ) {x y : Surreal.{u}} (hxy : x < y) :
    (q : Surreal.{u}) * omegaMap x < omegaMap y := by
  obtain ⟨m, hm⟩ := exists_nat_ge q
  have hq : (q : Surreal.{u}) ≤ (2 : Surreal.{u}) ^ (m : ℤ) := by
    simpa [zpow_natCast] using (Rat.cast_le.mpr
      (hm.trans (Nat.cast_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)).le)) :
      ((q : ℚ) : Surreal.{u}) ≤ _)
  exact (surreal_mul_le_mul_of_nonneg_right hq (omegaMap_pos x).le).trans_lt
    (two_zpow_mul_omegaMap_lt_of_lt m hxy)

end Surreal

/-- The surreal equivalence class of `omegaPGame s` equals `Surreal.omegaMap s.toSurreal`. -/
@[simp, grind =]
theorem mk_omegaPGame (s : SignSeq.{u}) :
    Surreal.mk (omegaPGame.{u} s) = Surreal.omegaMap s.toSurreal := by
  rw [Surreal.omegaMap, ← SignSeq.toSurrealOrderIso_apply, OrderIso.symm_apply_apply]; rfl

/-! ### 2. Negation, Addition, Subtraction, and Ordinal Values of `omegaMap` -/

namespace SignSeq

/-- Opposite sign-expansion `SignSeq.neg s` flipping `plus ↔ minus` at every coordinate. -/
@[expose] def neg (s : SignSeq.{u}) : SignSeq.{u} where
  len := s.len
  seq i := -s.seq i

@[simp, grind =] theorem len_neg (s : SignSeq.{u}) : (neg s).len = s.len := rfl

@[simp, grind =]
theorem at_neg (s : SignSeq.{u}) (α : Ordinal.{u}) : (neg s).at α = (s.at α).map (- ·) := by
  by_cases h : α < s.len
  · rw [at_of_lt (show α < (neg s).len from h), at_of_lt h]; rfl
  · rw [at_of_le (show (neg s).len ≤ α from not_lt.mp h), at_of_le (not_lt.mp h)]; rfl

@[simp, grind =]
theorem prefix_neg (s : SignSeq.{u}) (α : Ordinal.{u}) : (neg s).prefix α = neg (s.prefix α) := by
  refine ext_iff_at.mpr fun β ↦ ?_; simp only [at_neg, at_prefix]; split_ifs <;> rfl

@[simp, grind =]
theorem neg_neg (s : SignSeq.{u}) : neg (neg s) = s := by
  refine ext_iff_at.mpr fun α ↦ ?_; simp only [at_neg, Option.map_map]; cases s.at α <;> simp

private theorem neg_strictAnti : StrictAnti (neg : SignSeq.{u} → SignSeq.{u}) := by
  intro s t hst; obtain ⟨α, hpre, hdiff⟩ := lt_iff.mp hst
  refine lt_iff.mpr ⟨α, fun β hβ ↦ by simp [hpre β hβ], ?_⟩
  rcases optLt_iff.mp hdiff with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [hs, ht]

private noncomputable def negToPGameRelabelling (s : SignSeq.{u}) :
    PGame.Relabelling (neg s).toPGame (-s.toPGame) :=
  WellFoundedLT.fix (motive := fun o : Ordinal.{u} ↦ ∀ t : SignSeq.{u}, t.len ≤ o →
    PGame.Relabelling (neg t).toPGame (-t.toPGame)) (fun _ ih t ht ↦ by
      have hp : ∀ c : Sign, -c = Sign.plus ↔ c = Sign.minus := by rintro (_ | _) <;> simp
      have hm : ∀ c : Sign, -c = Sign.minus ↔ c = Sign.plus := by rintro (_ | _) <;> simp
      let L1 := Equiv.cast (leftMoves_toPGame (neg t))
      let eR := (Equiv.cast (rightMoves_toPGame t)).symm
      let L := L1.trans ((Equiv.subtypeEquivRight fun i ↦ hp (t.seq i)).trans
        (eR.trans PGame.toLeftMovesNeg.symm))
      let R1 := Equiv.cast (rightMoves_toPGame (neg t))
      let eL := (Equiv.cast (leftMoves_toPGame t)).symm
      let R := R1.trans ((Equiv.subtypeEquivRight fun j ↦ hm (t.seq j)).trans
        (eL.trans PGame.toRightMovesNeg.symm))
      refine PGame.Relabelling.mk L R (fun i ↦ ?_) (fun j ↦ ?_)
      · let i' := L1 i; let j₀ := eR (Equiv.subtypeEquivRight (fun i ↦ hp (t.seq i)) i')
        have h1 := PGame.moveLeft_of_eq_mk (toPGame_def (neg t)) (leftMoves_toPGame (neg t)) i
        have h3 := PGame.moveRight_of_eq_mk (toPGame_def t) (rightMoves_toPGame t) j₀
        rw [Equiv.apply_symm_apply] at h3
        rw [h1, show (-t.toPGame).moveLeft (L i) = -t.toPGame.moveRight j₀ from
          @PGame.moveLeft_neg t.toPGame j₀, h3, prefix_neg]
        exact ih _ (i'.1.toOrd.2.trans_le ht) _ (len_prefix_of_le i'.1.toOrd.2.le).le
      · let j' := R1 (R.symm j); let i₀ := eL (Equiv.subtypeEquivRight (fun j ↦ hm (t.seq j)) j')
        have h1 := PGame.moveRight_of_eq_mk
          (toPGame_def (neg t)) (rightMoves_toPGame (neg t)) (R.symm j)
        have h2 : (-t.toPGame).moveRight j = -t.toPGame.moveLeft i₀ := by
          conv_lhs => rw [← R.apply_symm_apply j]; exact @PGame.moveRight_neg t.toPGame i₀
        have h3 := PGame.moveLeft_of_eq_mk (toPGame_def t) (leftMoves_toPGame t) i₀
        rw [Equiv.apply_symm_apply] at h3; rw [h1, h2, h3, prefix_neg]
        exact ih _ (j'.1.toOrd.2.trans_le ht) _
          (len_prefix_of_le j'.1.toOrd.2.le).le) s.len s le_rfl

/-- Negating a sign-expansion negates its surreal value. -/
@[simp, grind =]
theorem toSurreal_neg (s : SignSeq.{u}) : (neg s).toSurreal = -s.toSurreal := by
  rw [toSurreal_def, toSurreal_def, ← Surreal.mk_neg]
  exact Surreal.mk_eq_mk.mpr (negToPGameRelabelling s).equiv

end SignSeq

private theorem symm_neg_eq (x : Surreal.{u}) :
    SignSeq.toSurrealOrderIso.symm (-x) = SignSeq.neg (SignSeq.toSurrealOrderIso.symm x) := by
  apply SignSeq.strictMono_toSurreal.injective
  rw [← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply, SignSeq.toSurreal_neg,
    ← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]

private theorem pgame_zero_lt_mul_of_zero_moveLeft {A B : PGame.{u}}
    [PGame.IsNumeric A] [PGame.IsNumeric B]
    (hi₀ : ∃ i₀ : A.LeftMoves, A.moveLeft i₀ = 0)
    (hi'₀ : ∃ i'₀ : B.LeftMoves, B.moveLeft i'₀ = 0) : (0 : PGame.{u}) < A * B := by
  obtain ⟨i₀, hi₀⟩ := hi₀; obtain ⟨i'₀, hi'₀⟩ := hi'₀
  have hlt := mk_moveLeft_lt_mk (PGame.toLeftMovesMul.symm (Sum.inl (i₀, i'₀)))
  have hmk : Surreal.mk ((A * B).moveLeft (PGame.toLeftMovesMul.symm (Sum.inl (i₀, i'₀)))) = 0 :=
    (surreal_mk_congr (PGame.mul_moveLeft_inl i₀ i'₀)).trans
      (by simp [surreal_mk_congr hi₀, surreal_mk_congr hi'₀])
  rw [← Surreal.mk_lt_mk, Surreal.mk_zero, ← hmk]; exact hlt

private theorem omegaSeq_moveLeft_bounds {t : SignSeq.{u}}
    (hinv : ∀ {α : Ordinal.{u}}, α < t.len →
      omegaSeq (t.prefix α) * omegaSeq (SignSeq.neg (t.prefix α)) = 1)
    (i : (omegaPGame.{u} t).LeftMoves) :
    let x := Surreal.mk ((omegaPGame.{u} t).moveLeft i)
    (0 : Surreal.{u}) ≤ x ∧ 2 * x < omegaSeq t ∧ 4 * (x * omegaSeq (SignSeq.neg t)) < 1 := by
  rcases omegaSeq_moveLeft_cases i with hi | ⟨α, hα, w, hp, hi⟩
  · simp only [hi]; exact ⟨le_rfl, by simpa using omegaSeq_pos t, by simp⟩
  · simp only [hi]
    have hlt := surreal_mul_lt_mul_of_pos_left (twoPow_mul_omegaSeq_lt
      (SignSeq.neg_strictAnti (SignSeq.prefix_lt_of_eq_plus hα hp)) (w + 2))
      (omegaSeq_pos (t.prefix α))
    rw [hinv hα] at hlt
    refine ⟨(mul_pos (two_zpow_pos w) (omegaSeq_pos (t.prefix α))).le, ?_, ?_⟩
    · rw [two_mul_eq_zpow_add_one]
      exact twoPow_mul_omegaSeq_lt (SignSeq.prefix_lt_of_eq_plus hα hp) (w + 1)
    · rwa [show 4 * (((2 : Surreal.{u}) ^ w * omegaSeq (t.prefix α)) * omegaSeq (SignSeq.neg t)) =
        omegaSeq (t.prefix α) * ((2 : Surreal.{u}) ^ (w + 2) * omegaSeq (SignSeq.neg t)) by
        rw [← four_mul_eq_zpow_add_two]; ring]

private theorem omegaSeq_moveRight_bounds {t : SignSeq.{u}}
    (hinv : ∀ {α : Ordinal.{u}}, α < t.len →
      omegaSeq (t.prefix α) * omegaSeq (SignSeq.neg (t.prefix α)) = 1)
    (j : (omegaPGame.{u} t).RightMoves) :
    let x := Surreal.mk ((omegaPGame.{u} t).moveRight j)
    (0 : Surreal.{u}) < x ∧ 2 * omegaSeq t < x ∧ 4 < x * omegaSeq (SignSeq.neg t) := by
  obtain ⟨α, hα, w, hm, hj⟩ := omegaSeq_moveRight_cases j; simp only [hj]
  have h2a := surreal_mul_lt_mul_of_pos_left
    (omegaSeq_lt_twoPow_mul (SignSeq.lt_prefix_of_eq_minus hα hm) (w - 1))
    (by norm_num : (0 : Surreal.{u}) < 2)
  rw [two_mul_eq_zpow_add_one, sub_add_cancel] at h2a
  have hlt := surreal_mul_lt_mul_of_pos_left (omegaSeq_lt_twoPow_mul
    (SignSeq.neg_strictAnti (SignSeq.lt_prefix_of_eq_minus hα hm)) (w - 2))
    (omegaSeq_pos (t.prefix α))
  rw [hinv hα] at hlt
  have h4 := surreal_mul_lt_mul_of_pos_left hlt (by norm_num : (0 : Surreal.{u}) < 4)
  rw [mul_one, show (4 : Surreal.{u}) * (omegaSeq (t.prefix α) *
      ((2 : Surreal.{u}) ^ (w - 2) * omegaSeq (SignSeq.neg t))) =
      ((2 : Surreal.{u}) ^ w * omegaSeq (t.prefix α)) * omegaSeq (SignSeq.neg t) by
    rw [mul_left_comm (4 : Surreal.{u}) (omegaSeq (t.prefix α)), four_mul_eq_zpow_add_two,
      sub_add_cancel]; ring] at h4
  exact ⟨mul_pos (two_zpow_pos w) (omegaSeq_pos (t.prefix α)), h2a, h4⟩

private theorem omegaSeq_mul_omegaSeq_neg (s : SignSeq.{u}) :
    omegaSeq s * omegaSeq (SignSeq.neg s) = 1 := by
  suffices ∀ o : Ordinal.{u}, ∀ t : SignSeq.{u}, t.len ≤ o →
      omegaSeq t * omegaSeq (SignSeq.neg t) = 1 from this s.len s le_rfl
  intro o; induction o using WellFoundedLT.induction with | ind o ih =>
  intro t ht
  let A := omegaPGame.{u} t; let B := omegaPGame.{u} (SignSeq.neg t)
  let a := omegaSeq t; let b := omegaSeq (SignSeq.neg t)
  have hinv : ∀ {α : Ordinal.{u}} (hα : α < t.len),
      omegaSeq (t.prefix α) * omegaSeq (SignSeq.neg (t.prefix α)) = 1 := fun {α} hα ↦
    ih α (hα.trans_le ht) (t.prefix α) (SignSeq.len_prefix_of_le hα.le).le
  have hinv_neg : ∀ {α : Ordinal.{u}} (hα : α < (SignSeq.neg t).len),
      omegaSeq ((SignSeq.neg t).prefix α) * omegaSeq (SignSeq.neg ((SignSeq.neg t).prefix α)) =
        1 := fun {α} hα ↦ by rw [SignSeq.prefix_neg, SignSeq.neg_neg, mul_comm]; exact hinv hα
  have hAL := omegaSeq_moveLeft_bounds hinv; have hAR := omegaSeq_moveRight_bounds hinv
  have hBL : ∀ i' : B.LeftMoves, let y := Surreal.mk (B.moveLeft i')
      (0 : Surreal.{u}) ≤ y ∧ 2 * y < b ∧ 4 * (a * y) < 1 := fun i' ↦ by
    have h := omegaSeq_moveLeft_bounds hinv_neg i'; dsimp only at h ⊢
    rwa [SignSeq.neg_neg, mul_comm _ a] at h
  have hBR : ∀ j' : B.RightMoves, let y := Surreal.mk (B.moveRight j')
      (0 : Surreal.{u}) < y ∧ 2 * b < y ∧ 4 < a * y := fun j' ↦ by
    have h := omegaSeq_moveRight_bounds hinv_neg j'; dsimp only at h ⊢
    rwa [SignSeq.neg_neg, mul_comm _ a] at h
  have hle1 : A * B ≤ (1 : PGame.{u}) := by
    refine PGame.le_of_forall_lf (PGame.forall_leftMoves_mul.mpr ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩)
      isEmptyElim
    · rw [PGame.mul_moveLeft_inl]; refine lf_of_mk_lt_mk ?_
      rw [Surreal.mk_one, Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul,
        Surreal.mk_mul]
      exact surreal_add_sub_lt_one (hAL i).2.2 (hBL i').2.2 (mul_nonneg (hAL i).1 (hBL i').1)
    · rw [PGame.mul_moveLeft_inr]; refine lf_of_mk_lt_mk ?_
      rw [Surreal.mk_one, Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul,
        Surreal.mk_mul]
      exact surreal_add_sub_lt_of_prod_lt zero_lt_one
        (mul_pos (hAR j).1 (sub_pos.mpr (hBR j').2.1))
        (mul_pos (hBR j').1 (sub_pos.mpr (hAR j).2.1))
  have hge1 : (1 : PGame.{u}) ≤ A * B := by
    refine PGame.le_of_forall_lf (fun i ↦ ?_)
      (PGame.forall_rightMoves_mul.mpr ⟨fun i j' ↦ ?_, fun j i' ↦ ?_⟩)
    · obtain rfl : i = default := Unique.eq_default i; rw [PGame.one_moveLeft]
      exact PGame.IsNumeric.lf_iff_lt.mpr (pgame_zero_lt_mul_of_zero_moveLeft
        (omegaPGame_zero_mem_leftMoves t) (omegaPGame_zero_mem_leftMoves (SignSeq.neg t)))
    · rw [PGame.mul_moveRight_inl]; refine lf_of_mk_lt_mk ?_
      rw [Surreal.mk_one, Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul,
        Surreal.mk_mul]
      exact surreal_lt_add_sub (mul_nonneg (hAL i).1 (omegaSeq_pos _).le)
        ((by norm_num : (2 : Surreal.{u}) * 1 < 4).trans (hBR j').2.2)
        (mul_pos (sub_pos.mpr (hAL i).2.1) (hBR j').1)
    · rw [PGame.mul_moveRight_inr]; refine lf_of_mk_lt_mk ?_
      rw [Surreal.mk_one, Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul,
        Surreal.mk_mul]
      set x := Surreal.mk (A.moveRight j); set y := Surreal.mk (B.moveLeft i')
      change 1 < x * b + a * y - x * y
      rw [mul_comm x b, mul_comm a y, mul_comm x y, add_comm (b * x)]
      exact surreal_lt_add_sub (mul_comm a y ▸ mul_nonneg (omegaSeq_pos t).le (hBL i').1)
        ((by norm_num : (2 : Surreal.{u}) * 1 < 4).trans (mul_comm x b ▸ (hAR j).2.2))
        (mul_comm x (b - 2 * y) ▸ mul_pos (hAR j).1 (sub_pos.mpr (hBL i').2.1))
  change Surreal.mk A * Surreal.mk B = 1
  rw [← Surreal.mk_mul, ← Surreal.mk_one]; exact mk_eq_of_pgame_equiv hle1 hge1

namespace Surreal

/-- Multiplicative inverse law `omegaMap (-x) = (omegaMap x)⁻¹`. -/
@[simp, grind =]
theorem omegaMap_neg (x : Surreal.{u}) : omegaMap (-x) = (omegaMap x)⁻¹ := by
  have h := omegaSeq_mul_omegaSeq_neg (SignSeq.toSurrealOrderIso.symm x)
  exact eq_inv_of_mul_eq_one_right
    (by change omegaSeq _ * omegaSeq (SignSeq.toSurrealOrderIso.symm (-x)) = 1; rwa [symm_neg_eq])

end Surreal

private theorem simplicity_of_pgame (X : PGame.{u}) [PGame.IsNumeric X] :
    ∀ u : Surreal.{u}, u.birthday < (Surreal.mk X).birthday →
      (∃ i : X.LeftMoves, u ≤ Surreal.mk (X.moveLeft i)) ∨
        (∃ j : X.RightMoves, Surreal.mk (X.moveRight j) ≤ u) := by
  let L := Set.range (fun i : X.LeftMoves ↦ Surreal.mk (X.moveLeft i))
  let R := Set.range (fun j : X.RightMoves ↦ Surreal.mk (X.moveRight j))
  have hLR : ∀ l ∈ L, ∀ r ∈ R, l < r := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Surreal.mk_lt_mk.mpr (PGame.IsNumeric.moveLeft_lt_moveRight X i j)
  obtain ⟨z, ⟨hz, hzmin⟩, _⟩ := Surreal.exists_simplest_between hLR
  have hz' := Surreal.fits_iff.mp hz
  have hz_eq : z = Surreal.mk X := by
    let s := SignSeq.toSurrealOrderIso.symm z
    have hs : s.toSurreal = z := by
      rw [← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
    have hnpre : ∀ (g : PGame.{u}) [PGame.IsNumeric g] {α : Ordinal.{u}}, α < s.len →
        Surreal.mk g = (s.prefix α).toSurreal → ¬ g.Fits X := fun g _ α hα hmk hg ↦
      (by rw [SignSeq.birthday_toSurreal, SignSeq.len_prefix_of_le hα.le,
          ← Surreal.birthday_toSurrealOrderIso_symm]; exact hα :
        (s.prefix α).toSurreal.birthday < z.birthday).not_ge (hzmin _ (Surreal.fits_iff.mpr
        ⟨fun _ ⟨a, ha⟩ ↦ ha ▸ hmk ▸ Surreal.mk_lt_mk.mpr (hg.1 a),
         fun _ ⟨b, hb'⟩ ↦ hb' ▸ hmk ▸ Surreal.mk_lt_mk.mpr (hg.2 b)⟩))
    have hfits : s.toPGame.Fits X := PGame.fits_iff.mpr
      ⟨fun i ↦ Surreal.mk_lt_mk.mp
         ((hz'.1 _ ⟨i, rfl⟩).trans_eq (hs.symm.trans (SignSeq.toSurreal_def s))),
       fun j ↦ Surreal.mk_lt_mk.mp
         ((SignSeq.toSurreal_def s).symm.trans_lt (hs.symm ▸ hz'.2 _ ⟨j, rfl⟩))⟩
    refine hs.symm.trans (SignSeq.toSurreal_def s ▸ Surreal.mk_eq_mk.mpr
      (PGame.IsNumeric.equiv_of_fits_of_not_fits hfits (fun i ↦ ?_) (fun j ↦ ?_)))
    · have _ := PGame.IsNumeric.moveLeft s.toPGame i
      exact hnpre _ (Equiv.cast (SignSeq.leftMoves_toPGame s) i).1.toOrd.2
        ((surreal_mk_congr (PGame.moveLeft_of_eq_mk
          (SignSeq.toPGame_def s) (SignSeq.leftMoves_toPGame s) i)).trans
          (SignSeq.toSurreal_def _).symm)
    · have _ := PGame.IsNumeric.moveRight s.toPGame j
      exact hnpre _ (Equiv.cast (SignSeq.rightMoves_toPGame s) j).1.toOrd.2
        ((surreal_mk_congr (PGame.moveRight_of_eq_mk
          (SignSeq.toPGame_def s) (SignSeq.rightMoves_toPGame s) j)).trans
          (SignSeq.toSurreal_def _).symm)
  intro u hu
  have hnfits : ¬ u.Fits L R := fun h ↦ hu.not_ge (hz_eq ▸ hzmin u h)
  rw [Surreal.fits_iff, not_and_or] at hnfits
  rcases hnfits with hL | hR
  · push Not at hL; obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hL; exact Or.inl ⟨i, hi⟩
  · push Not at hR; obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hR; exact Or.inr ⟨j, hj⟩

private theorem exists_le_moveLeft_of_canon (X : PGame.{u}) [PGame.IsNumeric X]
    {u : Surreal.{u}} (hu : u < Surreal.mk X) (hb : u.birthday < (Surreal.mk X).birthday) :
    ∃ i₀ : X.LeftMoves, u ≤ Surreal.mk (X.moveLeft i₀) :=
  (simplicity_of_pgame X u hb).resolve_right fun ⟨j, hj⟩ ↦
    (hu.trans (mk_lt_mk_moveRight j)).not_ge hj

private theorem exists_moveRight_le_of_canon (X : PGame.{u}) [PGame.IsNumeric X]
    {u : Surreal.{u}} (hu : Surreal.mk X < u) (hb : u.birthday < (Surreal.mk X).birthday) :
    ∃ j₀ : X.RightMoves, Surreal.mk (X.moveRight j₀) ≤ u :=
  (simplicity_of_pgame X u hb).resolve_left fun ⟨i, hi⟩ ↦ ((mk_moveLeft_lt_mk i).trans hu).not_ge hi

private noncomputable def omegaOutPGame (x : Surreal.{u}) : PGame.{u} :=
  (Quotient.out (Surreal.omegaMap x)).1

private instance instIsNumericOmegaOutPGame (x : Surreal.{u}) :
    PGame.IsNumeric (omegaOutPGame.{u} x) := (Quotient.out (Surreal.omegaMap x)).2

private theorem mk_omegaOutPGame (x : Surreal.{u}) :
    Surreal.mk (omegaOutPGame.{u} x) = Surreal.omegaMap x := Quotient.out_eq (Surreal.omegaMap x)

private noncomputable def omegaGenPGame (X : PGame.{u}) [PGame.IsNumeric X] : PGame.{u} :=
  PGame.mk (PUnit.{u + 1} ⊕ (X.LeftMoves × ULift.{u} ℤ)) (X.RightMoves × ULift.{u} ℤ)
    (Sum.elim (fun _ ↦ 0) fun ⟨i, z⟩ ↦
      twoPowPGame.{u} z.down * omegaOutPGame.{u} (Surreal.mk (X.moveLeft i)))
    (fun ⟨j, z⟩ ↦ twoPowPGame.{u} z.down * omegaOutPGame.{u} (Surreal.mk (X.moveRight j)))

private instance instIsNumericOmegaGenPGame (X : PGame.{u}) [PGame.IsNumeric X] :
    PGame.IsNumeric (omegaGenPGame.{u} X) := by
  have hL : ∀ k₁ : (omegaGenPGame.{u} X).LeftMoves,
      PGame.IsNumeric ((omegaGenPGame.{u} X).moveLeft k₁) := by
    rintro (_ | ⟨i, z⟩) <;> dsimp [omegaGenPGame] <;> infer_instance
  have hR : ∀ k₂ : (omegaGenPGame.{u} X).RightMoves,
      PGame.IsNumeric ((omegaGenPGame.{u} X).moveRight k₂) := by
    rintro ⟨j, z⟩; dsimp [omegaGenPGame]; infer_instance
  refine PGame.isNumeric_iff.mpr ⟨fun k₁ k₂ ↦ ?_, hL, hR⟩
  have _ := hL k₁; have _ := hR k₂; rcases k₂ with ⟨j, ⟨z₂⟩⟩
  have hlt2 := lt_twoPow_mul_of_neg_zpow_mul_lt z₂
    (Surreal.two_zpow_mul_omegaMap_lt_of_lt (-z₂) (mk_lt_mk_moveRight j))
  rw [← Surreal.mk_lt_mk]
  change Surreal.mk ((omegaGenPGame.{u} X).moveLeft k₁) <
    Surreal.mk (twoPowPGame.{u} z₂ * omegaOutPGame.{u} (Surreal.mk (X.moveRight j)))
  rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]
  rcases k₁ with _ | ⟨i, ⟨z₁⟩⟩
  · change Surreal.mk (0 : PGame.{u}) < _; rw [Surreal.mk_zero]
    exact (Surreal.omegaMap_pos _).trans hlt2
  · change Surreal.mk (twoPowPGame.{u} z₁ * omegaOutPGame.{u} (Surreal.mk (X.moveLeft i))) < _
    rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]
    exact (Surreal.two_zpow_mul_omegaMap_lt_of_lt z₁ (mk_moveLeft_lt_mk i)).trans hlt2

private theorem omegaGenPGame_moveLeft_cases {X : PGame.{u}} [PGame.IsNumeric X]
    (k : (omegaGenPGame.{u} X).LeftMoves) :
    Surreal.mk ((omegaGenPGame.{u} X).moveLeft k) = 0 ∨
      ∃ (i : X.LeftMoves) (z : ℤ), Surreal.mk ((omegaGenPGame.{u} X).moveLeft k) =
        (2 : Surreal.{u}) ^ z * Surreal.omegaMap (Surreal.mk (X.moveLeft i)) := by
  rcases k with _ | ⟨i, ⟨z⟩⟩
  · exact Or.inl Surreal.mk_zero
  · refine Or.inr ⟨i, z, ?_⟩
    change Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (X.moveLeft i))) = _
    rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]

private theorem omegaGenPGame_moveRight_cases {X : PGame.{u}} [PGame.IsNumeric X]
    (k : (omegaGenPGame.{u} X).RightMoves) :
    ∃ (j : X.RightMoves) (z : ℤ), Surreal.mk ((omegaGenPGame.{u} X).moveRight k) =
      (2 : Surreal.{u}) ^ z * Surreal.omegaMap (Surreal.mk (X.moveRight j)) := by
  rcases k with ⟨j, ⟨z⟩⟩; refine ⟨j, z, ?_⟩
  change Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (X.moveRight j))) = _
  rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]

private theorem omegaGenPGame_moveLeft_two_mul_lt {X : PGame.{u}} [PGame.IsNumeric X]
    (i : (omegaGenPGame.{u} X).LeftMoves) :
    0 ≤ Surreal.mk ((omegaGenPGame.{u} X).moveLeft i) ∧
      (Surreal.mk ((omegaGenPGame.{u} X).moveLeft i) = 0 ∨
        2 * Surreal.mk ((omegaGenPGame.{u} X).moveLeft i) < Surreal.omegaMap (Surreal.mk X)) := by
  rcases omegaGenPGame_moveLeft_cases i with hi | ⟨i₁, z₁, hi⟩
  · rw [hi]; exact ⟨le_rfl, Or.inl rfl⟩
  · rw [hi, two_mul_eq_zpow_add_one]
    exact ⟨(mul_pos (two_zpow_pos z₁) (Surreal.omegaMap_pos _)).le,
      Or.inr (Surreal.two_zpow_mul_omegaMap_lt_of_lt (z₁ + 1) (mk_moveLeft_lt_mk i₁))⟩

private theorem mk_omegaGenPGame (X : PGame.{u}) [PGame.IsNumeric X] :
    Surreal.mk (omegaGenPGame.{u} X) = Surreal.omegaMap (Surreal.mk X) := by
  let s := SignSeq.toSurrealOrderIso.symm (Surreal.mk X)
  have hs_eq : s.toSurreal = Surreal.mk X := by
    rw [← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]
  have hbd : ∀ {α : Ordinal.{u}}, α < s.len →
      (s.prefix α).toSurreal.birthday < (Surreal.mk X).birthday := fun {α} hα ↦ by
    rw [SignSeq.birthday_toSurreal, SignSeq.len_prefix_of_le hα.le,
      ← Surreal.birthday_toSurrealOrderIso_symm]; exact hα
  have hle1 : omegaGenPGame.{u} X ≤ omegaPGame.{u} s := by
    refine PGame.le_of_forall_lf (fun k ↦ lf_of_mk_lt_mk ?_) (fun j ↦ ?_)
    · rcases omegaGenPGame_moveLeft_cases k with hk | ⟨i, z, hk⟩
      · rw [hk]; exact omegaSeq_pos s
      · rw [hk]; exact Surreal.two_zpow_mul_omegaMap_lt_of_lt z (mk_moveLeft_lt_mk i)
    · obtain ⟨β, hβ, w, hm, hj⟩ := omegaPGame_moveRight_cases j
      obtain ⟨j₀, hj₀⟩ := exists_moveRight_le_of_canon X
        (hs_eq ▸ SignSeq.strictMono_toSurreal (SignSeq.lt_prefix_of_eq_minus hβ hm)) (hbd hβ)
      let k₀ : (omegaGenPGame.{u} X).RightMoves := (j₀, ⟨w⟩)
      refine PGame.IsNumeric.lf_iff_lt.mpr
        ((PGame.IsNumeric.lt_moveRight (omegaGenPGame.{u} X) k₀).trans_le (Surreal.mk_le_mk.mp ?_))
      change Surreal.mk (twoPowPGame.{u} w * omegaOutPGame.{u} (Surreal.mk (X.moveRight j₀))) ≤ _
      rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame, hj, mk_omegaPGame]
      exact surreal_mul_le_mul_of_nonneg_left
        (Surreal.omegaMap_le_omegaMap_iff.mpr hj₀) (two_zpow_pos w).le
  have hle2 : omegaPGame.{u} s ≤ omegaGenPGame.{u} X := by
    refine PGame.le_of_forall_lf (fun i ↦ ?_) (fun k ↦ lf_of_mk_lt_mk ?_)
    · rcases omegaPGame_moveLeft_cases i with hi | ⟨α, hα, w, hp, hi⟩
      · exact lf_of_mk_lt_mk (hi ▸ by
          rw [← Surreal.mk_zero]
          exact mk_moveLeft_lt_mk (X := omegaGenPGame.{u} X) (Sum.inl PUnit.unit))
      · obtain ⟨i₀, hi₀⟩ := exists_le_moveLeft_of_canon X
          (hs_eq ▸ SignSeq.strictMono_toSurreal (SignSeq.prefix_lt_of_eq_plus hα hp)) (hbd hα)
        let k₀ : (omegaGenPGame.{u} X).LeftMoves := Sum.inr (i₀, ⟨w⟩)
        refine PGame.IsNumeric.lf_iff_lt.mpr (Surreal.mk_lt_mk.mp
          (lt_of_le_of_lt ?_ (mk_moveLeft_lt_mk (X := omegaGenPGame.{u} X) k₀)))
        change _ ≤ Surreal.mk (twoPowPGame.{u} w * omegaOutPGame.{u} (Surreal.mk (X.moveLeft i₀)))
        rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame, hi, mk_omegaPGame]
        exact surreal_mul_le_mul_of_nonneg_left
          (Surreal.omegaMap_le_omegaMap_iff.mpr hi₀) (two_zpow_pos w).le
    · obtain ⟨j, z, hk⟩ := omegaGenPGame_moveRight_cases k; rw [hk]
      exact lt_twoPow_mul_of_neg_zpow_mul_lt z
        (Surreal.two_zpow_mul_omegaMap_lt_of_lt (-z) (mk_lt_mk_moveRight j))
  exact mk_eq_of_pgame_equiv hle1 hle2

private theorem pgame_lf_moveLeft_of_mk_eq {X Y : PGame.{u}}
    [PGame.IsNumeric X] [PGame.IsNumeric Y] (i : Y.LeftMoves)
    (h : Surreal.mk X = Surreal.mk (Y.moveLeft i)) : PGame.LF X Y :=
  PGame.IsNumeric.lf_iff_lt.mpr
    ((Surreal.mk_le_mk.mp h.le).trans_lt (PGame.IsNumeric.moveLeft_lt Y i))

private theorem pgame_moveRight_lf_of_mk_eq {X Y : PGame.{u}}
    [PGame.IsNumeric X] [PGame.IsNumeric Y] (j : X.RightMoves)
    (h : Surreal.mk (X.moveRight j) = Surreal.mk Y) : PGame.LF X Y :=
  PGame.IsNumeric.lf_iff_lt.mpr
    ((PGame.IsNumeric.lt_moveRight X j).trans_le (Surreal.mk_le_mk.mp h.le))

private theorem omegaGenPGame_add_le_mul_left (g h : PGame.{u})
    [PGame.IsNumeric g] [PGame.IsNumeric h]
    (ihgL : ∀ i : g.LeftMoves, Surreal.omegaMap (Surreal.mk (g.moveLeft i + h)) =
      Surreal.omegaMap (Surreal.mk (g.moveLeft i)) * Surreal.omegaMap (Surreal.mk h))
    (ihhL : ∀ i' : h.LeftMoves, Surreal.omegaMap (Surreal.mk (g + h.moveLeft i')) =
      Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk (h.moveLeft i')))
    (k : (omegaGenPGame.{u} (g + h)).LeftMoves) :
    PGame.LF ((omegaGenPGame.{u} (g + h)).moveLeft k)
      (omegaGenPGame.{u} g * omegaGenPGame.{u} h) := by
  rcases omegaGenPGame_moveLeft_cases k with hk | ⟨k', z, hk⟩
  · refine lf_of_mk_lt_mk ?_; rw [hk, ← Surreal.mk_zero]
    exact Surreal.mk_lt_mk.mpr (pgame_zero_lt_mul_of_zero_moveLeft
      ⟨(Sum.inl PUnit.unit : (omegaGenPGame.{u} g).LeftMoves), rfl⟩
      ⟨(Sum.inl PUnit.unit : (omegaGenPGame.{u} h).LeftMoves), rfl⟩)
  · obtain ⟨i | i', rfl⟩ := (@PGame.toLeftMovesAdd g h).symm.surjective k'
    · let kA : (omegaGenPGame.{u} g).LeftMoves := Sum.inr (i, ⟨z⟩)
      let i'₀ : (omegaGenPGame.{u} h).LeftMoves := Sum.inl PUnit.unit
      refine pgame_lf_moveLeft_of_mk_eq (PGame.toLeftMovesMul.symm (Sum.inl (kA, i'₀))) ?_
      rw [hk, surreal_mk_congr (@PGame.add_moveLeft_inl g h i), ihgL i,
        surreal_mk_congr (PGame.mul_moveLeft_inl kA i'₀), Surreal.mk_sub, Surreal.mk_add,
        Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul, mk_omegaGenPGame h]
      change _ = Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (g.moveLeft i))) *
        Surreal.omegaMap (Surreal.mk h) + _ * Surreal.mk (0 : PGame.{u}) - _ * Surreal.mk 0
      rw [Surreal.mk_zero, Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]; ring
    · let i₀ : (omegaGenPGame.{u} g).LeftMoves := Sum.inl PUnit.unit
      let kB : (omegaGenPGame.{u} h).LeftMoves := Sum.inr (i', ⟨z⟩)
      refine pgame_lf_moveLeft_of_mk_eq (PGame.toLeftMovesMul.symm (Sum.inl (i₀, kB))) ?_
      rw [hk, surreal_mk_congr (@PGame.add_moveLeft_inr g h i'), ihhL i',
        surreal_mk_congr (PGame.mul_moveLeft_inl i₀ kB), Surreal.mk_sub, Surreal.mk_add,
        Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul, mk_omegaGenPGame g]
      change _ = Surreal.mk (0 : PGame.{u}) * _ + Surreal.omegaMap (Surreal.mk g) *
        Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (h.moveLeft i'))) -
        Surreal.mk (0 : PGame.{u}) * _
      rw [Surreal.mk_zero, Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]; ring

private theorem omegaGenPGame_add_lt_mul_right {g h : PGame.{u}}
    [PGame.IsNumeric g] [PGame.IsNumeric h] {k : (omegaGenPGame.{u} (g + h)).RightMoves}
    (z : ℤ) (M : Surreal.{u})
    (hk : Surreal.mk ((omegaGenPGame.{u} (g + h)).moveRight k) = (2 : Surreal.{u}) ^ (z - 1) * M) :
    2 * Surreal.omegaMap (Surreal.mk (g + h)) < (2 : Surreal.{u}) ^ z * M := by
  have h2 := surreal_mul_lt_mul_of_pos_left (hk ▸ mk_lt_mk_moveRight k)
    (by norm_num : (0 : Surreal.{u}) < 2)
  rwa [two_mul_eq_zpow_add_one, sub_add_cancel, mk_omegaGenPGame (g + h)] at h2

private theorem omegaGenPGame_add_le_mul_right_inl (g h : PGame.{u})
    [PGame.IsNumeric g] [PGame.IsNumeric h]
    (ihhR : ∀ j' : h.RightMoves, Surreal.omegaMap (Surreal.mk (g + h.moveRight j')) =
      Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk (h.moveRight j')))
    (i : (omegaGenPGame.{u} g).LeftMoves) (j' : (omegaGenPGame.{u} h).RightMoves) :
    PGame.LF (omegaGenPGame.{u} (g + h))
      ((omegaGenPGame.{u} g * omegaGenPGame.{u} h).moveRight
        (PGame.toRightMovesMul.symm (Sum.inl (i, j')))) := by
  obtain ⟨j'₁, z₂, hj'⟩ := omegaGenPGame_moveRight_cases j'
  have hc_lt := omegaGenPGame_add_lt_mul_right (g := g) (h := h)
    (k := ((@PGame.toRightMovesAdd g h).symm (Sum.inr j'₁), ⟨z₂ - 1⟩)) z₂
    (Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk (h.moveRight j'₁))) (by
      change Surreal.mk (twoPowPGame.{u} (z₂ - 1) * omegaOutPGame.{u}
        (Surreal.mk ((g + h).moveRight ((@PGame.toRightMovesAdd g h).symm (Sum.inr j'₁))))) = _
      rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame,
        surreal_mk_congr (@PGame.add_moveRight_inr g h j'₁), ihhR j'₁, ← mul_assoc])
  rw [mul_left_comm] at hc_lt
  rw [PGame.mul_moveRight_inl]; refine lf_of_mk_lt_mk ?_
  rw [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul,
    mk_omegaGenPGame g, mk_omegaGenPGame h, mk_omegaGenPGame (g + h), hj']
  exact surreal_lt_add_sub_of_cases hc_lt (Surreal.omegaMap_pos _) (Surreal.omegaMap_pos _).le
    (mul_pos (two_zpow_pos z₂) (Surreal.omegaMap_pos _))
    (omegaGenPGame_moveLeft_two_mul_lt i).1 (omegaGenPGame_moveLeft_two_mul_lt i).2

private theorem omegaGenPGame_add_le_mul_right_inr (g h : PGame.{u})
    [PGame.IsNumeric g] [PGame.IsNumeric h]
    (ihgR : ∀ j : g.RightMoves, Surreal.omegaMap (Surreal.mk (g.moveRight j + h)) =
      Surreal.omegaMap (Surreal.mk (g.moveRight j)) * Surreal.omegaMap (Surreal.mk h))
    (j : (omegaGenPGame.{u} g).RightMoves) (i' : (omegaGenPGame.{u} h).LeftMoves) :
    PGame.LF (omegaGenPGame.{u} (g + h))
      ((omegaGenPGame.{u} g * omegaGenPGame.{u} h).moveRight
        (PGame.toRightMovesMul.symm (Sum.inr (j, i')))) := by
  let a := Surreal.omegaMap (Surreal.mk g); let b := Surreal.omegaMap (Surreal.mk h)
  obtain ⟨j₁, z₁, hj⟩ := omegaGenPGame_moveRight_cases j
  have hc_lt := omegaGenPGame_add_lt_mul_right (g := g) (h := h)
    (k := ((@PGame.toRightMovesAdd g h).symm (Sum.inl j₁), ⟨z₁ - 1⟩)) z₁
    (Surreal.omegaMap (Surreal.mk (g.moveRight j₁)) * b) (by
      change Surreal.mk (twoPowPGame.{u} (z₁ - 1) * omegaOutPGame.{u}
        (Surreal.mk ((g + h).moveRight ((@PGame.toRightMovesAdd g h).symm (Sum.inl j₁))))) = _
      rw [Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame,
        surreal_mk_congr (@PGame.add_moveRight_inl g h j₁), ihgR j₁, ← mul_assoc])
  rw [← mul_assoc] at hc_lt
  rw [PGame.mul_moveRight_inr]; refine lf_of_mk_lt_mk ?_
  rw [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul,
    mk_omegaGenPGame g, mk_omegaGenPGame h, mk_omegaGenPGame (g + h), hj]
  set x := (2 : Surreal.{u}) ^ z₁ * Surreal.omegaMap (Surreal.mk (g.moveRight j₁))
  set y := Surreal.mk ((omegaGenPGame.{u} h).moveLeft i')
  rw [mul_comm x b, mul_comm a y, mul_comm x y, add_comm (b * x)]
  exact surreal_lt_add_sub_of_cases (mul_comm x b ▸ hc_lt) (Surreal.omegaMap_pos _)
    (Surreal.omegaMap_pos _).le (mul_pos (two_zpow_pos z₁) (Surreal.omegaMap_pos _))
    (omegaGenPGame_moveLeft_two_mul_lt i').1 (omegaGenPGame_moveLeft_two_mul_lt i').2

private theorem mul_omegaGenPGame_le_add_left (g h : PGame.{u})
    [PGame.IsNumeric g] [PGame.IsNumeric h]
    (ihgL : ∀ i : g.LeftMoves, Surreal.omegaMap (Surreal.mk (g.moveLeft i + h)) =
      Surreal.omegaMap (Surreal.mk (g.moveLeft i)) * Surreal.omegaMap (Surreal.mk h))
    (ihhL : ∀ i' : h.LeftMoves, Surreal.omegaMap (Surreal.mk (g + h.moveLeft i')) =
      Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk (h.moveLeft i'))) :
    ∀ k : (omegaGenPGame.{u} g * omegaGenPGame.{u} h).LeftMoves,
      PGame.LF ((omegaGenPGame.{u} g * omegaGenPGame.{u} h).moveLeft k)
        (omegaGenPGame.{u} (g + h)) := by
  let a := Surreal.omegaMap (Surreal.mk g); let b := Surreal.omegaMap (Surreal.mk h)
  let c := Surreal.omegaMap (Surreal.mk (g + h))
  refine PGame.forall_leftMoves_mul.mpr ⟨fun i i' ↦ ?_, fun j j' ↦ ?_⟩
  · rw [PGame.mul_moveLeft_inl]; refine lf_of_mk_lt_mk ?_
    rw [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul,
      mk_omegaGenPGame g, mk_omegaGenPGame h, mk_omegaGenPGame (g + h)]
    set x := Surreal.mk ((omegaGenPGame.{u} g).moveLeft i)
    set y := Surreal.mk ((omegaGenPGame.{u} h).moveLeft i')
    have hx : 0 ≤ x ∧ 2 * (x * b) < c := by
      rcases omegaGenPGame_moveLeft_cases i with hi | ⟨i₁, z₁, hi⟩
      · rw [show x = 0 from hi]; exact ⟨le_rfl, by simpa using Surreal.omegaMap_pos _⟩
      · have hlt := Surreal.two_zpow_mul_omegaMap_lt_of_lt (z₁ + 1)
          (mk_moveLeft_lt_mk ((@PGame.toLeftMovesAdd g h).symm (Sum.inl i₁)))
        rw [surreal_mk_congr (@PGame.add_moveLeft_inl g h i₁), ihgL i₁] at hlt
        rw [show x = _ from hi, ← mul_assoc (2 : Surreal.{u}), two_mul_eq_zpow_add_one, mul_assoc]
        exact ⟨(mul_pos (two_zpow_pos z₁) (Surreal.omegaMap_pos _)).le, hlt⟩
    have hy : 0 ≤ y ∧ 2 * (a * y) < c := by
      rcases omegaGenPGame_moveLeft_cases i' with hi' | ⟨i'₁, z₂, hi'⟩
      · rw [show y = 0 from hi']; exact ⟨le_rfl, by simpa using Surreal.omegaMap_pos _⟩
      · have hlt := Surreal.two_zpow_mul_omegaMap_lt_of_lt (z₂ + 1)
          (mk_moveLeft_lt_mk ((@PGame.toLeftMovesAdd g h).symm (Sum.inr i'₁)))
        rw [surreal_mk_congr (@PGame.add_moveLeft_inr g h i'₁), ihhL i'₁] at hlt
        rw [show y = _ from hi', mul_left_comm (2 : Surreal.{u}) a, two_mul_eq_zpow_add_one,
          mul_left_comm a]
        exact ⟨(mul_pos (two_zpow_pos z₂) (Surreal.omegaMap_pos _)).le, hlt⟩
    exact surreal_add_sub_lt_of_two_mul hx.2.le hy.2 (mul_nonneg hx.1 hy.1)
  · rw [PGame.mul_moveLeft_inr]; refine lf_of_mk_lt_mk ?_
    rw [Surreal.mk_sub, Surreal.mk_add, Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul,
      mk_omegaGenPGame g, mk_omegaGenPGame h, mk_omegaGenPGame (g + h)]
    obtain ⟨j₁, z₁, hj⟩ := omegaGenPGame_moveRight_cases j
    obtain ⟨j'₁, z₂, hj'⟩ := omegaGenPGame_moveRight_cases j'; rw [hj, hj']
    have h2a := two_mul_lt_twoPow_mul_of_sub_zpow_lt z₁
      (Surreal.two_zpow_mul_omegaMap_lt_of_lt (1 - z₁) (mk_lt_mk_moveRight j₁))
    have h2b := two_mul_lt_twoPow_mul_of_sub_zpow_lt z₂
      (Surreal.two_zpow_mul_omegaMap_lt_of_lt (1 - z₂) (mk_lt_mk_moveRight j'₁))
    exact surreal_add_sub_lt_of_prod_lt (Surreal.omegaMap_pos _)
      (mul_pos (mul_pos (two_zpow_pos z₁) (Surreal.omegaMap_pos _)) (sub_pos.mpr h2b))
      (mul_pos (mul_pos (two_zpow_pos z₂) (Surreal.omegaMap_pos _)) (sub_pos.mpr h2a))

private theorem mul_omegaGenPGame_le_add_right (g h : PGame.{u})
    [PGame.IsNumeric g] [PGame.IsNumeric h]
    (ihgR : ∀ j : g.RightMoves, Surreal.omegaMap (Surreal.mk (g.moveRight j + h)) =
      Surreal.omegaMap (Surreal.mk (g.moveRight j)) * Surreal.omegaMap (Surreal.mk h))
    (ihhR : ∀ j' : h.RightMoves, Surreal.omegaMap (Surreal.mk (g + h.moveRight j')) =
      Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk (h.moveRight j')))
    (k : (omegaGenPGame.{u} (g + h)).RightMoves) :
    PGame.LF (omegaGenPGame.{u} g * omegaGenPGame.{u} h)
      ((omegaGenPGame.{u} (g + h)).moveRight k) := by
  obtain ⟨k', z, hk⟩ := omegaGenPGame_moveRight_cases k
  obtain ⟨j | j', rfl⟩ := (@PGame.toRightMovesAdd g h).symm.surjective k'
  · let kA : (omegaGenPGame.{u} g).RightMoves := (j, ⟨z⟩)
    let i'₀ : (omegaGenPGame.{u} h).LeftMoves := Sum.inl PUnit.unit
    refine pgame_moveRight_lf_of_mk_eq (PGame.toRightMovesMul.symm (Sum.inr (kA, i'₀))) ?_
    rw [surreal_mk_congr (PGame.mul_moveRight_inr kA i'₀), Surreal.mk_sub, Surreal.mk_add,
      Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul, mk_omegaGenPGame h, hk,
      surreal_mk_congr (@PGame.add_moveRight_inl g h j), ihgR j]
    change Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (g.moveRight j))) *
      Surreal.omegaMap (Surreal.mk h) + _ * Surreal.mk (0 : PGame.{u}) - _ * Surreal.mk 0 = _
    rw [Surreal.mk_zero, Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]; ring
  · let i₀ : (omegaGenPGame.{u} g).LeftMoves := Sum.inl PUnit.unit
    let kB : (omegaGenPGame.{u} h).RightMoves := (j', ⟨z⟩)
    refine pgame_moveRight_lf_of_mk_eq (PGame.toRightMovesMul.symm (Sum.inl (i₀, kB))) ?_
    rw [surreal_mk_congr (PGame.mul_moveRight_inl i₀ kB), Surreal.mk_sub, Surreal.mk_add,
      Surreal.mk_mul, Surreal.mk_mul, Surreal.mk_mul, mk_omegaGenPGame g, hk,
      surreal_mk_congr (@PGame.add_moveRight_inr g h j'), ihhR j']
    change Surreal.mk (0 : PGame.{u}) * _ + Surreal.omegaMap (Surreal.mk g) *
      Surreal.mk (twoPowPGame.{u} z * omegaOutPGame.{u} (Surreal.mk (h.moveRight j'))) -
      Surreal.mk (0 : PGame.{u}) * _ = _
    rw [Surreal.mk_zero, Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame]; ring

private theorem omegaMap_mk_add :
    ∀ (g h : PGame.{u}) [PGame.IsNumeric g] [PGame.IsNumeric h],
      Surreal.omegaMap (Surreal.mk (g + h)) =
        Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk h) := by
  have hmain : ∀ o₁ : Ordinal.{u}, ∀ g : PGame.{u}, [PGame.IsNumeric g] → g.birthday ≤ o₁ →
      ∀ o₂ : Ordinal.{u}, ∀ h : PGame.{u}, [PGame.IsNumeric h] → h.birthday ≤ o₂ →
        Surreal.omegaMap (Surreal.mk (g + h)) =
          Surreal.omegaMap (Surreal.mk g) * Surreal.omegaMap (Surreal.mk h) := by
    intro o₁; induction o₁ using WellFoundedLT.induction with | ind o₁ ih₁ =>
    intro g _ hg o₂; induction o₂ using WellFoundedLT.induction with | ind o₂ ih₂ =>
    intro h _ hh
    rw [← mk_omegaGenPGame (g + h), ← mk_omegaGenPGame g, ← mk_omegaGenPGame h, ← Surreal.mk_mul]
    have ihgL := fun i ↦ ih₁ _ ((@PGame.birthday_moveLeft_lt g i).trans_le hg) _ le_rfl
      h.birthday h le_rfl
    have ihgR := fun j ↦ ih₁ _ ((@PGame.birthday_moveRight_lt g j).trans_le hg) _ le_rfl
      h.birthday h le_rfl
    have ihhL := fun i' ↦ ih₂ _ ((@PGame.birthday_moveLeft_lt h i').trans_le hh) _ le_rfl
    have ihhR := fun j' ↦ ih₂ _ ((@PGame.birthday_moveRight_lt h j').trans_le hh) _ le_rfl
    exact mk_eq_of_pgame_equiv
      (PGame.le_of_forall_lf (omegaGenPGame_add_le_mul_left g h ihgL ihhL)
        (PGame.forall_rightMoves_mul.mpr
          ⟨omegaGenPGame_add_le_mul_right_inl g h ihhR,
           omegaGenPGame_add_le_mul_right_inr g h ihgR⟩))
      (PGame.le_of_forall_lf (mul_omegaGenPGame_le_add_left g h ihgL ihhL)
        (mul_omegaGenPGame_le_add_right g h ihgR ihhR))
  intro g h _ _; exact hmain g.birthday g le_rfl h.birthday h le_rfl

namespace Surreal

/-- Multiplicative homomorphism law `omegaMap (x + y) = omegaMap x * omegaMap y`. -/
@[simp, grind =]
theorem omegaMap_add (x y : Surreal.{u}) : omegaMap (x + y) = omegaMap x * omegaMap y := by
  induction x using Surreal.ind with
  | _ g => induction y using Surreal.ind with | _ h => rw [← mk_add]; exact omegaMap_mk_add g h

/-- Division law `omegaMap (x - y) = omegaMap x / omegaMap y`. -/
@[simp, grind =]
theorem omegaMap_sub (x y : Surreal.{u}) : omegaMap (x - y) = omegaMap x / omegaMap y := by
  rw [sub_eq_add_neg, omegaMap_add, omegaMap_neg, div_eq_mul_inv]

end Surreal

private theorem ordinal_toSurreal_add_le (β γ : Ordinal.{u}) :
    (β + γ).toSurreal ≤ β.toSurreal + γ.toSurreal := by
  refine WellFoundedLT.induction (motive := fun γ : Ordinal.{u} ↦ ∀ β : Ordinal.{u},
    (β + γ).toSurreal ≤ β.toSurreal + γ.toSurreal) γ (fun γ ih β ↦ ?_) β
  rw [Ordinal.toSurreal_def, Ordinal.toSurreal_def, Ordinal.toSurreal_def, ← Surreal.mk_add,
    Surreal.mk_le_mk]
  refine PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_)
    (PGame.forall_rightMoves_add.mpr ⟨isEmptyElim, isEmptyElim⟩)
  set η := (Ordinal.toLeftMovesToPGame (β + γ) i).1
  have hη : η < β + γ := (Ordinal.toLeftMovesToPGame (β + γ) i).2
  rw [surreal_mk_congr (@Ordinal.toPGame_moveLeft' (β + γ) i), ← Ordinal.toSurreal_def,
    Surreal.mk_add, ← Ordinal.toSurreal_def, ← Ordinal.toSurreal_def]
  rcases lt_or_ge η β with hlt | hle
  · exact (Ordinal.toSurreal_lt_iff.mpr hlt).trans_le (le_add_of_nonneg_right
      (by rw [← Ordinal.toSurreal_zero, Ordinal.toSurreal_le_iff]; simp))
  · have hsub : η - β < γ := Ordinal.sub_lt_of_lt_add hη
      (by_contra fun h0 ↦ hle.not_gt
        (by rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), add_zero] at hη; exact hη))
    have h1 := ih (η - β) hsub β; rw [Ordinal.add_sub_cancel_of_le hle] at h1
    exact h1.trans_lt (add_lt_add_right (Ordinal.toSurreal_lt_iff.mpr hsub) β.toSurreal)

private theorem ordinal_toSurreal_mul_nat_le (β : Ordinal.{u}) (n : ℕ) :
    (β * n).toSurreal ≤ β.toSurreal * (n : Surreal.{u}) := by
  induction n with
  | zero => simp [Ordinal.toSurreal_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one, Nat.cast_add, Nat.cast_one, mul_add_one]
    exact (ordinal_toSurreal_add_le (β * n) β).trans (add_le_add_left ih β.toSurreal)

private theorem ordinal_toSurreal_add_le_nadd (γ δ : Ordinal.{u}) :
    γ.toSurreal + δ.toSurreal ≤ (Ordinal.nadd γ δ).toSurreal := by
  refine WellFoundedLT.induction (motive := fun γ : Ordinal.{u} ↦ ∀ δ : Ordinal.{u},
    γ.toSurreal + δ.toSurreal ≤ (Ordinal.nadd γ δ).toSurreal) γ (fun γ ih₁ δ ↦ ?_) δ
  refine WellFoundedLT.induction (motive := fun δ : Ordinal.{u} ↦
    γ.toSurreal + δ.toSurreal ≤ (Ordinal.nadd γ δ).toSurreal) δ fun δ ih₂ ↦ ?_
  rw [Ordinal.toSurreal_def, Ordinal.toSurreal_def, Ordinal.toSurreal_def, ← Surreal.mk_add,
    Surreal.mk_le_mk]
  refine PGame.le_of_forall_lf (PGame.forall_leftMoves_add.mpr
    ⟨fun i ↦ (PGame.add_moveLeft_inl _ _) ▸ lf_of_mk_lt_mk ?_,
     fun j ↦ (PGame.add_moveLeft_inr _ _) ▸ lf_of_mk_lt_mk ?_⟩) isEmptyElim
  · rw [surreal_mk_congr (congrArg (· + δ.toPGame) (Ordinal.toPGame_moveLeft' i)),
      ← Ordinal.toSurreal_def, Surreal.mk_add, ← Ordinal.toSurreal_def, ← Ordinal.toSurreal_def]
    have hγ' := (Ordinal.toLeftMovesToPGame γ i).2
    exact (ih₁ _ hγ' δ).trans_lt
      (Ordinal.toSurreal_lt_iff.mpr ((Ordinal.nadd_lt_nadd_iff_right δ).mpr hγ'))
  · rw [surreal_mk_congr (congrArg (γ.toPGame + ·) (Ordinal.toPGame_moveLeft' j)),
      ← Ordinal.toSurreal_def, Surreal.mk_add, ← Ordinal.toSurreal_def, ← Ordinal.toSurreal_def]
    have hδ' := (Ordinal.toLeftMovesToPGame δ j).2
    exact (ih₂ _ hδ').trans_lt
      (Ordinal.toSurreal_lt_iff.mpr ((Ordinal.nadd_lt_nadd_iff_left γ).mpr hδ'))

private theorem omega0_opow_toSurreal_mul_nat_lt (α : Ordinal.{u}) (n : ℕ) :
    ((Ordinal.omega0 : Ordinal.{u}) ^ α).toSurreal * (n : Surreal.{u}) <
      ((Ordinal.omega0 : Ordinal.{u}) ^ (α + 1)).toSurreal := by
  have hex : ∃ a < (Ordinal.omega0 : Ordinal.{u}) ^ (α + 1),
      ((Ordinal.omega0 : Ordinal.{u}) ^ α).toSurreal * (n : Surreal.{u}) ≤ a.toSurreal := by
    induction n with
    | zero => exact ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos, by simp [Ordinal.toSurreal_zero]⟩
    | succ n ih =>
      obtain ⟨a, ha, hle⟩ := ih
      refine ⟨Ordinal.nadd a ((Ordinal.omega0 : Ordinal.{u}) ^ α),
        Ordinal.nadd_lt_omega0_opow ha ?_, ?_⟩
      · simpa using Ordinal.opow_mul_lt_opow
          (Ordinal.natCast_lt_omega0 1) (lt_add_of_pos_right α zero_lt_one)
      · rw [Nat.cast_succ, mul_add_one]
        exact (add_le_add_left hle _).trans (ordinal_toSurreal_add_le_nadd _ _)
  obtain ⟨a, ha, hle⟩ := hex; exact hle.trans_lt (Ordinal.toSurreal_lt_iff.mpr ha)

namespace Surreal

/-- On ordinals `o`, Conway's `omegaMap o.toSurreal` equals
`((Ordinal.omega0 : Ordinal.{u}) ^ o).toSurreal`. -/
theorem omegaMap_ordinal_toSurreal (o : Ordinal.{u}) :
    omegaMap o.toSurreal = ((Ordinal.omega0 : Ordinal.{u}) ^ o).toSurreal := by
  induction o using WellFoundedLT.induction with | ind o ih =>
  rcases eq_or_ne o 0 with rfl | ho
  · simp [Ordinal.toSurreal_zero, Ordinal.opow_zero, Ordinal.toSurreal_one]
  · let C := omegaGenPGame.{u} o.toPGame; let Y := ((Ordinal.omega0 : Ordinal.{u}) ^ o).toPGame
    have hC : Surreal.mk C = omegaMap o.toSurreal := mk_omegaGenPGame o.toPGame
    have hY : Surreal.mk Y = ((Ordinal.omega0 : Ordinal.{u}) ^ o).toSurreal :=
      (Ordinal.toSurreal_def _).symm
    have hle1 : C ≤ Y := by
      refine PGame.le_of_forall_lf (fun k ↦ lf_of_mk_lt_mk ?_) isEmptyElim; rw [hY]
      rcases omegaGenPGame_moveLeft_cases k with hk | ⟨i, z, hk⟩
      · rw [hk, ← Ordinal.toSurreal_zero, Ordinal.toSurreal_lt_iff]
        exact Ordinal.opow_pos o Ordinal.omega0_pos
      · rw [hk, surreal_mk_congr (@Ordinal.toPGame_moveLeft' o i)]
        have hα := (Ordinal.toLeftMovesToPGame o i).2
        rw [← Ordinal.toSurreal_def, ih _ hα, mul_comm]
        have hzn : (2 : Surreal.{u}) ^ z ≤ ((2 ^ z.natAbs : ℕ) : Surreal.{u}) := by
          simpa only [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
            (zpow_le_zpow_right₀ (by norm_num) (Int.le_natAbs (a := z)) :
              (2 : Surreal.{u}) ^ z ≤ (2 : Surreal.{u}) ^ (z.natAbs : ℤ))
        exact ((surreal_mul_le_mul_of_nonneg_left hzn
          (by rw [← Ordinal.toSurreal_zero, Ordinal.toSurreal_le_iff]; exact bot_le)).trans_lt
          (omega0_opow_toSurreal_mul_nat_lt _ (2 ^ z.natAbs))).trans_le
          (Ordinal.toSurreal_le_iff.mpr
            (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hα)))
    have hle2 : Y ≤ C := by
      refine PGame.le_of_forall_lf (fun i ↦ ?_) (fun k ↦ ?_)
      · rw [Ordinal.toPGame_moveLeft']
        obtain ⟨α, hα, n, hγ_lt⟩ := (Ordinal.lt_omega0_opow ho).mp
          (Ordinal.toLeftMovesToPGame ((Ordinal.omega0 : Ordinal.{u}) ^ o) i).2
        have hz : (n : Surreal.{u}) ≤ (2 : Surreal.{u}) ^ (n : ℤ) := by
          simpa [zpow_natCast] using (Nat.cast_le.mpr
            (Nat.lt_pow_self (by decide : 1 < 2)).le : (n : Surreal.{u}) ≤ _)
        let i₀ : o.toPGame.LeftMoves := (Ordinal.toLeftMovesToPGame o).symm ⟨α, hα⟩
        let k₀ : C.LeftMoves := Sum.inr (i₀, ⟨(n : ℤ)⟩)
        refine PGame.IsNumeric.lf_iff_lt.mpr (Surreal.mk_lt_mk.mp (lt_of_lt_of_le ?_
          (Surreal.mk_lt_mk.mpr (PGame.IsNumeric.moveLeft_lt C k₀)).le))
        change _ < Surreal.mk (twoPowPGame.{u} (n : ℤ) *
          omegaOutPGame.{u} (Surreal.mk (o.toPGame.moveLeft i₀)))
        rw [← Ordinal.toSurreal_def, Surreal.mk_mul, mk_twoPowPGame, mk_omegaOutPGame,
          surreal_mk_congr (@Ordinal.toPGame_moveLeft' o i₀), ← Ordinal.toSurreal_def,
          show (Ordinal.toLeftMovesToPGame o i₀).1 = α from
            congrArg Subtype.val ((Ordinal.toLeftMovesToPGame o).apply_symm_apply ⟨α, hα⟩),
          ih α hα, mul_comm]
        exact (Ordinal.toSurreal_lt_iff.mpr hγ_lt).trans_le
          ((ordinal_toSurreal_mul_nat_le ((Ordinal.omega0 : Ordinal.{u}) ^ α) n).trans
            (surreal_mul_le_mul_of_nonneg_left hz
              (by rw [← Ordinal.toSurreal_zero, Ordinal.toSurreal_le_iff]; simp)))
      · obtain ⟨j, _, _⟩ := omegaGenPGame_moveRight_cases k; exact isEmptyElim j
    rw [← hC, ← hY]; exact mk_eq_of_pgame_equiv hle1 hle2

/-- `Surreal.omegaMap 1 = (Ordinal.omega0 : Ordinal.{u}).toSurreal`. -/
@[simp, grind =]
theorem omegaMap_one : omegaMap (1 : Surreal.{u}) = (Ordinal.omega0 : Ordinal.{u}).toSurreal := by
  rw [← Ordinal.toSurreal_one, omegaMap_ordinal_toSurreal, Ordinal.opow_one]

private theorem two_ordinal_toSurreal : ((2 : Ordinal.{u})).toSurreal = (2 : Surreal.{u}) := by
  have hle : ((2 : Ordinal.{u})).toSurreal ≤ (2 : Surreal.{u}) := by
    have h := ordinal_toSurreal_add_le (1 : Ordinal.{u}) 1
    rwa [one_add_one_eq_two, Ordinal.toSurreal_one, one_add_one_eq_two] at h
  have h1lt2 : (1 : Surreal.{u}) < ((2 : Ordinal.{u})).toSurreal := by
    rw [← Ordinal.toSurreal_one, Ordinal.toSurreal_lt_iff]; exact one_lt_two
  have hge : (2 : Surreal.{u}) ≤ ((2 : Ordinal.{u})).toSurreal := by
    rw [← one_add_one_eq_two, ← mk_one, ← mk_add, Ordinal.toSurreal_def, mk_le_mk]
    refine PGame.le_of_forall_lf (PGame.forall_leftMoves_add.mpr
      ⟨fun i ↦ (PGame.add_moveLeft_inl _ _) ▸ lf_of_mk_lt_mk ?_,
       fun i ↦ (PGame.add_moveLeft_inr _ _) ▸ lf_of_mk_lt_mk ?_⟩) isEmptyElim <;>
    · obtain rfl : i = default := Unique.eq_default i
      rw [Surreal.mk_add, surreal_mk_congr (PGame.one_moveLeft default), Surreal.mk_zero,
        Surreal.mk_one, ← Ordinal.toSurreal_def]; simpa using h1lt2
  exact le_antisymm hle hge

/-- Unconditional `0`-axiom non-degenerate witness of the `ω`-power hierarchy
`1 < ω^1 < ω^2 < ω^(ω₀)` and Archimedean dominance `q * ω^1 < ω^2` for all `q : ℚ`. -/
theorem exists_omegaMap_tower_witness :
    (1 : Surreal.{u}) < omegaMap (1 : Surreal.{u}) ∧
      omegaMap (1 : Surreal.{u}) < omegaMap (2 : Surreal.{u}) ∧
      omegaMap (2 : Surreal.{u}) < omegaMap (omegaMap (1 : Surreal.{u})) ∧
      ∀ q : ℚ, (q : Surreal.{u}) * omegaMap (1 : Surreal.{u}) < omegaMap (2 : Surreal.{u}) := by
  have h01' : (1 : Surreal.{u}) < omegaMap (1 : Surreal.{u}) := by
    have h := @omegaMap_strictMono.{u} 0 1 zero_lt_one; rwa [omegaMap_zero] at h
  have h2o : (2 : Surreal.{u}) < omegaMap (1 : Surreal.{u}) := by
    rw [omegaMap_one, ← two_ordinal_toSurreal, Ordinal.toSurreal_lt_iff]
    exact Ordinal.natCast_lt_omega0 2
  exact ⟨h01', @omegaMap_strictMono.{u} 1 2 one_lt_two,
    @omegaMap_strictMono.{u} 2 (omegaMap 1) h2o, fun q ↦ rat_mul_omegaMap_lt_of_lt q one_lt_two⟩

end Surreal

end SetTheory
