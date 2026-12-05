module

public import PaperLib.SetTheory.Game.SurrealOmegaExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Gonshor Sign-Expansions of Omega-Powers and Ordered Exponential Fields

This module computes the Gonshor sign-expansions of Conway `ω`-powers `ω^(-o)` and `ω^o` for
arbitrary ordinals `o` (`SetTheory.SignSeq.plusMinusSeq`, `SetTheory.SignSeq.negOmegaSeq` of
length `1 + ω₀ * o`, `SetTheory.SignSeq.epsSeq` of length `1 + ω₀^o`, and
`Ordinal.toSurreal_toSignSeq_omega0_opow`), defines the typeclass `SetTheory.OrderedExpField` of
linearly ordered exponential-logarithmic fields together with its `@[simp, grind =]` API, and
provides both an unconditional `0`-axiom positive witness on the reals (`instOrderedExpFieldReal`)
and an unconditional `0`-axiom negative sharpness witness proving no ordered exponential structure
exists on the rationals (`isEmpty_orderedExpField_rat`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace SetTheory

/-! ### 1. Gonshor Sign-Expansions of `ω^(±o)` -/

private theorem two_zpow_pos (z : ℤ) : (0 : Surreal.{u}) < (2 : Surreal.{u}) ^ z :=
  zpow_pos (by norm_num) z

private theorem two_zpow_mul_two_zpow (a b : ℤ) :
    (2 : Surreal.{u}) ^ a * (2 : Surreal.{u}) ^ b = (2 : Surreal.{u}) ^ (a + b) :=
  (zpow_add₀ (by norm_num) a b).symm

private theorem surreal_mul_lt_mul_of_pos_left {a b c : Surreal.{u}} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

private theorem surreal_mul_le_mul_of_nonneg_right {a b c : Surreal.{u}} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by rw [← sub_nonneg, ← sub_mul]; exact mul_nonneg (sub_nonneg.mpr h) hc

private theorem two_mul_eq_zpow_add_one (z : ℤ) (x : Surreal.{u}) :
    (2 : Surreal.{u}) * ((2 : Surreal.{u}) ^ z * x) = (2 : Surreal.{u}) ^ (z + 1) * x := by
  rw [← mul_assoc]
  nth_rw 1 [show (2 : Surreal.{u}) = (2 : Surreal.{u}) ^ (1 : ℤ) from (zpow_one 2).symm]
  rw [two_zpow_mul_two_zpow, add_comm 1 z]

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

namespace SignSeq

/-- Sign-expansion `plusMinusSeq η` consisting of one `plus` followed by `η` `minus`es. -/
@[expose] noncomputable def plusMinusSeq (η : Ordinal.{u}) : SignSeq.{u} where
  len := 1 + η
  seq i := if i.toOrd.1 = 0 then Sign.plus else Sign.minus

@[simp, grind =] theorem len_plusMinusSeq (η : Ordinal.{u}) :
    (plusMinusSeq η).len = 1 + η := rfl

private theorem toOrd_mk_coe {o α : Ordinal.{u}} (h : α < o) :
    (Ordinal.ToType.mk ⟨α, h⟩).toOrd.1 = α :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, h⟩)

@[simp, grind =] theorem at_plusMinusSeq_zero (η : Ordinal.{u}) :
    (plusMinusSeq η).at 0 = some Sign.plus := by
  have h0 : (0 : Ordinal.{u}) < (plusMinusSeq η).len := zero_lt_one.trans_le le_self_add
  rw [at_of_lt h0]; change some (if (Ordinal.ToType.mk ⟨0, h0⟩).toOrd.1 = 0 then _ else _) = _
  rw [toOrd_mk_coe h0]; simp

@[simp, grind =] theorem at_plusMinusSeq_one_add (η α : Ordinal.{u}) (hα : α < η) :
    (plusMinusSeq η).at (1 + α) = some Sign.minus := by
  have h1 : 1 + α < (plusMinusSeq η).len := add_lt_add_of_le_of_lt le_rfl hα
  rw [at_of_lt h1]; change some (if (Ordinal.ToType.mk ⟨1 + α, h1⟩).toOrd.1 = 0 then _ else _) = _
  rw [toOrd_mk_coe h1]; simp [(zero_lt_one.trans_le le_self_add : (0 : Ordinal.{u}) < 1 + α).ne']

@[simp, grind =] theorem at_plusMinusSeq_of_le {η α : Ordinal.{u}} (h : 1 + η ≤ α) :
    (plusMinusSeq η).at α = none :=
  at_of_le (show (plusMinusSeq η).len ≤ α from h)

private theorem toSurreal_prefix_plusMinusSeq_zero (η : Ordinal.{u}) :
    ((plusMinusSeq η).prefix 0).toSurreal = 0 := by
  have hlen : ((plusMinusSeq η).prefix 0).len = 0 := len_prefix_of_le (by simp)
  have heq : (plusMinusSeq η).prefix 0 = toSurrealOrderIso.symm (0 : Surreal.{u}) :=
    ext_of_toOrd (by rw [hlen, ← Ordinal.toSurreal_zero,
      Surreal.birthday_toSurrealOrderIso_symm, Ordinal.birthday_toSurreal])
      fun α hα _ ↦ absurd (hlen ▸ hα) (not_lt.mpr (by simp))
  rw [heq, ← toSurrealOrderIso_apply, OrderIso.apply_symm_apply]

private theorem ordinal_lt_of_one_add_lt {α β : Ordinal.{u}} (h : 1 + α < 1 + β) : α < β :=
  by_contra fun hle ↦ (add_le_add_right (not_lt.mp hle) 1).not_gt h

private theorem prefix_plusMinusSeq_one_add (η α : Ordinal.{u}) (hα : α ≤ η) :
    (plusMinusSeq η).prefix (1 + α) = plusMinusSeq α := by
  refine ext_iff_at.mpr fun β ↦ ?_; rw [at_prefix]; split_ifs with hβ
  · rcases eq_or_ne β 0 with rfl | hβ0
    · rw [at_plusMinusSeq_zero, at_plusMinusSeq_zero]
    · have h1 : 1 ≤ β := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hβ0)
      have hsub : β - 1 < α :=
        ordinal_lt_of_one_add_lt (by rwa [Ordinal.add_sub_cancel_of_le h1])
      rw [← Ordinal.add_sub_cancel_of_le h1, at_plusMinusSeq_one_add η _ (hsub.trans_le hα),
        at_plusMinusSeq_one_add α _ hsub]
  · exact (at_plusMinusSeq_of_le (not_lt.mp hβ)).symm

private theorem plusMinusSeq_strictAnti :
    StrictAnti (plusMinusSeq : Ordinal.{u} → SignSeq.{u}) := by
  intro α β hαβ
  refine lt_iff.mpr ⟨1 + α, fun γ hγ ↦ ?_, ?_⟩
  · simpa [at_prefix, hγ] using congrArg (fun s : SignSeq.{u} ↦ s.at γ)
      (prefix_plusMinusSeq_one_add β α hαβ.le)
  · rw [at_plusMinusSeq_of_le le_rfl, at_plusMinusSeq_one_add β α hαβ]
    exact optLt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

private theorem plusMinusSeq_moveLeft_eq (η : Ordinal.{u})
    (i : (plusMinusSeq η).toPGame.LeftMoves) :
    Surreal.mk ((plusMinusSeq η).toPGame.moveLeft i) = 0 := by
  let i' := Equiv.cast (leftMoves_toPGame (plusMinusSeq η)) i
  have hm := PGame.moveLeft_of_eq_mk
    (toPGame_def (plusMinusSeq η)) (leftMoves_toPGame (plusMinusSeq η)) i
  have hi0 : i'.1.toOrd.1 = 0 := by_contra fun hne ↦ by
    have hseq : (plusMinusSeq η).seq i'.1 = Sign.minus := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hp : (plusMinusSeq η).seq i'.1 = Sign.plus := i'.2; rw [hseq] at hp; cases hp
  exact (surreal_mk_congr hm).trans
    (by rw [hi0, ← toSurreal_def, toSurreal_prefix_plusMinusSeq_zero])

private theorem plusMinusSeq_exists_moveLeft (η : Ordinal.{u}) :
    ∃ i : (plusMinusSeq η).toPGame.LeftMoves,
      Surreal.mk ((plusMinusSeq η).toPGame.moveLeft i) = 0 := by
  have h0 : (0 : Ordinal.{u}) < (plusMinusSeq η).len := zero_lt_one.trans_le le_self_add
  have hp : (plusMinusSeq η).seq (Ordinal.ToType.mk ⟨0, h0⟩) = Sign.plus := by
    change (if (Ordinal.ToType.mk ⟨0, h0⟩).toOrd.1 = 0 then _ else _) =
      _; rw [toOrd_mk_coe h0]; simp
  exact ⟨_, plusMinusSeq_moveLeft_eq η
    ((Equiv.cast (leftMoves_toPGame (plusMinusSeq η))).symm ⟨Ordinal.ToType.mk ⟨0, h0⟩, hp⟩)⟩

private theorem plusMinusSeq_moveRight_exists (η : Ordinal.{u})
    (j : (plusMinusSeq η).toPGame.RightMoves) :
    ∃ α < η, Surreal.mk ((plusMinusSeq η).toPGame.moveRight j) = (plusMinusSeq α).toSurreal := by
  let j' := Equiv.cast (rightMoves_toPGame (plusMinusSeq η)) j
  have hm := PGame.moveRight_of_eq_mk
    (toPGame_def (plusMinusSeq η)) (rightMoves_toPGame (plusMinusSeq η)) j
  have hne : j'.1.toOrd.1 ≠ 0 := fun h0 ↦ by
    have hseq : (plusMinusSeq η).seq j'.1 = Sign.plus := ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    have hm' : (plusMinusSeq η).seq j'.1 = Sign.minus := j'.2; rw [hseq] at hm'; cases hm'
  have h1 : 1 ≤ j'.1.toOrd.1 := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne)
  have hα : j'.1.toOrd.1 - 1 < η :=
    ordinal_lt_of_one_add_lt (by rw [Ordinal.add_sub_cancel_of_le h1]; exact j'.1.toOrd.2)
  refine ⟨j'.1.toOrd.1 - 1, hα, (surreal_mk_congr hm).trans ?_⟩
  have hpre : (plusMinusSeq η).prefix j'.1.toOrd.1 = plusMinusSeq (j'.1.toOrd.1 - 1) := by
    nth_rw 1 [← Ordinal.add_sub_cancel_of_le h1]; exact prefix_plusMinusSeq_one_add η _ hα.le
  rw [← toSurreal_def, hpre]

private theorem plusMinusSeq_exists_moveRight {η α : Ordinal.{u}} (hα : α < η) :
    ∃ j : (plusMinusSeq η).toPGame.RightMoves,
      Surreal.mk ((plusMinusSeq η).toPGame.moveRight j) = (plusMinusSeq α).toSurreal := by
  have h1 : 1 + α < (plusMinusSeq η).len := add_lt_add_of_le_of_lt le_rfl hα
  have hm_seq : (plusMinusSeq η).seq (Ordinal.ToType.mk ⟨1 + α, h1⟩) = Sign.minus := by
    change (if (Ordinal.ToType.mk ⟨1 + α, h1⟩).toOrd.1 = 0 then _ else _) = _
    rw [toOrd_mk_coe h1]; simp [(zero_lt_one.trans_le le_self_add : (0 : Ordinal.{u}) < 1 + α).ne']
  let x : {j : (plusMinusSeq η).len.ToType // (plusMinusSeq η).seq j = Sign.minus} :=
    ⟨Ordinal.ToType.mk ⟨1 + α, h1⟩, hm_seq⟩
  let j := (Equiv.cast (rightMoves_toPGame (plusMinusSeq η))).symm x
  refine ⟨j, (surreal_mk_congr (PGame.moveRight_of_eq_mk
    (toPGame_def (plusMinusSeq η)) (rightMoves_toPGame (plusMinusSeq η)) j)).trans ?_⟩
  rw [show (Equiv.cast (rightMoves_toPGame (plusMinusSeq η)) j).1.toOrd.1 = 1 + α from
    (Equiv.apply_symm_apply _ x).symm ▸ toOrd_mk_coe h1,
    prefix_plusMinusSeq_one_add η α hα.le, toSurreal_def]

end SignSeq

private noncomputable def halfPGame (Y : PGame.{u}) : PGame.{u} :=
  PGame.mk PUnit.{u + 1} PUnit.{u + 1} (fun _ ↦ 0) (fun _ ↦ Y)

private theorem halfPGame_spec (Y : PGame.{u}) [PGame.IsNumeric Y]
    (hY : (0 : Surreal.{u}) < Surreal.mk Y) :
    ∃ h : PGame.IsNumeric (halfPGame.{u} Y),
      (0 : Surreal.{u}) < @Surreal.mk (halfPGame.{u} Y) h := by
  have hnum : PGame.IsNumeric (halfPGame.{u} Y) := PGame.isNumeric_iff.mpr
    ⟨fun _ _ ↦ by change (0 : PGame.{u}) < Y; rwa [← Surreal.mk_lt_mk, Surreal.mk_zero],
     fun _ ↦ by change PGame.IsNumeric (0 : PGame.{u}); infer_instance,
     fun _ ↦ by change PGame.IsNumeric Y; infer_instance⟩
  refine ⟨hnum, ?_⟩; rw [← Surreal.mk_zero, @Surreal.mk_lt_mk _ _ _ hnum]
  exact @PGame.IsNumeric.moveLeft_lt (halfPGame.{u} Y) hnum
    (PUnit.unit : (halfPGame.{u} Y).LeftMoves)

private noncomputable def halfOmegaPGame (q : Ordinal.{u}) : ℕ → PGame.{u}
  | 0 => omegaPGame.{u} (SignSeq.neg q.toSignSeq)
  | n + 1 => halfPGame.{u} (halfOmegaPGame q n)

private theorem halfOmegaPGame_spec (q : Ordinal.{u}) :
    ∀ n : ℕ, ∃ h : PGame.IsNumeric (halfOmegaPGame.{u} q n),
      (0 : Surreal.{u}) < @Surreal.mk (halfOmegaPGame.{u} q n) h
  | 0 => ⟨instIsNumericOmegaPGame _, by
      change (0 : Surreal.{u}) < Surreal.mk (omegaPGame.{u} (SignSeq.neg q.toSignSeq))
      rw [mk_omegaPGame]; exact Surreal.omegaMap_pos _⟩
  | n + 1 => let ih := halfOmegaPGame_spec q n; @halfPGame_spec _ ih.1 ih.2

private noncomputable instance instIsNumericHalfOmegaPGame (q : Ordinal.{u}) (n : ℕ) :
    PGame.IsNumeric (halfOmegaPGame.{u} q n) := (halfOmegaPGame_spec q n).1

private theorem halfOmegaPGame_pos (q : Ordinal.{u}) (n : ℕ) :
    (0 : Surreal.{u}) < Surreal.mk (halfOmegaPGame.{u} q n) := (halfOmegaPGame_spec q n).2

private theorem halfOmegaPGame_step_add_self (X Y : PGame.{u})
    [PGame.IsNumeric X] [PGame.IsNumeric Y]
    (hX_pos : (0 : Surreal.{u}) < Surreal.mk X) (hXY : Surreal.mk X < Surreal.mk Y)
    (hXL : ∀ i : X.LeftMoves, Surreal.mk (X.moveLeft i) = 0)
    (hXR : ∀ j : X.RightMoves, X.moveRight j = Y) (j₀ : X.RightMoves)
    (hYL : ∀ i : Y.LeftMoves, Surreal.mk (Y.moveLeft i) < Surreal.mk X + Surreal.mk X)
    (hYR : ∀ j : Y.RightMoves, Surreal.mk Y + Surreal.mk X < Surreal.mk (Y.moveRight j)) :
    Surreal.mk X + Surreal.mk X = Surreal.mk Y := by
  have hle1 : Y ≤ X + X := PGame.le_of_forall_lf
    (fun i ↦ lf_of_mk_lt_mk (by rw [Surreal.mk_add]; exact hYL i))
    (PGame.forall_rightMoves_add.mpr
      ⟨fun j ↦ (PGame.add_moveRight_inl _ _) ▸ lf_of_mk_lt_mk
         (by rw [Surreal.mk_add, surreal_mk_congr (hXR j)]; exact lt_add_of_pos_right _ hX_pos),
       fun j ↦ (PGame.add_moveRight_inr _ _) ▸ lf_of_mk_lt_mk
         (by rw [Surreal.mk_add, surreal_mk_congr (hXR j)]; exact lt_add_of_pos_left _ hX_pos)⟩)
  have hle2 : X + X ≤ Y := PGame.le_of_forall_lf
    (PGame.forall_leftMoves_add.mpr
      ⟨fun i ↦ (PGame.add_moveLeft_inl _ _) ▸ lf_of_mk_lt_mk
         (by rw [Surreal.mk_add, hXL i, zero_add]; exact hXY),
       fun i ↦ (PGame.add_moveLeft_inr _ _) ▸ lf_of_mk_lt_mk
         (by rw [Surreal.mk_add, hXL i, add_zero]; exact hXY)⟩)
    fun j ↦ PGame.IsNumeric.lf_iff_lt.mpr ((PGame.IsNumeric.lt_moveRight (X + X)
      (PGame.toRightMovesAdd.symm (Sum.inl j₀))).trans (Surreal.mk_lt_mk.mp
      (by rw [surreal_mk_congr (@PGame.add_moveRight_inl X X j₀), Surreal.mk_add,
            surreal_mk_congr (hXR j₀)]; exact hYR j)))
  rw [← Surreal.mk_add]; exact mk_eq_of_pgame_equiv hle2 hle1

private theorem halfOmegaPGame_add_self (q : Ordinal.{u}) :
    ∀ n : ℕ, Surreal.mk (halfOmegaPGame.{u} q (n + 1)) +
        Surreal.mk (halfOmegaPGame.{u} q (n + 1)) = Surreal.mk (halfOmegaPGame.{u} q n)
  | 0 => by
    let Y := omegaPGame.{u} (SignSeq.neg q.toSignSeq); let X := halfPGame.{u} Y
    have hY_pos : (0 : Surreal.{u}) < Surreal.mk Y := by
      rw [mk_omegaPGame]; exact Surreal.omegaMap_pos _
    let _ := (halfPGame_spec Y hY_pos).1
    have hX_pos : (0 : Surreal.{u}) < Surreal.mk X := (halfPGame_spec Y hY_pos).2
    have hXY : Surreal.mk X < Surreal.mk Y :=
      Surreal.mk_lt_mk.mpr (PGame.IsNumeric.lt_moveRight X (PUnit.unit : X.RightMoves))
    refine halfOmegaPGame_step_add_self X Y hX_pos hXY (fun _ ↦ Surreal.mk_zero) (fun _ ↦ rfl)
      (PUnit.unit : X.RightMoves) (fun i ↦ ?_) (fun j ↦ ?_)
    · rcases omegaPGame_moveLeft_cases i with hi | ⟨α, hα, _, hp, _⟩
      · rw [hi]; exact add_pos hX_pos hX_pos
      · have hat := SignSeq.at_neg q.toSignSeq α; rw [SignSeq.at_of_lt hα, hp] at hat
        rw [SignSeq.at_of_lt (show α < q.toSignSeq.len from hα)] at hat; cases hat
    · obtain ⟨α, hα, z, hm, hj⟩ := omegaPGame_moveRight_cases j
      have hhat := SignSeq.at_neg q.toSignSeq α
      rw [SignSeq.at_of_lt hα, hm, SignSeq.at_of_lt (show α < q.toSignSeq.len from hα)] at hhat
      have hlt_seq : SignSeq.neg q.toSignSeq < SignSeq.neg (q.toSignSeq.prefix α) := by
        rw [← SignSeq.prefix_neg]
        exact SignSeq.lt_prefix_of_eq_minus hα hm
      have hlt_sur : (SignSeq.neg q.toSignSeq).toSurreal <
          (SignSeq.neg (q.toSignSeq.prefix α)).toSurreal :=
        SignSeq.strictMono_toSurreal hlt_seq
      have h2_mul : (2 : Surreal.{u}) * Surreal.mk Y <
          (2 : Surreal.{u}) ^ z *
            Surreal.mk (omegaPGame.{u} ((SignSeq.neg q.toSignSeq).prefix α)) := by
        have h1 := Surreal.two_zpow_mul_omegaMap_lt_of_lt (1 - z) hlt_sur
        rw [← mk_omegaPGame, ← mk_omegaPGame] at h1
        rw [← SignSeq.prefix_neg] at h1
        have hmul := surreal_mul_lt_mul_of_pos_left h1 (two_zpow_pos z)
        rwa [← mul_assoc, two_zpow_mul_two_zpow, add_sub_cancel, zpow_one] at hmul
      exact (add_lt_add_right hXY _).trans ((two_mul (Surreal.mk Y)).symm ▸ h2_mul.trans_eq hj.symm)
  | k + 1 => by
    let Z := halfOmegaPGame.{u} q k; let Y := halfPGame.{u} Z; let X := halfPGame.{u} Y
    let _ := (halfPGame_spec Z (halfOmegaPGame_pos q k)).1
    let _ := (halfPGame_spec Y (halfPGame_spec Z (halfOmegaPGame_pos q k)).2).1
    have hX_pos : (0 : Surreal.{u}) < Surreal.mk X :=
      (halfPGame_spec Y (halfPGame_spec Z (halfOmegaPGame_pos q k)).2).2
    have hXY : Surreal.mk X < Surreal.mk Y :=
      Surreal.mk_lt_mk.mpr (PGame.IsNumeric.lt_moveRight X (PUnit.unit : X.RightMoves))
    refine halfOmegaPGame_step_add_self X Y hX_pos hXY (fun _ ↦ Surreal.mk_zero) (fun _ ↦ rfl)
      (PUnit.unit : X.RightMoves) (fun _ ↦ add_pos hX_pos hX_pos) (fun j ↦ ?_)
    rw [surreal_mk_congr (show Y.moveRight j = Z from rfl)]
    exact add_comm (Surreal.mk Y) (Surreal.mk X) ▸
      (add_lt_add_right hXY (Surreal.mk Y)).trans_eq (halfOmegaPGame_add_self q k)

private theorem mk_halfOmegaPGame (q : Ordinal.{u}) (n : ℕ) :
    Surreal.mk (halfOmegaPGame.{u} q n) =
      (2 : Surreal.{u}) ^ (-(n : ℤ)) * Surreal.omegaMap (-q.toSurreal) := by
  induction n with
  | zero =>
    change Surreal.mk (omegaPGame.{u} (SignSeq.neg q.toSignSeq)) = _
    rw [mk_omegaPGame, SignSeq.toSurreal_neg, Ordinal.toSurreal_toSignSeq,
      Nat.cast_zero, neg_zero, zpow_zero, one_mul]
  | succ n ih =>
    have h2 : (2 : Surreal.{u}) * Surreal.mk (halfOmegaPGame.{u} q (n + 1)) =
        (2 : Surreal.{u}) * ((2 : Surreal.{u}) ^ (-(n + 1 : ℤ)) *
          Surreal.omegaMap (-q.toSurreal)) := by
      rw [two_mul, halfOmegaPGame_add_self, ih, two_mul_eq_zpow_add_one]; congr 2; omega
    have hinv := congrArg ((2 : Surreal.{u})⁻¹ * ·) h2
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul, one_mul] at hinv

private theorem toSurreal_plusMinusSeq_aux :
    ∀ η : Ordinal.{u}, ∀ q : Ordinal.{u}, ∀ n : ℕ, η = Ordinal.omega0 * q + n →
      (SignSeq.plusMinusSeq η).toSurreal =
        (2 : Surreal.{u}) ^ (-(n : ℤ)) * Surreal.omegaMap (-q.toSurreal) := by
  intro η; induction η using WellFoundedLT.induction with | ind η ih =>
  intro q n hη; rw [← mk_halfOmegaPGame q n, SignSeq.toSurreal_def]
  let P := (SignSeq.plusMinusSeq η).toPGame
  rcases eq_or_ne n 0 with rfl | hn_pos
  · have hη_mul : Ordinal.omega0 * q = η := by simpa using hη.symm
    refine mk_eq_of_pgame_equiv ?_ ?_
    · refine PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_) (fun j ↦ ?_)
      · rw [SignSeq.plusMinusSeq_moveLeft_eq η i]
        exact halfOmegaPGame_pos q 0
      · obtain ⟨α, hα, z, _, hj⟩ := omegaPGame_moveRight_cases j
        have hβ : α < q := by have h1 : α < q.toSignSeq.len := hα; rwa [Ordinal.len_toSignSeq] at h1
        have hαm_lt : Ordinal.omega0 * α + z.natAbs < η := by
          rw [← hη_mul]
          exact ((add_lt_add_of_le_of_lt le_rfl (Ordinal.natCast_lt_omega0 z.natAbs)).trans_eq
            (mul_add_one Ordinal.omega0 α).symm).trans_le
            (mul_le_mul_right (Order.succ_le_of_lt hβ) Ordinal.omega0)
        obtain ⟨jP, hjP⟩ := SignSeq.plusMinusSeq_exists_moveRight hαm_lt
        have hle_move : Surreal.mk (P.moveRight jP) ≤
            (2 : Surreal.{u}) ^ z * Surreal.mk (omegaPGame.{u} ((SignSeq.neg q.toSignSeq).prefix α))
              := by
          rw [hjP, ih _ hαm_lt α z.natAbs rfl, mk_omegaPGame, SignSeq.prefix_neg,
            Ordinal.prefix_toSignSeq hβ.le, SignSeq.toSurreal_neg, Ordinal.toSurreal_toSignSeq]
          exact surreal_mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ (by norm_num) (by omega)) (Surreal.omegaMap_pos _).le
        exact PGame.IsNumeric.lf_iff_lt.mpr
          ((PGame.IsNumeric.lt_moveRight P jP).trans_le (Surreal.mk_le_mk.mp (hj ▸ hle_move)))
    · refine PGame.le_of_forall_lf (fun i ↦ ?_) (fun j ↦ ?_)
      · rcases omegaPGame_moveLeft_cases i with hi | ⟨α, hα, _, hp, _⟩
        · obtain ⟨i₀, hi₀⟩ := SignSeq.plusMinusSeq_exists_moveLeft η
          exact lf_of_mk_lt_mk (hi ▸ hi₀ ▸ mk_moveLeft_lt_mk i₀)
        · have hat := SignSeq.at_neg q.toSignSeq α; rw [SignSeq.at_of_lt hα, hp] at hat
          rw [SignSeq.at_of_lt (show α < q.toSignSeq.len from hα)] at hat; cases hat
      · obtain ⟨α, hα, hj⟩ := SignSeq.plusMinusSeq_moveRight_exists η j
        obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_pos.ne')
        set q' := α / Ordinal.omega0
        have hα_eq : α = Ordinal.omega0 * q' + m := by rw [← hm, Ordinal.div_add_mod]
        have hq' : q' < q := by_contra fun hle ↦
          ((le_self_add.trans' (mul_le_mul_right (not_lt.mp hle) _)).trans_eq
            hα_eq.symm |>.trans_lt (hη_mul ▸ hα)).false
        have hq'len : q' < (SignSeq.neg q.toSignSeq).len := by
          rw [SignSeq.len_neg, Ordinal.len_toSignSeq]; exact hq'
        have hm_neg : (SignSeq.neg q.toSignSeq).seq (Ordinal.ToType.mk ⟨q', hq'len⟩) =
            Sign.minus := by
          have hat := SignSeq.at_neg q.toSignSeq q'
          rw [SignSeq.at_of_lt hq'len, SignSeq.at_of_lt (show q' < q.toSignSeq.len from hq')] at hat
          exact Option.some.inj hat
        obtain ⟨jH, hjH⟩ := omegaPGame_moveRight_of_minus hq'len hm_neg (-(m : ℤ))
        refine lf_of_mk_lt_mk ((mk_lt_mk_moveRight jH).trans_eq ?_)
        rw [hjH, hj, ih α hα q' m hα_eq, mk_omegaPGame, SignSeq.prefix_neg,
          Ordinal.prefix_toSignSeq hq'.le, SignSeq.toSurreal_neg, Ordinal.toSurreal_toSignSeq]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos
    have hpred_lt : Ordinal.omega0 * q + k < η := by
      rw [hη, Nat.cast_succ, ← add_assoc]; exact Order.lt_succ _
    have hpred_eq : (SignSeq.plusMinusSeq (Ordinal.omega0 * q + k)).toSurreal =
        Surreal.mk (halfOmegaPGame.{u} q k) := by rw [ih _ hpred_lt q k rfl, mk_halfOmegaPGame]
    let Q := halfPGame.{u} (halfOmegaPGame.{u} q k)
    let _ := (halfPGame_spec (halfOmegaPGame.{u} q k) (halfOmegaPGame_pos q k)).1
    refine mk_eq_of_pgame_equiv ?_ ?_
    · refine PGame.le_of_forall_lf (fun i ↦ lf_of_mk_lt_mk ?_) (fun _ ↦ ?_)
      · rw [SignSeq.plusMinusSeq_moveLeft_eq η i]
        exact (halfPGame_spec _ (halfOmegaPGame_pos q k)).2
      · obtain ⟨jP, hjP⟩ := SignSeq.plusMinusSeq_exists_moveRight hpred_lt
        exact lf_of_mk_lt_mk ((mk_lt_mk_moveRight jP).trans_eq (hjP.trans hpred_eq))
    · refine PGame.le_of_forall_lf (fun _ ↦ ?_) (fun j ↦ ?_)
      · obtain ⟨i₀, hi₀⟩ := SignSeq.plusMinusSeq_exists_moveLeft η
        exact lf_of_mk_lt_mk
          (by change (0 : Surreal.{u}) < _; rw [← hi₀]; exact mk_moveLeft_lt_mk i₀)
      · obtain ⟨α, hα, hj⟩ := SignSeq.plusMinusSeq_moveRight_exists η j
        have hα_le : α ≤ Ordinal.omega0 * q + k := by
          rw [hη, Nat.cast_succ, ← add_assoc] at hα; exact Order.lt_succ_iff.mp hα
        have hleR_pg : halfOmegaPGame.{u} q k ≤ P.moveRight j :=
          (@Surreal.mk_le_mk _ _ (instIsNumericHalfOmegaPGame q k) _).mp (hpred_eq ▸
            (hj : Surreal.mk (P.moveRight j) = (SignSeq.plusMinusSeq α).toSurreal) ▸
            SignSeq.strictMono_toSurreal.monotone
              (SignSeq.plusMinusSeq_strictAnti.antitone hα_le))
        exact PGame.IsNumeric.lf_iff_lt.mpr
          ((PGame.IsNumeric.lt_moveRight Q (PUnit.unit : Q.RightMoves)).trans_le hleR_pg)

namespace SignSeq

/-- Evaluation of `plusMinusSeq (Ordinal.omega0 * q + n)` for any ordinal `q` and `n : ℕ`. -/
theorem toSurreal_plusMinusSeq (q : Ordinal.{u}) (n : ℕ) :
    (plusMinusSeq (Ordinal.omega0 * q + n)).toSurreal =
      (2 : Surreal.{u}) ^ (-(n : ℤ)) * Surreal.omegaMap (-q.toSurreal) :=
  toSurreal_plusMinusSeq_aux _ q n rfl

/-- Gonshor sign-expansion `epsSeq o` consisting of one `plus` followed by
`(Ordinal.omega0 : Ordinal.{u}) ^ o` `minus`es. Note that for `o = 0`, `epsSeq 0` has length `2`
and evaluates to `Surreal.half = 1 / 2`, whereas for `o = 1 + α` (`o ≥ 1`), `epsSeq (1 + α)`
evaluates to `Surreal.omegaMap (-((Ordinal.omega0 : Ordinal.{u}) ^ α).toSurreal)`. -/
@[expose] noncomputable def epsSeq (o : Ordinal.{u}) : SignSeq.{u} :=
  plusMinusSeq ((Ordinal.omega0 : Ordinal.{u}) ^ o)

@[simp, grind =] theorem len_epsSeq (o : Ordinal.{u}) :
    (epsSeq o).len = 1 + (Ordinal.omega0 : Ordinal.{u}) ^ o := rfl

@[simp, grind =] theorem at_epsSeq_zero (o : Ordinal.{u}) :
    (epsSeq o).at 0 = some Sign.plus := at_plusMinusSeq_zero _

@[simp, grind =] theorem at_epsSeq_one_add (o α : Ordinal.{u})
    (hα : α < (Ordinal.omega0 : Ordinal.{u}) ^ o) :
    (epsSeq o).at (1 + α) = some Sign.minus := at_plusMinusSeq_one_add _ α hα

@[simp, grind =] theorem at_epsSeq_of_le {o α : Ordinal.{u}}
    (h : 1 + (Ordinal.omega0 : Ordinal.{u}) ^ o ≤ α) :
    (epsSeq o).at α = none := at_plusMinusSeq_of_le h

/-- At `o = 0`, `epsSeq 0` has length `1 + ω₀^0 = 2` (`+-`) and evaluates to `Surreal.half`. -/
theorem toSurreal_epsSeq_zero : (epsSeq (0 : Ordinal.{u})).toSurreal = Surreal.half := by
  rw [epsSeq, toSurreal_plusMinusSeq_aux _ 0 1 (by simp), Ordinal.toSurreal_zero, neg_zero,
    Surreal.omegaMap_zero, mul_one, Nat.cast_one, zpow_neg_one, ← Surreal.half_eq_two_inv]

/-- At `o = 0`, `(epsSeq 0).toSurreal ≠ Surreal.omegaMap (-(0 : Ordinal.{u}).toSurreal)`. -/
theorem toSurreal_epsSeq_zero_ne :
    (epsSeq (0 : Ordinal.{u})).toSurreal ≠ Surreal.omegaMap (-(0 : Ordinal.{u}).toSurreal) := by
  rw [toSurreal_epsSeq_zero, Ordinal.toSurreal_zero, neg_zero, Surreal.omegaMap_zero]
  exact Surreal.half_lt_one.ne

/-- At `o = 1`, `(epsSeq 1).toSurreal = Surreal.omegaMap (-(1 : Ordinal.{u}).toSurreal)`. -/
theorem toSurreal_epsSeq_one :
    (epsSeq (1 : Ordinal.{u})).toSurreal = Surreal.omegaMap (-(1 : Ordinal.{u}).toSurreal) := by
  rw [epsSeq, toSurreal_plusMinusSeq_aux _ 1 0 (by simp)]; simp [Ordinal.toSurreal_one]

/-- For every ordinal `o`, `(epsSeq (1 + o)).toSurreal` equals
`Surreal.omegaMap (-((Ordinal.omega0 : Ordinal.{u}) ^ o).toSurreal)`. -/
theorem toSurreal_epsSeq_one_add (o : Ordinal.{u}) :
    (epsSeq (1 + o)).toSurreal =
      Surreal.omegaMap (-((Ordinal.omega0 : Ordinal.{u}) ^ o).toSurreal) := by
  rw [epsSeq, toSurreal_plusMinusSeq_aux _ ((Ordinal.omega0 : Ordinal.{u}) ^ o) 0
    (by rw [Ordinal.opow_add, Ordinal.opow_one, Nat.cast_zero, add_zero])]; simp

/-- For every positive ordinal `o`, `(epsSeq o).toSurreal` equals
`Surreal.omegaMap (-((Ordinal.omega0 : Ordinal.{u}) ^ (o - 1)).toSurreal)`. -/
theorem toSurreal_epsSeq_of_pos {o : Ordinal.{u}} (ho : 0 < o) :
    (epsSeq o).toSurreal =
      Surreal.omegaMap (-((Ordinal.omega0 : Ordinal.{u}) ^ (o - 1)).toSurreal) := by
  have h := toSurreal_epsSeq_one_add (o - 1)
  rwa [Ordinal.add_sub_cancel_of_le (by simpa using Order.succ_le_of_lt ho : 1 ≤ o)] at h

/-- Gonshor sign-expansion `negOmegaSeq o` of `ω^(-o)` for any ordinal `o`, consisting of one `plus`
followed by `Ordinal.omega0 * o` `minus`es. -/
@[expose] noncomputable def negOmegaSeq (o : Ordinal.{u}) : SignSeq.{u} :=
  plusMinusSeq (Ordinal.omega0 * o)

@[simp, grind =] theorem len_negOmegaSeq (o : Ordinal.{u}) :
    (negOmegaSeq o).len = 1 + Ordinal.omega0 * o := rfl

@[simp, grind =] theorem at_negOmegaSeq_zero (o : Ordinal.{u}) :
    (negOmegaSeq o).at 0 = some Sign.plus := at_plusMinusSeq_zero _

@[simp, grind =] theorem at_negOmegaSeq_one_add (o α : Ordinal.{u})
    (hα : α < Ordinal.omega0 * o) :
    (negOmegaSeq o).at (1 + α) = some Sign.minus := at_plusMinusSeq_one_add _ α hα

@[simp, grind =] theorem at_negOmegaSeq_of_le {o α : Ordinal.{u}}
    (h : 1 + Ordinal.omega0 * o ≤ α) :
    (negOmegaSeq o).at α = none := at_plusMinusSeq_of_le h

/-- For every ordinal `o`, `(negOmegaSeq o).toSurreal = Surreal.omegaMap (-o.toSurreal)`. -/
theorem toSurreal_negOmegaSeq (o : Ordinal.{u}) :
    (negOmegaSeq o).toSurreal = Surreal.omegaMap (-o.toSurreal) := by
  rw [negOmegaSeq, toSurreal_plusMinusSeq_aux _ o 0 (by simp)]; simp

end SignSeq

end SetTheory

namespace Ordinal

/-- The canonical ordinal sign-expansion of `(Ordinal.omega0 : Ordinal.{u}) ^ o` evaluates to
`SetTheory.Surreal.omegaMap o.toSurreal`. -/
theorem toSurreal_toSignSeq_omega0_opow (o : Ordinal.{u}) :
    ((Ordinal.omega0 : Ordinal.{u}) ^ o).toSignSeq.toSurreal =
      SetTheory.Surreal.omegaMap o.toSurreal := by
  rw [Ordinal.toSurreal_toSignSeq, SetTheory.Surreal.omegaMap_ordinal_toSurreal]

end Ordinal

namespace SetTheory

/-! ### 2. Ordered Exponential Fields (`OrderedExpField`) and Sharpness Witnesses -/

/-- A linearly ordered field equipped with an exponential-logarithmic pair `(exp, log)`
satisfying `exp 0 = 1`, `exp (x + y) = exp x * exp y`, strict monotonicity of `exp`, mutual
inverse laws `log (exp x) = x` and `exp (log x) = x` (`0 < x`), and `1 + x ≤ exp x`. -/
class OrderedExpField (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  /-- The exponential map on `K`. -/
  exp : K → K
  /-- The natural logarithm on `K`. -/
  log : K → K
  /-- `exp 0 = 1`. -/
  exp_zero : exp 0 = 1
  /-- Additive-to-multiplicative law `exp (x + y) = exp x * exp y`. -/
  exp_add : ∀ x y : K, exp (x + y) = exp x * exp y
  /-- Strict monotonicity of `exp`. -/
  exp_strictMono : StrictMono exp
  /-- `log (exp x) = x` for all `x : K`. -/
  log_exp : ∀ x : K, log (exp x) = x
  /-- `exp (log x) = x` for all `0 < x`. -/
  exp_log : ∀ {x : K}, 0 < x → exp (log x) = x
  /-- Convexity lower bound `1 + x ≤ exp x`. -/
  one_add_le_exp : ∀ x : K, 1 + x ≤ exp x

namespace OrderedExpField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderedExpField K]

attribute [simp, grind =] exp_zero log_exp

/-- `exp x` is strictly positive for all `x : K`. -/
theorem exp_pos (x : K) : 0 < exp x := by
  rcases le_total 0 x with hx | hx
  · exact (zero_lt_one.trans_le (le_add_of_nonneg_right hx)).trans_le (one_add_le_exp x)
  · have hpos : 0 < exp (-x) :=
      (zero_lt_one.trans_le (le_add_of_nonneg_right (neg_nonneg.mpr hx))).trans_le
        (one_add_le_exp (-x))
    exact by_contra fun hle ↦ (zero_lt_one' K).not_ge
      ((by rw [← exp_add, add_neg_cancel, exp_zero] : exp x * exp (-x) = 1) ▸
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hpos.le)

/-- `exp x` is nonzero for all `x : K`. -/
theorem exp_ne_zero (x : K) : exp x ≠ 0 := (exp_pos x).ne'

/-- `exp (-x) = (exp x)⁻¹`. -/
@[simp, grind =] theorem exp_neg (x : K) : exp (-x) = (exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← exp_add, add_neg_cancel, exp_zero])

/-- `exp (x - y) = exp x / exp y`. -/
@[simp, grind =] theorem exp_sub (x y : K) : exp (x - y) = exp x / exp y := by
  rw [sub_eq_add_neg, exp_add, exp_neg, div_eq_mul_inv]

/-- `exp (n • x) = exp x ^ n`. -/
theorem exp_nsmul (n : ℕ) (x : K) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, exp_add, ih, pow_succ]

/-- `exp ((n : K) * x) = exp x ^ n`. -/
theorem exp_natCast_mul (n : ℕ) (x : K) : exp ((n : K) * x) = exp x ^ n := by
  simpa [nsmul_eq_mul] using exp_nsmul n x

@[simp, grind =] theorem exp_lt_exp_iff {x y : K} : exp x < exp y ↔ x < y :=
  exp_strictMono.lt_iff_lt

@[simp, grind =] theorem exp_le_exp_iff {x y : K} : exp x ≤ exp y ↔ x ≤ y :=
  exp_strictMono.le_iff_le

@[simp, grind =] theorem exp_inj {x y : K} : exp x = exp y ↔ x = y :=
  exp_strictMono.injective.eq_iff

/-- `log 1 = 0`. -/
@[simp, grind =] theorem log_one : log (1 : K) = 0 := by rw [← exp_zero, log_exp]

/-- `log (x * y) = log x + log y` for positive `x, y : K`. -/
theorem log_mul {x y : K} (hx : 0 < x) (hy : 0 < y) : log (x * y) = log x + log y :=
  exp_strictMono.injective (by rw [exp_log (mul_pos hx hy), exp_add, exp_log hx, exp_log hy])

/-- `log x⁻¹ = -log x` for positive `x : K`. -/
theorem log_inv {x : K} (hx : 0 < x) : log x⁻¹ = -log x :=
  exp_strictMono.injective (by rw [exp_log (inv_pos.mpr hx), exp_neg, exp_log hx])

/-- `log (x / y) = log x - log y` for positive `x, y : K`. -/
theorem log_div {x y : K} (hx : 0 < x) (hy : 0 < y) : log (x / y) = log x - log y := by
  rw [div_eq_mul_inv, log_mul hx (inv_pos.mpr hy), log_inv hy, sub_eq_add_neg]

/-- `log` is strictly monotone on `{x : K | 0 < x}`. -/
theorem log_strictMonoOn : StrictMonoOn (log : K → K) (Set.Ioi 0) :=
  fun _ hx _ hy hxy ↦ by_contra fun hle ↦ by
    have hexp := exp_strictMono.monotone (not_lt.mp hle)
    rw [exp_log hy, exp_log hx] at hexp; exact hxy.not_ge hexp

theorem log_lt_log_iff {x y : K} (hx : 0 < x) (hy : 0 < y) : log x < log y ↔ x < y :=
  ⟨fun h ↦ by have h' := exp_strictMono h; rwa [exp_log hx, exp_log hy] at h',
   fun h ↦ log_strictMonoOn hx hy h⟩

theorem log_le_log_iff {x y : K} (hx : 0 < x) (hy : 0 < y) : log x ≤ log y ↔ x ≤ y :=
  ⟨fun h ↦ by have h' := exp_strictMono.monotone h; rwa [exp_log hx, exp_log hy] at h',
   fun h ↦ log_strictMonoOn.monotoneOn hx hy h⟩

/-- Every infinite element `x` (exceeding all natural numbers) satisfies `x ^ k < exp x` for all
`k : ℕ`. -/
theorem pow_lt_exp_of_infinite {x : K} (hx : ∀ n : ℕ, (n : K) < x) (k : ℕ) : x ^ k < exp x := by
  have hx0 : 0 < x := by simpa using hx 0
  have hk_pos : (0 : K) < ((k + 1 : ℕ) : K) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let y := x / ((k + 1 : ℕ) : K)
  have hpow1 : y ^ (k + 1) < (1 + y) ^ (k + 1) :=
    pow_lt_pow_left₀ (lt_one_add y) (div_pos hx0 hk_pos).le (Nat.succ_ne_zero k)
  have hpow2 : (1 + y) ^ (k + 1) ≤ (exp y) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (one_add_le_exp y) (k + 1)
  have hexp_pow : (exp y) ^ (k + 1) = exp x := by
    rw [← exp_natCast_mul (k + 1) y, mul_div_cancel₀ x hk_pos.ne']
  have hdiv_gt : 1 < x / (((k + 1) ^ (k + 1) : ℕ) : K) :=
    (one_lt_div (Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos k)))).mpr
      (hx ((k + 1) ^ (k + 1)))
  have hxk_lt : x ^ k < y ^ (k + 1) := by
    rw [show y ^ (k + 1) = x ^ k * (x / (((k + 1) ^ (k + 1) : ℕ) : K)) by
      dsimp [y]; rw [div_pow, pow_succ x k, mul_div_assoc]; congr 2; push_cast; rfl]
    exact lt_mul_of_one_lt_right (pow_pos hx0 k) hdiv_gt
  exact hxk_lt.trans_le (hpow1.le.trans (hpow2.trans_eq hexp_pow))

end OrderedExpField

/-- The real numbers `ℝ` form an `OrderedExpField` under `Real.exp` and `Real.log`. -/
noncomputable instance instOrderedExpFieldReal : OrderedExpField ℝ where
  exp := Real.exp
  log := Real.log
  exp_zero := Real.exp_zero
  exp_add := Real.exp_add
  exp_strictMono := Real.exp_strictMono
  log_exp := Real.log_exp
  exp_log := fun hx ↦ Real.exp_log hx
  one_add_le_exp := fun x ↦ by rw [add_comm]; exact Real.add_one_le_exp x

private theorem rat_one_lt_num_natAbs {r : ℚ} (hr : 1 < r) : 2 ≤ r.num.natAbs := by
  have hnum_gt : (r.den : ℤ) < r.num := by
    have h1 := mul_lt_mul_of_pos_right (sub_pos.mpr hr)
      (Nat.cast_pos.mpr r.pos : (0 : ℚ) < r.den)
    rw [zero_mul, sub_mul, one_mul] at h1
    have hmul : r * (r.den : ℚ) = (r.num : ℚ) := by
      nth_rw 1 [← Rat.num_div_den r]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)
    rw [hmul, ← Int.cast_natCast r.den, ← Int.cast_sub] at h1
    exact sub_pos.mp ((Int.cast_pos (R := ℚ)).mp h1)
  have hden_ge : 1 ≤ r.den := r.pos
  omega

/-- Negative sharpness witness: the rational numbers `ℚ` admit no `OrderedExpField` structure. -/
theorem isEmpty_orderedExpField_rat : IsEmpty (OrderedExpField ℚ) := by
  refine ⟨fun E ↦ ?_⟩
  let a : ℚ := E.exp 1
  have ha2 : 2 ≤ a := by simpa [a, one_add_one_eq_two] using E.one_add_le_exp 1
  let p : ℕ := a.num.natAbs
  have hp2 : 2 ≤ p := rat_one_lt_num_natAbs (lt_of_lt_of_le (by norm_num) ha2)
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (by omega)
  let r : ℚ := E.exp (1 / (p : ℚ))
  have hr_gt : 1 < r := by
    simpa [r, E.exp_zero] using E.exp_strictMono (one_div_pos.mpr hp_pos)
  have hrp : r ^ p = a := by
    dsimp [r, a]
    rw [← E.exp_natCast_mul, mul_one_div_cancel hp_pos.ne']
  have hr2 : 2 ≤ r.num.natAbs := rat_one_lt_num_natAbs hr_gt
  have hnum_eq : r.num.natAbs ^ p = p := by
    rw [← Int.natAbs_pow, ← Rat.num_pow, hrp]
  have hp_lt : p < r.num.natAbs ^ p :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr2 p)
  exact hp_lt.ne hnum_eq.symm

end SetTheory
