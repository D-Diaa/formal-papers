/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Dispersed Dyck Paths and Central Binomial Generating Series

Combinatorial theory of dispersed Dyck paths and meanders (Motzkin paths whose level steps occur
exclusively at height `0`), their right-endpoint recursive decompositions and Pascal-triangle
enumeration, together with formal generating-series identities for central binomial coefficients,
the inverse three-halves binomial series, and dispersed Dyck paths.

## Main declarations

- `Combinatorics.MotzkinPath.IsDispersedDyck`, `Combinatorics.MotzkinPath.isDispersedDyck_iff`,
  `Combinatorics.MotzkinPath.instDecidableIsDispersedDyck`,
  `Combinatorics.MotzkinPath.isDispersedDyck_nil`, `Combinatorics.MotzkinPath.isDispersedDyck_cons`,
  `Combinatorics.MotzkinPath.isDispersedDyck_snoc`,
  `Combinatorics.MotzkinPath.isDispersedDyck_of_isDyck`,
  `Combinatorics.MotzkinPath.isDispersedDyck_reverse_iff`: dispersed Dyck predicate on
  `MotzkinPath` and its structural and reversal API.
- `Combinatorics.DispersedDyckMeander`, `Combinatorics.DispersedDyckPath`,
  `Combinatorics.DispersedDyckPath.reverseEquiv`,
  `Combinatorics.DispersedDyckMeander.equivSuccRightZero`,
  `Combinatorics.DispersedDyckMeander.equivSuccRightSucc`: dispersed Dyck meanders and paths,
  reversal equivalence, and right-endpoint recursive bijections.
- `Combinatorics.card_dispersedDyckMeander`, `Combinatorics.card_dispersedDyckPath`: exact
  Pascal-triangle enumeration `n.choose ((n - l) / 2)` (for `l ≤ n`) and `n.choose (n / 2)`.
- `PowerSeries.centralBinomSeries`, `PowerSeries.invThreeHalvesSeries`,
  `PowerSeries.dispersedDyckSeries`: generating series in `R⟦X⟧` over any semiring `R`.
- `PowerSeries.derivative_centralBinomSeries`,
  `PowerSeries.one_sub_four_mul_X_mul_centralBinomSeries_sq`,
  `PowerSeries.posSqrt_one_sub_four_mul_X_mul_centralBinomSeries`,
  `PowerSeries.one_sub_four_mul_X_mul_invThreeHalvesSeries`,
  `PowerSeries.posSqrt_one_sub_four_mul_X_pow_three_mul_invThreeHalvesSeries`,
  `PowerSeries.one_add_two_mul_X_mul_dispersedDyckSeries`,
  `PowerSeries.one_sub_two_mul_X_mul_one_add_two_mul_X_mul_dispersedDyckSeries`: formal algebraic
  and differential identities relating `centralBinomSeries`, `invThreeHalvesSeries`,
  `dispersedDyckSeries`, and `posSqrt`.
- `Combinatorics.exists_motzkinPath_height_one_not_isDispersedDyck`,
  `Combinatorics.card_dispersedDyckPath_four`, `Combinatorics.card_dispersedDyckMeander_three_one`,
  `Combinatorics.exists_dispersedDyckPath_one_not_isDyck`,
  `Combinatorics.coeff_two_invThreeHalvesSeries_int`,
  `Combinatorics.posSqrt_one_sub_four_mul_X_mul_centralBinomSeries_zmod_three`: concrete
  non-vacuity, positive-characteristic, and sharpness witnesses.
-/

@[expose] public section

namespace Combinatorics

/-! ### Dispersed Dyck paths, meanders, and decompositions -/

namespace MotzkinPath

/-- Predicate asserting that every level step of a Motzkin path starts at height `0`
(i.e. the path is a **dispersed Dyck path**). -/
def IsDispersedDyck {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  ∀ t : Fin p, ω.step t = .level → ω.height t.castSucc = 0

/-- Definitional characterization of `MotzkinPath.IsDispersedDyck`. -/
@[grind =]
theorem isDispersedDyck_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.IsDispersedDyck ↔ ∀ t : Fin p, ω.step t = .level → ω.height t.castSucc = 0 :=
  Iff.rfl

/-- Decidability of `MotzkinPath.IsDispersedDyck`. -/
instance instDecidableIsDispersedDyck {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable ω.IsDispersedDyck :=
  inferInstanceAs (Decidable (∀ t : Fin p, ω.step t = .level → ω.height t.castSucc = 0))

@[simp, grind =]
theorem isDispersedDyck_nil (j : ℕ) : (nil j).IsDispersedDyck :=
  fun t ↦ t.elim0

@[simp, grind =]
theorem isDispersedDyck_cons {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).IsDispersedDyck ↔ (s = .level → j = 0) ∧ tail.IsDispersedDyck := by
  constructor
  · intro h
    exact ⟨fun hs_eq ↦ by simpa using h 0 (by simpa using hs_eq),
      fun t ht ↦ by simpa using h t.succ (by simpa using ht)⟩
  · rintro ⟨hs0, htail⟩ t
    refine Fin.cases ?_ ?_ t
    · intro ht
      simpa using hs0 (by simpa using ht)
    · intro i ht
      simpa using htail i (by simpa using ht)

@[simp, grind =]
theorem isDispersedDyck_snoc {p j k l : ℕ} (ω : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).IsDispersedDyck ↔ ω.IsDispersedDyck ∧ (s = .level → k = 0) := by
  induction ω with
  | nil j => simp
  | cons s₀ hs₀ tail ih =>
    rw [snoc_cons, isDispersedDyck_cons, isDispersedDyck_cons, ih, and_assoc]

/-- Every Dyck path (having no level steps) is automatically a dispersed Dyck path. -/
theorem isDispersedDyck_of_isDyck {p j l : ℕ} {ω : MotzkinPath p j l} (hω : ω.IsDyck) :
    ω.IsDispersedDyck :=
  fun t ht ↦ absurd ht ((isDyck_iff ω).mp hω t)

/-- Path reversal preserves the dispersed Dyck property. -/
theorem isDispersedDyck_reverse_iff {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.reverse.IsDispersedDyck ↔ ω.IsDispersedDyck := by
  induction ω with
  | nil j => simp
  | @cons p j k l s hs tail ih =>
    rw [reverse_cons, isDispersedDyck_snoc, isDispersedDyck_cons, ih]
    cases s with
    | up => simp
    | down => simp
    | level =>
      rw [MotzkinStep.nextHeight?_level] at hs
      obtain rfl := Option.some.inj hs
      simp [and_comm]

end MotzkinPath

/-- A **dispersed Dyck meander** of length `p` ending at height `l`: a Motzkin path from `0` to
`l` whose level steps all occur at height `0`. -/
abbrev DispersedDyckMeander (p l : ℕ) : Type :=
  {ω : MotzkinPath p 0 l // ω.IsDispersedDyck}

/-- A **dispersed Dyck path** of length `p`: a dispersed Dyck meander from `0` to `0`. -/
abbrev DispersedDyckPath (p : ℕ) : Type :=
  DispersedDyckMeander p 0

namespace DispersedDyckPath

/-- Canonical reversal involution on length-`p` dispersed Dyck paths. -/
def reverseEquiv (p : ℕ) : DispersedDyckPath p ≃ DispersedDyckPath p where
  toFun ω := ⟨ω.1.reverse, (MotzkinPath.isDispersedDyck_reverse_iff ω.1).mpr ω.2⟩
  invFun ω := ⟨ω.1.reverse, (MotzkinPath.isDispersedDyck_reverse_iff ω.1).mpr ω.2⟩
  left_inv ω := Subtype.ext (MotzkinPath.reverse_reverse ω.1)
  right_inv ω := Subtype.ext (MotzkinPath.reverse_reverse ω.1)

@[simp, grind =]
theorem reverseEquiv_apply_coe (p : ℕ) (ω : DispersedDyckPath p) :
    (reverseEquiv p ω).1 = ω.1.reverse := rfl

@[simp, grind =]
theorem reverseEquiv_symm_apply_coe (p : ℕ) (ω : DispersedDyckPath p) :
    ((reverseEquiv p).symm ω).1 = ω.1.reverse := rfl

end DispersedDyckPath

namespace DispersedDyckMeander

private lemma equivSuccRight_eq_snoc_up {p j l' : ℕ} {ω : MotzkinPath (p + 1) j (l' + 1)}
    {τ : MotzkinPath p j l'} (h : MotzkinPath.equivSuccRight p j (l' + 1) ω = Sum.inl τ) :
    ω = τ.snoc .up (MotzkinStep.nextHeight?_up l') := by
  rw [← (MotzkinPath.equivSuccRight p j (l' + 1)).symm_apply_apply ω, h,
    MotzkinPath.equivSuccRight_symm_inl]

private lemma equivSuccRight_eq_snoc_level {p j l : ℕ} {ω : MotzkinPath (p + 1) j l}
    {τ : MotzkinPath p j l} (h : MotzkinPath.equivSuccRight p j l ω = Sum.inr (Sum.inl τ)) :
    ω = τ.snoc .level (MotzkinStep.nextHeight?_level l) := by
  rw [← (MotzkinPath.equivSuccRight p j l).symm_apply_apply ω, h,
    MotzkinPath.equivSuccRight_symm_inr_inl]

private lemma equivSuccRight_eq_snoc_down {p j l : ℕ} {ω : MotzkinPath (p + 1) j l}
    {τ : MotzkinPath p j (l + 1)} (h : MotzkinPath.equivSuccRight p j l ω = Sum.inr (Sum.inr τ)) :
    ω = τ.snoc .down (MotzkinStep.nextHeight?_down_succ l) := by
  rw [← (MotzkinPath.equivSuccRight p j l).symm_apply_apply ω, h,
    MotzkinPath.equivSuccRight_symm_inr_inr]

/-- Right-endpoint step decomposition at height `0`: a length-`(p + 1)` dispersed Dyck path ends
with either a level step at height `0` or a down step from height `1`. -/
def equivSuccRightZero (p : ℕ) :
    DispersedDyckMeander (p + 1) 0 ≃ DispersedDyckMeander p 0 ⊕ DispersedDyckMeander p 1 where
  toFun ω :=
    match h : MotzkinPath.equivSuccRight p 0 0 ω.1 with
    | Sum.inl y => y.elim
    | Sum.inr (Sum.inl τ) => Sum.inl ⟨τ, by
        have hdisp := ω.2
        rw [equivSuccRight_eq_snoc_level h, MotzkinPath.isDispersedDyck_snoc] at hdisp
        exact hdisp.1⟩
    | Sum.inr (Sum.inr τ) => Sum.inr ⟨τ, by
        have hdisp := ω.2
        rw [equivSuccRight_eq_snoc_down h, MotzkinPath.isDispersedDyck_snoc] at hdisp
        exact hdisp.1⟩
  invFun x :=
    match x with
    | Sum.inl τ => ⟨τ.1.snoc .level (MotzkinStep.nextHeight?_level 0),
        (MotzkinPath.isDispersedDyck_snoc τ.1 .level (MotzkinStep.nextHeight?_level 0)).mpr
          ⟨τ.2, fun _ ↦ rfl⟩⟩
    | Sum.inr τ => ⟨τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ 0),
        (MotzkinPath.isDispersedDyck_snoc τ.1 .down (MotzkinStep.nextHeight?_down_succ 0)).mpr
          ⟨τ.2, by simp⟩⟩
  left_inv ω := by
    dsimp only; split
    · next τ h =>
      split at h
      · next y _ => exact y.elim
      · next τ' h' =>
        obtain rfl : τ' = τ.1 := congrArg Subtype.val (Sum.inl.inj h)
        exact Subtype.ext (equivSuccRight_eq_snoc_level h').symm
      · next τ' h' => cases h
    · next τ h =>
      split at h
      · next y _ => exact y.elim
      · next τ' h' => cases h
      · next τ' h' =>
        obtain rfl : τ' = τ.1 := congrArg Subtype.val (Sum.inr.inj h)
        exact Subtype.ext (equivSuccRight_eq_snoc_down h').symm
  right_inv x := by
    dsimp only; rcases x with τ | τ
    · have h : MotzkinPath.equivSuccRight p 0 0
          (τ.1.snoc .level (MotzkinStep.nextHeight?_level 0)) = Sum.inr (Sum.inl τ.1) := by
        rw [← MotzkinPath.equivSuccRight_symm_inr_inl, Equiv.apply_symm_apply]
      split
      · next y _ => exact y.elim
      · next τ' h' =>
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Sum.inr.inj (h.symm.trans h'))).symm)
      · next τ' h' => exact False.elim (by cases Sum.inr.inj (h.symm.trans h'))
    · have h : MotzkinPath.equivSuccRight p 0 0
          (τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ 0)) = Sum.inr (Sum.inr τ.1) := by
        rw [← MotzkinPath.equivSuccRight_symm_inr_inr, Equiv.apply_symm_apply]
      split
      · next y _ => exact y.elim
      · next τ' h' => exact False.elim (by cases Sum.inr.inj (h.symm.trans h'))
      · next τ' h' =>
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj (h.symm.trans h'))).symm)

@[simp, grind =]
theorem equivSuccRightZero_symm_inl_coe (p : ℕ) (ω : DispersedDyckMeander p 0) :
    ((equivSuccRightZero p).symm (Sum.inl ω)).1 =
      ω.1.snoc .level (MotzkinStep.nextHeight?_level 0) := rfl

@[simp, grind =]
theorem equivSuccRightZero_symm_inr_coe (p : ℕ) (ω : DispersedDyckMeander p 1) :
    ((equivSuccRightZero p).symm (Sum.inr ω)).1 =
      ω.1.snoc .down (MotzkinStep.nextHeight?_down_succ 0) := rfl

private lemma equivSuccRight_succ_level_absurd {p l : ℕ} {ω : MotzkinPath (p + 1) 0 (l + 1)}
    (hω : ω.IsDispersedDyck) {τ : MotzkinPath p 0 (l + 1)}
    (h : MotzkinPath.equivSuccRight p 0 (l + 1) ω = Sum.inr (Sum.inl τ)) : False := by
  rw [equivSuccRight_eq_snoc_level h, MotzkinPath.isDispersedDyck_snoc] at hω
  exact Nat.succ_ne_zero l (hω.2 rfl)

/-- Right-endpoint step decomposition at positive height `l + 1`: since a level step cannot
occur at height `l + 1`, a length-`(p + 1)` dispersed Dyck meander ending at height `l + 1`
ends with either an up step from height `l` or a down step from height `l + 2`. -/
def equivSuccRightSucc (p l : ℕ) :
    DispersedDyckMeander (p + 1) (l + 1) ≃
      DispersedDyckMeander p l ⊕ DispersedDyckMeander p (l + 2) where
  toFun ω :=
    match h : MotzkinPath.equivSuccRight p 0 (l + 1) ω.1 with
    | Sum.inl τ => Sum.inl ⟨τ, by
        have hdisp := ω.2
        rw [equivSuccRight_eq_snoc_up h, MotzkinPath.isDispersedDyck_snoc] at hdisp
        exact hdisp.1⟩
    | Sum.inr (Sum.inl τ) => False.elim (by exact equivSuccRight_succ_level_absurd ω.2 h)
    | Sum.inr (Sum.inr τ) => Sum.inr ⟨τ, by
        have hdisp := ω.2
        rw [equivSuccRight_eq_snoc_down h, MotzkinPath.isDispersedDyck_snoc] at hdisp
        exact hdisp.1⟩
  invFun x :=
    match x with
    | Sum.inl τ => ⟨τ.1.snoc .up (MotzkinStep.nextHeight?_up l),
        (MotzkinPath.isDispersedDyck_snoc τ.1 .up (MotzkinStep.nextHeight?_up l)).mpr
          ⟨τ.2, by simp⟩⟩
    | Sum.inr τ => ⟨τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ (l + 1)),
        (MotzkinPath.isDispersedDyck_snoc τ.1 .down (MotzkinStep.nextHeight?_down_succ (l + 1))).mpr
          ⟨τ.2, by simp⟩⟩
  left_inv ω := by
    dsimp only; split
    · next τ h =>
      split at h
      · next τ' h' =>
        obtain rfl : τ' = τ.1 := congrArg Subtype.val (Sum.inl.inj h)
        exact Subtype.ext (equivSuccRight_eq_snoc_up h').symm
      · next τ' h' => exact False.elim (equivSuccRight_succ_level_absurd ω.2 h')
      · next τ' h' => cases h
    · next τ h =>
      split at h
      · next τ' h' => cases h
      · next τ' h' => exact False.elim (equivSuccRight_succ_level_absurd ω.2 h')
      · next τ' h' =>
        obtain rfl : τ' = τ.1 := congrArg Subtype.val (Sum.inr.inj h)
        exact Subtype.ext (equivSuccRight_eq_snoc_down h').symm
  right_inv x := by
    dsimp only; rcases x with τ | τ
    · have h : MotzkinPath.equivSuccRight p 0 (l + 1)
          (τ.1.snoc .up (MotzkinStep.nextHeight?_up l)) = Sum.inl τ.1 := by
        rw [← MotzkinPath.equivSuccRight_symm_inl, Equiv.apply_symm_apply]
      split
      · next τ' h' => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (h.symm.trans h')).symm)
      · next τ' h' => exact False.elim (by cases h.symm.trans h')
      · next τ' h' => exact False.elim (by cases h.symm.trans h')
    · have h : MotzkinPath.equivSuccRight p 0 (l + 1)
          (τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ (l + 1))) =
          Sum.inr (Sum.inr τ.1) := by
        rw [← MotzkinPath.equivSuccRight_symm_inr_inr, Equiv.apply_symm_apply]
      split
      · next τ' h' => exact False.elim (by cases h.symm.trans h')
      · next τ' h' => exact False.elim (by cases Sum.inr.inj (h.symm.trans h'))
      · next τ' h' =>
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj (h.symm.trans h'))).symm)

@[simp, grind =]
theorem equivSuccRightSucc_symm_inl_coe (p l : ℕ) (ω : DispersedDyckMeander p l) :
    ((equivSuccRightSucc p l).symm (Sum.inl ω)).1 =
      ω.1.snoc .up (MotzkinStep.nextHeight?_up l) := rfl

@[simp, grind =]
theorem equivSuccRightSucc_symm_inr_coe (p l : ℕ) (ω : DispersedDyckMeander p (l + 2)) :
    ((equivSuccRightSucc p l).symm (Sum.inr ω)).1 =
      ω.1.snoc .down (MotzkinStep.nextHeight?_down_succ (l + 1)) := rfl

end DispersedDyckMeander

/-! ### Exact Pascal-recurrence enumeration of dispersed Dyck meanders and paths -/

private lemma card_dispersedDyckMeander_zero (l : ℕ) :
    Fintype.card (DispersedDyckMeander 0 l) =
      if l ≤ 0 then (0 : ℕ).choose ((0 - l) / 2) else 0 := by
  cases l with
  | zero =>
    let instUniq : Unique (DispersedDyckMeander 0 0) :=
      ⟨⟨⟨MotzkinPath.nil 0, MotzkinPath.isDispersedDyck_nil 0⟩⟩,
        fun ⟨ω, _⟩ ↦ Subtype.ext (by cases ω; rfl)⟩
    simp
  | succ l' =>
    have instEmpty : IsEmpty (DispersedDyckMeander 0 (l' + 1)) := ⟨fun ⟨ω, _⟩ ↦ by cases ω⟩
    simp

private lemma choose_half_add_choose_sub_one_half (n : ℕ) :
    n.choose (n / 2) + (if 1 ≤ n then n.choose ((n - 1) / 2) else 0) =
      (n + 1).choose ((n + 1) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_left (Nat.one_le_iff_ne_zero.mpr hn0)]
    rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      rw [show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega]
      have hch : (2 * k + 1).choose k = (2 * k).choose (k - 1) + (2 * k).choose k := by
        conv_lhs => rw [← hsucc]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hsucc]
      rw [hch, add_comm]
    · rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        Nat.choose_succ_succ (2 * k + 1) k, Nat.choose_symm_half]

/-- **Pascal-triangle enumeration of dispersed Dyck meanders**: the number of length-`n` dispersed
Dyck meanders from `0` to `l` equals `n.choose ((n - l) / 2)` when `l ≤ n`, and `0` when `n < l`. -/
theorem card_dispersedDyckMeander (n l : ℕ) :
    Fintype.card (DispersedDyckMeander n l) =
      if l ≤ n then n.choose ((n - l) / 2) else 0 := by
  induction n generalizing l with
  | zero => exact card_dispersedDyckMeander_zero l
  | succ n ih =>
    cases l with
    | zero =>
      rw [Fintype.card_congr (DispersedDyckMeander.equivSuccRightZero n), Fintype.card_sum,
        ih 0, ih 1, ite_eq_left (Nat.zero_le n), Nat.sub_zero, ite_eq_left (Nat.zero_le _),
        Nat.sub_zero]
      exact choose_half_add_choose_sub_one_half n
    | succ l' =>
      rw [Fintype.card_congr (DispersedDyckMeander.equivSuccRightSucc n l'), Fintype.card_sum,
        ih l', ih (l' + 2)]
      by_cases hln : l' + 1 ≤ n + 1
      · rw [ite_eq_left hln]
        by_cases h2 : l' + 2 ≤ n
        · rw [ite_eq_left (by omega), ite_eq_left h2]
          have hd : (n - l') / 2 = (n - (l' + 2)) / 2 + 1 := by omega
          have hd' : (n + 1 - (l' + 1)) / 2 = (n - (l' + 2)) / 2 + 1 := by omega
          rw [hd, hd', add_comm, Nat.choose_succ_succ]
        · have hle : l' ≤ n := by omega
          rw [ite_eq_left hle, ite_eq_right h2, add_zero]
          have hsub1 : (n - l') / 2 = 0 := by omega
          have hsub2 : (n + 1 - (l' + 1)) / 2 = 0 := by omega
          rw [hsub1, hsub2, Nat.choose_zero_right, Nat.choose_zero_right]
      · rw [ite_eq_right hln, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact enumeration of dispersed Dyck paths of length `n` by central binomial coefficients:
`Fintype.card (DispersedDyckPath n) = n.choose (n / 2)`. -/
theorem card_dispersedDyckPath (n : ℕ) :
    Fintype.card (DispersedDyckPath n) = n.choose (n / 2) := by
  rw [card_dispersedDyckMeander, ite_eq_left (Nat.zero_le n), Nat.sub_zero]

end Combinatorics

/-! ### Central binomial, inverse three-halves, and dispersed Dyck generating series -/

namespace PowerSeries

section GeneratingSeriesDef

variable (R : Type*) [Semiring R]

/-- The central binomial generating series `∑ n, Nat.centralBinom n * X ^ n` in `R⟦X⟧`. -/
def centralBinomSeries : R⟦X⟧ := mk fun n ↦ (n.centralBinom : R)

/-- Definitional expansion of `PowerSeries.centralBinomSeries`. -/
theorem centralBinomSeries_def : centralBinomSeries R = mk fun n ↦ (n.centralBinom : R) := rfl

@[simp]
theorem coeff_centralBinomSeries (n : ℕ) :
    coeff n (centralBinomSeries R) = (n.centralBinom : R) := coeff_mk n _

@[simp]
theorem constantCoeff_centralBinomSeries : constantCoeff (centralBinomSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_centralBinomSeries, Nat.centralBinom_zero,
    Nat.cast_one]

/-- The inverse three-halves binomial generating series
`∑ n, (2 * n + 1) * Nat.centralBinom n * X ^ n` (representing `(1 - 4 * X)^(-3/2)`) in `R⟦X⟧`. -/
def invThreeHalvesSeries : R⟦X⟧ := mk fun n ↦ ((2 * n + 1) * n.centralBinom : R)

/-- Definitional expansion of `PowerSeries.invThreeHalvesSeries`. -/
theorem invThreeHalvesSeries_def :
    invThreeHalvesSeries R = mk fun n ↦ ((2 * n + 1) * n.centralBinom : R) := rfl

@[simp]
theorem coeff_invThreeHalvesSeries (n : ℕ) :
    coeff n (invThreeHalvesSeries R) = ((2 * n + 1) * n.centralBinom : R) := coeff_mk n _

@[simp]
theorem constantCoeff_invThreeHalvesSeries : constantCoeff (invThreeHalvesSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invThreeHalvesSeries]; simp

/-- The dispersed Dyck generating series `∑ n, n.choose (n / 2) * X ^ n` in `R⟦X⟧`. -/
def dispersedDyckSeries : R⟦X⟧ := mk fun n ↦ (n.choose (n / 2) : R)

/-- Definitional expansion of `PowerSeries.dispersedDyckSeries`. -/
theorem dispersedDyckSeries_def :
    dispersedDyckSeries R = mk fun n ↦ (n.choose (n / 2) : R) := rfl

@[simp]
theorem coeff_dispersedDyckSeries (n : ℕ) :
    coeff n (dispersedDyckSeries R) = (n.choose (n / 2) : R) := coeff_mk n _

@[simp]
theorem constantCoeff_dispersedDyckSeries : constantCoeff (dispersedDyckSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dispersedDyckSeries]; simp

/-- The `n`-th coefficient of `dispersedDyckSeries R` counts length-`n` dispersed Dyck paths. -/
theorem coeff_dispersedDyckSeries_eq_card (n : ℕ) :
    coeff n (dispersedDyckSeries R) = (Fintype.card (Combinatorics.DispersedDyckPath n) : R) := by
  rw [coeff_dispersedDyckSeries, Combinatorics.card_dispersedDyckPath]

end GeneratingSeriesDef

section GeneratingSeriesMap

variable {R S : Type*} [Semiring R] [Semiring S]

@[simp]
theorem map_centralBinomSeries (φ : R →+* S) :
    (centralBinomSeries R).map φ = centralBinomSeries S := by ext n; simp

@[simp]
theorem map_invThreeHalvesSeries (φ : R →+* S) :
    (invThreeHalvesSeries R).map φ = invThreeHalvesSeries S := by ext n; simp [map_ofNat]

@[simp]
theorem map_dispersedDyckSeries (φ : R →+* S) :
    (dispersedDyckSeries R).map φ = dispersedDyckSeries S := by ext n; simp

end GeneratingSeriesMap

/-! ### Algebraic and differential identities for central binomial and dispersed Dyck series -/

section AlgebraicIdentities

private lemma derivative_X_mul_catalanSeries {R : Type*} [CommSemiring R] :
    d⁄dX (X * catalanSeries.map (Nat.castRingHom R)) = centralBinomSeries R := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul, coeff_map, catalanSeries_coeff, coeff_centralBinomSeries]
  have hcat : ((catalan n * (n + 1) : ℕ) : R) = (n.centralBinom : R) := by
    rw [mul_comm, succ_mul_catalan_eq_centralBinom]
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcat

/-- Formal derivative identity `d⁄dX (centralBinomSeries R) = 2 * invThreeHalvesSeries R` over any
commutative semiring `R`. -/
theorem derivative_centralBinomSeries (R : Type*) [CommSemiring R] :
    d⁄dX (centralBinomSeries R) = 2 * invThreeHalvesSeries R := by
  ext n
  rw [coeff_derivative, coeff_centralBinomSeries, coeff_ofNat_mul, coeff_invThreeHalvesSeries]
  have hcb : (((n + 1).centralBinom * (n + 1) : ℕ) : R) =
      ((2 * ((2 * n + 1) * n.centralBinom) : ℕ) : R) := by
    rw [mul_comm _ (n + 1), Nat.succ_mul_centralBinom_succ, mul_assoc]
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcb

private lemma one_sub_two_mul_X_mul_catalan_sq (R : Type*) [CommRing R] :
    (1 - 2 * X * catalanSeries.map (Nat.castRingHom R)) ^ 2 = (1 - 4 * X : R⟦X⟧) := by
  have hcat := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  linear_combination 4 * X * hcat

private lemma derivative_one_sub_four_mul_X : d⁄dX (1 - 4 * X : ℤ⟦X⟧) = -4 := by
  have h4X : (4 * X : ℤ⟦X⟧) = C (4 : ℤ) * X := by simp
  rw [map_sub, derivative_one, zero_sub, h4X, Derivation.leibniz, derivative_C, smul_zero,
    add_zero, derivative_X, smul_eq_mul, mul_one]; simp

private lemma four_ne_zero_powerSeries : (4 : ℤ⟦X⟧) ≠ 0 := fun h ↦ by
  have hc := congrArg constantCoeff h; simp only [map_ofNat, map_zero] at hc; omega

private lemma one_sub_two_mul_X_mul_catalan_mul_centralBinomSeries_int :
    (1 - 2 * X * catalanSeries.map (Nat.castRingHom ℤ)) * centralBinomSeries ℤ = 1 := by
  set D : ℤ⟦X⟧ := 1 - 2 * X * catalanSeries.map (Nat.castRingHom ℤ)
  have hd_sq := two_mul_mul_derivative_of_sq_eq (one_sub_two_mul_X_mul_catalan_sq ℤ)
  have hd_D : d⁄dX D = -2 * centralBinomSeries ℤ := by
    have h2X : (2 * X * catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) =
        C (2 : ℤ) * (X * catalanSeries.map (Nat.castRingHom ℤ)) := by simp [mul_assoc]
    rw [show D = 1 - 2 * X * catalanSeries.map (Nat.castRingHom ℤ) by rfl, map_sub,
      derivative_one, zero_sub, h2X, Derivation.leibniz, derivative_C, smul_zero, add_zero,
      derivative_X_mul_catalanSeries, smul_eq_mul]; simp [neg_mul]
  rw [derivative_one_sub_four_mul_X, hd_D] at hd_sq
  have h4mul : (4 : ℤ⟦X⟧) * (D * centralBinomSeries ℤ - 1) = 0 := by linear_combination -hd_sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4mul).resolve_left four_ne_zero_powerSeries)

/-- Over any commutative ring `R`, `(1 - 2 * X * C_R) * B_R = 1`, where `C_R` is the Catalan
series and `B_R` is `centralBinomSeries R`. -/
theorem one_sub_two_mul_X_mul_catalan_mul_centralBinomSeries (R : Type*) [CommRing R] :
    (1 - 2 * X * catalanSeries.map (Nat.castRingHom R)) * centralBinomSeries R = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    one_sub_two_mul_X_mul_catalan_mul_centralBinomSeries_int
  have hcat : (catalanSeries.map (Nat.castRingHom ℤ)).map (Int.castRingHom R) =
      catalanSeries.map (Nat.castRingHom R) := by ext n; simp
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_X, map_centralBinomSeries, hcat] using h

/-- Over any commutative ring `R`, `(1 - 4 * X) * centralBinomSeries R ^ 2 = 1`. -/
theorem one_sub_four_mul_X_mul_centralBinomSeries_sq (R : Type*) [CommRing R] :
    (1 - 4 * X : R⟦X⟧) * centralBinomSeries R ^ 2 = 1 := by
  have h1 := one_sub_two_mul_X_mul_catalan_sq R
  have h2 := one_sub_two_mul_X_mul_catalan_mul_centralBinomSeries R
  calc
    (1 - 4 * X : R⟦X⟧) * centralBinomSeries R ^ 2
        = ((1 - 2 * X * catalanSeries.map (Nat.castRingHom R)) * centralBinomSeries R) ^ 2 := by
          rw [← h1]; ring
    _ = 1 := by rw [h2, one_pow]

/-- Over any commutative ring `R` in which `2` is invertible,
`posSqrt (1 - 4 * X) * centralBinomSeries R = 1`. -/
theorem posSqrt_one_sub_four_mul_X_mul_centralBinomSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    posSqrt (1 - 4 * X : R⟦X⟧) * centralBinomSeries R = 1 := by
  rw [posSqrt_one_sub_four_mul_X]
  exact one_sub_two_mul_X_mul_catalan_mul_centralBinomSeries R

private lemma one_sub_four_mul_X_mul_invThreeHalvesSeries_int :
    (1 - 4 * X : ℤ⟦X⟧) * invThreeHalvesSeries ℤ = centralBinomSeries ℤ := by
  have hsq := congrArg d⁄dX (one_sub_four_mul_X_mul_centralBinomSeries_sq ℤ)
  rw [Derivation.leibniz, derivative_pow, derivative_one_sub_four_mul_X,
    derivative_centralBinomSeries ℤ, derivative_one] at hsq
  simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hsq
  have hunit : IsUnit (centralBinomSeries ℤ) :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_centralBinomSeries]; exact isUnit_one)
  have h4mul : (4 : ℤ⟦X⟧) *
      ((1 - 4 * X : ℤ⟦X⟧) * invThreeHalvesSeries ℤ - centralBinomSeries ℤ) = 0 := by
    have hassoc : centralBinomSeries ℤ *
        ((4 : ℤ⟦X⟧) * ((1 - 4 * X : ℤ⟦X⟧) * invThreeHalvesSeries ℤ - centralBinomSeries ℤ)) =
        0 := by
      linear_combination hsq
    exact hunit.mul_right_eq_zero.mp hassoc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4mul).resolve_left four_ne_zero_powerSeries)

/-- Over any commutative ring `R`, `(1 - 4 * X) * invThreeHalvesSeries R = centralBinomSeries R`. -/
theorem one_sub_four_mul_X_mul_invThreeHalvesSeries (R : Type*) [CommRing R] :
    (1 - 4 * X : R⟦X⟧) * invThreeHalvesSeries R = centralBinomSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    one_sub_four_mul_X_mul_invThreeHalvesSeries_int
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_X, map_invThreeHalvesSeries,
    map_centralBinomSeries] using h

/-- Over any commutative ring `R` in which `2` is invertible,
`posSqrt (1 - 4 * X) ^ 3 * invThreeHalvesSeries R = 1`. -/
theorem posSqrt_one_sub_four_mul_X_pow_three_mul_invThreeHalvesSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    posSqrt (1 - 4 * X : R⟦X⟧) ^ 3 * invThreeHalvesSeries R = 1 := by
  calc
    posSqrt (1 - 4 * X : R⟦X⟧) ^ 3 * invThreeHalvesSeries R
        = posSqrt (1 - 4 * X : R⟦X⟧) *
            (posSqrt (1 - 4 * X : R⟦X⟧) ^ 2 * invThreeHalvesSeries R) := by ring
    _ = posSqrt (1 - 4 * X : R⟦X⟧) * ((1 - 4 * X : R⟦X⟧) * invThreeHalvesSeries R) := by
          rw [posSqrt_sq (by simp)]
    _ = posSqrt (1 - 4 * X : R⟦X⟧) * centralBinomSeries R := by
          rw [one_sub_four_mul_X_mul_invThreeHalvesSeries]
    _ = 1 := posSqrt_one_sub_four_mul_X_mul_centralBinomSeries R

/-- Semiring coefficient-level identity relating `dispersedDyckSeries R` and the even-degree
expansion of `centralBinomSeries R`. -/
theorem one_add_two_mul_X_mul_dispersedDyckSeries_eq_mul_mk (R : Type*) [Semiring R] :
    (1 : R⟦X⟧) + 2 * X * dispersedDyckSeries R =
      (1 + 2 * X) * mk fun n ↦ if Even n then ((n / 2).centralBinom : R) else 0 := by
  set E : R⟦X⟧ := mk fun n ↦ if Even n then ((n / 2).centralBinom : R) else 0
  have hmul : ∀ m : ℕ, coeff (m + 1) ((1 + 2 * X) * E) = coeff (m + 1) E + 2 * coeff m E :=
    fun m ↦ by rw [add_mul, one_mul, map_add, mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul]
  ext n; cases n with
  | zero =>
    simp only [map_add, coeff_one, ↓reduceIte, mul_assoc, coeff_ofNat_mul, coeff_zero_X_mul,
      mul_zero, add_zero, add_mul, one_mul, Nat.zero_div, Nat.centralBinom_zero, Nat.cast_one,
      E, coeff_mk, Even.zero]
  | succ m =>
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add, mul_assoc,
      coeff_ofNat_mul, coeff_succ_X_mul, coeff_dispersedDyckSeries, hmul m]
    rcases m.even_or_odd' with ⟨k, rfl | rfl⟩
    · simp only [E, coeff_mk, Nat.not_even_two_mul_add_one k, ↓reduceIte, even_two_mul,
        show 2 * k / 2 = k by omega, zero_add, Nat.centralBinom_eq_two_mul_choose]
    · have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      simp only [E, coeff_mk, heven, ↓reduceIte, Nat.not_even_two_mul_add_one k, mul_zero,
        add_zero, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      have hcb : 2 * (2 * k + 1).choose k = (k + 1).centralBinom := by
        rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Nat.choose_succ_succ', Nat.choose_symm_half, two_mul]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := R)) hcb

/-- Algebraic expansion identity
`(1 : R⟦X⟧) + 2 * X * dispersedDyckSeries R =`
`(1 + 2 * X) * expand 2 two_ne_zero (centralBinomSeries R)` over any commutative ring `R`. -/
theorem one_add_two_mul_X_mul_dispersedDyckSeries (R : Type*) [CommRing R] :
    (1 : R⟦X⟧) + 2 * X * dispersedDyckSeries R =
      (1 + 2 * X) * expand 2 two_ne_zero (centralBinomSeries R) := by
  have hexp : expand 2 two_ne_zero (centralBinomSeries R) =
      mk fun n ↦ if Even n then ((n / 2).centralBinom : R) else 0 := by
    ext n; rw [coeff_expand, coeff_mk, coeff_centralBinomSeries]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (even_iff_two_dvd.mpr h1) h2
    · exact absurd (even_iff_two_dvd.mp h2) h1
    · rfl
  rw [hexp]; exact one_add_two_mul_X_mul_dispersedDyckSeries_eq_mul_mk R

/-- Quadratic identity `((1 - 2 * X) * (1 + 2 * X * dispersedDyckSeries R)) ^ 2 = 1 - 4 * X ^ 2`
over any commutative ring `R`. -/
theorem sq_one_sub_two_mul_X_mul_one_add_two_mul_X_mul_dispersedDyckSeries (R : Type*)
    [CommRing R] :
    ((1 - 2 * X : R⟦X⟧) * (1 + 2 * X * dispersedDyckSeries R)) ^ 2 = 1 - 4 * X ^ 2 := by
  have hexp_sq := congrArg (expand 2 two_ne_zero) (one_sub_four_mul_X_mul_centralBinomSeries_sq R)
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, expand_X] at hexp_sq
  rw [one_add_two_mul_X_mul_dispersedDyckSeries R]
  calc
    ((1 - 2 * X : R⟦X⟧) * ((1 + 2 * X) * expand 2 two_ne_zero (centralBinomSeries R))) ^ 2
        = (1 - 4 * X ^ 2 : R⟦X⟧) *
            ((1 - 4 * X ^ 2 : R⟦X⟧) * expand 2 two_ne_zero (centralBinomSeries R) ^ 2) := by
          ring
    _ = 1 - 4 * X ^ 2 := by rw [hexp_sq, mul_one]

/-- Over any commutative ring `R` in which `2` is invertible,
`(1 - 2 * X) * (1 + 2 * X * dispersedDyckSeries R) = posSqrt (1 - 4 * X ^ 2)`. -/
theorem one_sub_two_mul_X_mul_one_add_two_mul_X_mul_dispersedDyckSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    (1 - 2 * X : R⟦X⟧) * (1 + 2 * X * dispersedDyckSeries R) = posSqrt (1 - 4 * X ^ 2) :=
  eq_posSqrt_of_sq_eq (by simp)
    (sq_one_sub_two_mul_X_mul_one_add_two_mul_X_mul_dispersedDyckSeries R)

end AlgebraicIdentities

end PowerSeries

/-! ### Non-vacuity and sharpness witnesses -/

namespace Combinatorics

section Witnesses

open scoped PowerSeries

/-- Witness of a length-`3` Motzkin path from `0` to `0` taking a level step at height `1`,
showing `IsDispersedDyck` is strictly stronger than `MotzkinPath`. -/
theorem exists_motzkinPath_height_one_not_isDispersedDyck :
    ∃ ω : MotzkinPath 3 0 0, ¬ ω.IsDispersedDyck :=
  ⟨.cons .up (MotzkinStep.nextHeight?_up 0)
      (.cons .level (MotzkinStep.nextHeight?_level 1)
        (.cons .down (MotzkinStep.nextHeight?_down_succ 0) (.nil 0))),
    by simp⟩

/-- Exact cardinality check `Fintype.card (DispersedDyckPath 4) = 6`. -/
theorem card_dispersedDyckPath_four : Fintype.card (DispersedDyckPath 4) = 6 := by
  rw [card_dispersedDyckPath]; decide

/-- Exact cardinality check `Fintype.card (DispersedDyckMeander 3 1) = 3`. -/
theorem card_dispersedDyckMeander_three_one :
    Fintype.card (DispersedDyckMeander 3 1) = 3 := by
  rw [card_dispersedDyckMeander]; decide

/-- Witness separating `IsDispersedDyck` from `IsDyck`: the length-`1` path taking a level step
at height `0` is a dispersed Dyck path that is not a Dyck path. -/
theorem exists_dispersedDyckPath_one_not_isDyck :
    ∃ ω : DispersedDyckPath 1, ¬ ω.1.IsDyck :=
  ⟨⟨.cons .level (MotzkinStep.nextHeight?_level 0) (.nil 0), by simp⟩,
    fun h ↦ (MotzkinPath.isDyck_cons _ _ _).mp h |>.1 rfl⟩

/-- Concrete degree-`2` check for `invThreeHalvesSeries` over `ℤ`:
`coeff 2 (invThreeHalvesSeries ℤ) = 30`. -/
theorem coeff_two_invThreeHalvesSeries_int :
    PowerSeries.coeff 2 (PowerSeries.invThreeHalvesSeries ℤ) = 30 := by
  rw [PowerSeries.coeff_invThreeHalvesSeries, Nat.centralBinom]
  decide

/-- Positive-characteristic witness over `ZMod 3` (where `2` is invertible since `2 * 2 = 1`),
confirming `posSqrt (1 - 4 * X) * centralBinomSeries (ZMod 3) = 1`. -/
theorem posSqrt_one_sub_four_mul_X_mul_centralBinomSeries_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
    PowerSeries.posSqrt (1 - 4 * PowerSeries.X : (ZMod 3)⟦X⟧) *
      PowerSeries.centralBinomSeries (ZMod 3) = 1 := by
  intro _
  exact PowerSeries.posSqrt_one_sub_four_mul_X_mul_centralBinomSeries (ZMod 3)

end Witnesses

end Combinatorics
