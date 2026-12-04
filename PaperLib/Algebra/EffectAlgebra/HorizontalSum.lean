module

public import PaperLib.Algebra.EffectAlgebra.Defs

/-!
# Horizontal Sums of Effect Algebras

This module formalizes the horizontal (0–1 pasted) sum `QuantumLogic.HorizontalSumEA E₁ E₂` of two
effect algebras `E₁` and `E₂`, identifying their bottom elements `0` and top elements `1` while
keeping nontrivial interior elements disjoint and non-orthogonal across summands.

## Main declarations

- `QuantumLogic.HorizontalSumEA`: inductive carrier for the 0–1 pasting of `E₁` and `E₂`.
- `QuantumLogic.HorizontalSumEA.ofLeft`, `QuantumLogic.HorizontalSumEA.ofRight`: canonical
  embeddings of `E₁` and `E₂` into `HorizontalSumEA E₁ E₂`, with injectivity and preservation of
  `0` and `1`.
- `QuantumLogic.HorizontalSumEA.oadd`, `QuantumLogic.HorizontalSumEA.ocompl`,
  `QuantumLogic.HorizontalSumEA.instEffectAlgebra`: Foulis–Bennett effect algebra structure on
  `HorizontalSumEA E₁ E₂`.
- `QuantumLogic.HorizontalSumEA.oadd_ofLeft`, `QuantumLogic.HorizontalSumEA.oadd_ofRight`,
  `QuantumLogic.HorizontalSumEA.ocompl_ofLeft`, `QuantumLogic.HorizontalSumEA.ocompl_ofRight`,
  `QuantumLogic.HorizontalSumEA.ofLeft_le_iff`, `QuantumLogic.HorizontalSumEA.ofRight_le_iff`,
  `QuantumLogic.HorizontalSumEA.eq_ofLeft_or_ofRight`: embedding API for partial addition,
  orthocomplementation, and the induced partial order.
- `QuantumLogic.HorizontalSumEA.isSharp_ofLeft_iff`,
  `QuantumLogic.HorizontalSumEA.isSharp_ofRight_iff`,
  `QuantumLogic.HorizontalSumEA.isSharp_icc_sum_iff`: sharpness preservation and characterization
  of sharp elements in horizontal sums of ordered-ring unit intervals.
-/

public section

universe u v

namespace QuantumLogic

/-- The horizontal sum (0–1 pasting) of two effect algebras `E₁` and `E₂`, identifying their
bottom elements `0` and their top elements `1` while keeping nontrivial elements disjoint and
incomparable across summands. -/
inductive HorizontalSumEA (E₁ : Type u) (E₂ : Type v) [EffectAlgebra E₁] [EffectAlgebra E₂] where
  /-- The shared bottom element `0`. -/
  | zero : HorizontalSumEA E₁ E₂
  /-- The shared top element `1`. -/
  | one : HorizontalSumEA E₁ E₂
  /-- A nontrivial element from the left summand `E₁`. -/
  | inl (x : E₁) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : HorizontalSumEA E₁ E₂
  /-- A nontrivial element from the right summand `E₂`. -/
  | inr (y : E₂) (hy0 : y ≠ 0) (hy1 : y ≠ 1) : HorizontalSumEA E₁ E₂

namespace HorizontalSumEA

section Embeddings

variable {E₁ : Type u} {E₂ : Type v} [EffectAlgebra E₁] [EffectAlgebra E₂]

/-- Canonical embedding of `E₁` into `HorizontalSumEA E₁ E₂`. -/
noncomputable def ofLeft (x : E₁) : HorizontalSumEA E₁ E₂ := by
  classical
  exact if hx0 : x = 0 then .zero else if hx1 : x = 1 then .one else inl x hx0 hx1

/-- Canonical embedding of `E₂` into `HorizontalSumEA E₁ E₂`. -/
noncomputable def ofRight (y : E₂) : HorizontalSumEA E₁ E₂ := by
  classical
  exact if hy0 : y = 0 then .zero else if hy1 : y = 1 then .one else inr y hy0 hy1

private lemma ofLeft_zero_cons : (ofLeft (0 : E₁) : HorizontalSumEA E₁ E₂) = .zero := by
  classical
  simp [ofLeft]

private lemma ofLeft_one_cons : (ofLeft (1 : E₁) : HorizontalSumEA E₁ E₂) = .one := by
  classical
  simp [ofLeft, EffectAlgebra.zero_ne_one.symm]

private lemma ofRight_zero_cons : (ofRight (0 : E₂) : HorizontalSumEA E₁ E₂) = .zero := by
  classical
  simp [ofRight]

private lemma ofRight_one_cons : (ofRight (1 : E₂) : HorizontalSumEA E₁ E₂) = .one := by
  classical
  simp [ofRight, EffectAlgebra.zero_ne_one.symm]

/-- Evaluation of `ofLeft x` when `x ≠ 0` and `x ≠ 1`. -/
theorem ofLeft_eq_inl {x : E₁} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (ofLeft x : HorizontalSumEA E₁ E₂) = inl x hx0 hx1 := by
  classical
  simp [ofLeft, hx0, hx1]

/-- Evaluation of `ofRight y` when `y ≠ 0` and `y ≠ 1`. -/
theorem ofRight_eq_inr {y : E₂} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (ofRight y : HorizontalSumEA E₁ E₂) = inr y hy0 hy1 := by
  classical
  simp [ofRight, hy0, hy1]

/-- `ofLeft` is injective. -/
theorem ofLeft_injective : Function.Injective (ofLeft : E₁ → HorizontalSumEA E₁ E₂) := by
  intro x₁ x₂ h
  rcases eq_or_ne x₁ 0 with rfl | h10 <;> rcases eq_or_ne x₂ 0 with rfl | h20
  · rfl
  · rcases eq_or_ne x₂ 1 with rfl | h21 <;>
      [rw [ofLeft_zero_cons, ofLeft_one_cons] at h;
       rw [ofLeft_zero_cons, ofLeft_eq_inl h20 h21] at h] <;>
      cases h
  · rcases eq_or_ne x₁ 1 with rfl | h11 <;>
      [rw [ofLeft_one_cons, ofLeft_zero_cons] at h;
       rw [ofLeft_eq_inl h10 h11, ofLeft_zero_cons] at h] <;>
      cases h
  · rcases eq_or_ne x₁ 1 with rfl | h11 <;> rcases eq_or_ne x₂ 1 with rfl | h21
    · rfl
    · rw [ofLeft_one_cons, ofLeft_eq_inl h20 h21] at h; cases h
    · rw [ofLeft_eq_inl h10 h11, ofLeft_one_cons] at h; cases h
    · rw [ofLeft_eq_inl h10 h11, ofLeft_eq_inl h20 h21] at h; cases h; rfl

/-- `ofRight` is injective. -/
theorem ofRight_injective : Function.Injective (ofRight : E₂ → HorizontalSumEA E₁ E₂) := by
  intro y₁ y₂ h
  rcases eq_or_ne y₁ 0 with rfl | h10 <;> rcases eq_or_ne y₂ 0 with rfl | h20
  · rfl
  · rcases eq_or_ne y₂ 1 with rfl | h21 <;>
      [rw [ofRight_zero_cons, ofRight_one_cons] at h;
       rw [ofRight_zero_cons, ofRight_eq_inr h20 h21] at h] <;>
      cases h
  · rcases eq_or_ne y₁ 1 with rfl | h11 <;>
      [rw [ofRight_one_cons, ofRight_zero_cons] at h;
       rw [ofRight_eq_inr h10 h11, ofRight_zero_cons] at h] <;>
      cases h
  · rcases eq_or_ne y₁ 1 with rfl | h11 <;> rcases eq_or_ne y₂ 1 with rfl | h21
    · rfl
    · rw [ofRight_one_cons, ofRight_eq_inr h20 h21] at h; cases h
    · rw [ofRight_eq_inr h10 h11, ofRight_one_cons] at h; cases h
    · rw [ofRight_eq_inr h10 h11, ofRight_eq_inr h20 h21] at h; cases h; rfl

@[simp]
theorem ofLeft_inj {x₁ x₂ : E₁} :
    (ofLeft x₁ : HorizontalSumEA E₁ E₂) = ofLeft x₂ ↔ x₁ = x₂ :=
  ofLeft_injective.eq_iff

@[simp]
theorem ofRight_inj {y₁ y₂ : E₂} :
    (ofRight y₁ : HorizontalSumEA E₁ E₂) = ofRight y₂ ↔ y₁ = y₂ :=
  ofRight_injective.eq_iff

/-- Partial orthogonal addition on `HorizontalSumEA E₁ E₂`. -/
noncomputable def oadd :
    HorizontalSumEA E₁ E₂ → HorizontalSumEA E₁ E₂ → Option (HorizontalSumEA E₁ E₂)
  | zero, v => some v
  | u, zero => some u
  | one, _ => none
  | _, one => none
  | inl x₁ _ _, inl x₂ _ _ => (EffectAlgebra.oadd x₁ x₂).map ofLeft
  | inr y₁ _ _, inr y₂ _ _ => (EffectAlgebra.oadd y₁ y₂).map ofRight
  | inl _ _ _, inr _ _ _ => none
  | inr _ _ _, inl _ _ _ => none

/-- Orthosupplementation on `HorizontalSumEA E₁ E₂`. -/
noncomputable def ocompl : HorizontalSumEA E₁ E₂ → HorizontalSumEA E₁ E₂
  | zero => one
  | one => zero
  | inl x _ _ => ofLeft (EffectAlgebra.ocompl x)
  | inr y _ _ => ofRight (EffectAlgebra.ocompl y)

private lemma oadd_assoc_triple {E : Type*} [EffectAlgebra E]
    {x₁ x₂ x₃ bc w : E} (hx₁0 : x₁ ≠ 0) (hx₃0 : x₃ ≠ 0)
    (hbc : EffectAlgebra.oadd x₂ x₃ = some bc) (hw : EffectAlgebra.oadd x₁ bc = some w) :
    ∃ ab : E, ab ≠ 0 ∧ ab ≠ 1 ∧ EffectAlgebra.oadd x₁ x₂ = some ab ∧
      EffectAlgebra.oadd ab x₃ = some w := by
  have hass : (EffectAlgebra.oadd x₂ x₃).bind (EffectAlgebra.oadd x₁) = some w := by
    rw [hbc, Option.bind_some, hw]
  rw [← EffectAlgebra.oadd_bind_assoc] at hass
  cases hab : EffectAlgebra.oadd x₁ x₂ with
  | none => rw [hab] at hass; cases hass
  | some ab =>
    rw [hab, Option.bind_some] at hass
    refine ⟨ab, fun h0 ↦ hx₁0 (EffectAlgebra.eq_zero_of_oadd_eq_zero (h0 ▸ hab)).1, ?_, rfl, hass⟩
    rintro rfl
    rw [EffectAlgebra.one_oadd_eq_some_iff] at hass
    exact hx₃0 hass.1

private lemma oadd_zero_right (u : HorizontalSumEA E₁ E₂) : oadd u zero = some u := by
  cases u <;> rfl

private lemma oadd_comm_proof (a b : HorizontalSumEA E₁ E₂) : oadd a b = oadd b a := by
  cases a <;> cases b <;> simp [oadd, EffectAlgebra.oadd_comm]

private lemma oadd_ne_zero {u v w : HorizontalSumEA E₁ E₂} (hu : u ≠ zero)
    (h : oadd u v = some w) : w ≠ zero := by
  intro hw
  subst hw
  cases u with
  | zero => exact hu rfl
  | one => cases v <;> cases h
  | inl x hx0 _ =>
    cases v with
    | inl x' _ _ =>
      change (EffectAlgebra.oadd x x').map ofLeft = some zero at h
      rcases Option.map_eq_some_iff.mp h with ⟨s, hs, hs0⟩
      obtain rfl : s = 0 := ofLeft_injective (hs0.trans ofLeft_zero_cons.symm)
      exact hx0 (EffectAlgebra.eq_zero_of_oadd_eq_zero hs).1
    | _ => cases h
  | inr y hy0 _ =>
    cases v with
    | inr y' _ _ =>
      change (EffectAlgebra.oadd y y').map ofRight = some zero at h
      rcases Option.map_eq_some_iff.mp h with ⟨s, hs, hs0⟩
      obtain rfl : s = 0 := ofRight_injective (hs0.trans ofRight_zero_cons.symm)
      exact hy0 (EffectAlgebra.eq_zero_of_oadd_eq_zero hs).1
    | _ => cases h

private lemma oadd_one_eq {u w : HorizontalSumEA E₁ E₂} (h : oadd one u = some w) :
    u = zero ∧ w = one := by
  cases u with | zero => exact ⟨rfl, (Option.some.inj h).symm⟩ | _ => cases h

private lemma not_oadd_inl_ofRight {x : E₁} {hx0 : x ≠ 0} {hx1 : x ≠ 1} {u : E₂}
    {w : HorizontalSumEA E₁ E₂} (hu0 : u ≠ 0) (hu : oadd (inl x hx0 hx1) (ofRight u) = some w) :
    False := by
  rcases eq_or_ne u 1 with rfl | hu1
  · rw [ofRight_one_cons] at hu; cases hu
  · rw [ofRight_eq_inr hu0 hu1] at hu; cases hu

private lemma not_oadd_inr_ofLeft {y : E₂} {hy0 : y ≠ 0} {hy1 : y ≠ 1} {u : E₁}
    {w : HorizontalSumEA E₁ E₂} (hu0 : u ≠ 0) (hu : oadd (inr y hy0 hy1) (ofLeft u) = some w) :
    False := by
  rcases eq_or_ne u 1 with rfl | hu1
  · rw [ofLeft_one_cons] at hu; cases hu
  · rw [ofLeft_eq_inl hu0 hu1] at hu; cases hu

private lemma oadd_assoc_some (a b c z : HorizontalSumEA E₁ E₂)
    (h : (oadd b c).bind (oadd a) = some z) :
    (oadd a b).bind (oadd · c) = some z := by
  rcases eq_or_ne a zero with rfl | ha0
  · cases hbc : oadd b c with
    | none => rw [hbc] at h; cases h
    | some bc =>
      rw [hbc, Option.bind_some] at h
      obtain rfl : bc = z := Option.some.inj h
      change (some b).bind (oadd · c) = some bc
      rw [Option.bind_some, hbc]
  · rcases eq_or_ne b zero with rfl | hb0
    · cases a with
      | zero => exact absurd rfl ha0
      | one => cases c with | zero => exact h | _ => cases h
      | inl _ _ _ | inr _ _ _ =>
        change (some c).bind _ = some z at h
        change (some _).bind _ = some z
        simpa only [Option.bind_some] using h
    · rcases eq_or_ne c zero with rfl | hc0
      · rw [oadd_zero_right, Option.bind_some] at h
        cases hab : oadd a b with
        | none => rw [hab] at h; cases h
        | some _ => rw [Option.bind_some, oadd_zero_right]; exact hab.symm.trans h
      · cases a with
        | zero => exact absurd rfl ha0
        | one =>
          cases hbc : oadd b c with
          | none => rw [hbc] at h; cases h
          | some bc =>
            rw [hbc, Option.bind_some] at h
            obtain ⟨rfl, _⟩ := oadd_one_eq h
            exact absurd rfl (oadd_ne_zero hb0 hbc)
        | inl x₁ hx₁0 hx₁1 =>
          cases b with
          | zero => exact absurd rfl hb0
          | one => cases c <;> cases h
          | inl x₂ hx₂0 hx₂1 =>
            cases c with
            | zero => exact absurd rfl hc0
            | inl x₃ hx₃0 hx₃1 =>
              change ((EffectAlgebra.oadd x₂ x₃).map ofLeft).bind
                (oadd (inl x₁ hx₁0 hx₁1)) = some z at h
              cases hbc : EffectAlgebra.oadd x₂ x₃ with
              | none => rw [hbc] at h; cases h
              | some bc =>
                rw [hbc, Option.map_some, Option.bind_some] at h
                have hbc0 : bc ≠ 0 :=
                  fun h0 ↦ hx₂0 (EffectAlgebra.eq_zero_of_oadd_eq_zero (h0 ▸ hbc)).1
                have hbc1 : bc ≠ 1 := fun h1 ↦ by subst h1; rw [ofLeft_one_cons] at h; cases h
                rw [ofLeft_eq_inl hbc0 hbc1] at h
                change (EffectAlgebra.oadd x₁ bc).map ofLeft = some z at h
                rcases Option.map_eq_some_iff.mp h with ⟨w, hw, rfl⟩
                obtain ⟨ab, hab0, hab1, hab, hass⟩ := oadd_assoc_triple hx₁0 hx₃0 hbc hw
                change ((EffectAlgebra.oadd x₁ x₂).map ofLeft).bind
                  (fun u ↦ oadd u (inl x₃ hx₃0 hx₃1)) = some (ofLeft w)
                rw [hab, Option.map_some, Option.bind_some, ofLeft_eq_inl hab0 hab1]
                change (EffectAlgebra.oadd ab x₃).map ofLeft = some (ofLeft w)
                rw [hass, Option.map_some]
            | _ => cases h
          | inr y₂ hy₂0 hy₂1 =>
            cases c with
            | zero => exact absurd rfl hc0
            | inr y₃ hy₃0 hy₃1 =>
              change ((EffectAlgebra.oadd y₂ y₃).map ofRight).bind
                (oadd (inl x₁ hx₁0 hx₁1)) = some z at h
              cases hbc : EffectAlgebra.oadd y₂ y₃ with
              | none => rw [hbc] at h; cases h
              | some bc =>
                rw [hbc, Option.map_some, Option.bind_some] at h
                exact False.elim (not_oadd_inl_ofRight
                  (fun h0 ↦ hy₂0 (EffectAlgebra.eq_zero_of_oadd_eq_zero (h0 ▸ hbc)).1) h)
            | _ => cases h
        | inr y₁ hy₁0 hy₁1 =>
          cases b with
          | zero => exact absurd rfl hb0
          | one => cases c <;> cases h
          | inl x₂ hx₂0 hx₂1 =>
            cases c with
            | zero => exact absurd rfl hc0
            | inl x₃ hx₃0 hx₃1 =>
              change ((EffectAlgebra.oadd x₂ x₃).map ofLeft).bind
                (oadd (inr y₁ hy₁0 hy₁1)) = some z at h
              cases hbc : EffectAlgebra.oadd x₂ x₃ with
              | none => rw [hbc] at h; cases h
              | some bc =>
                rw [hbc, Option.map_some, Option.bind_some] at h
                exact False.elim (not_oadd_inr_ofLeft
                  (fun h0 ↦ hx₂0 (EffectAlgebra.eq_zero_of_oadd_eq_zero (h0 ▸ hbc)).1) h)
            | _ => cases h
          | inr y₂ hy₂0 hy₂1 =>
            cases c with
            | zero => exact absurd rfl hc0
            | inr y₃ hy₃0 hy₃1 =>
              change ((EffectAlgebra.oadd y₂ y₃).map ofRight).bind
                (oadd (inr y₁ hy₁0 hy₁1)) = some z at h
              cases hbc : EffectAlgebra.oadd y₂ y₃ with
              | none => rw [hbc] at h; cases h
              | some bc =>
                rw [hbc, Option.map_some, Option.bind_some] at h
                have hbc0 : bc ≠ 0 :=
                  fun h0 ↦ hy₂0 (EffectAlgebra.eq_zero_of_oadd_eq_zero (h0 ▸ hbc)).1
                have hbc1 : bc ≠ 1 := fun h1 ↦ by subst h1; rw [ofRight_one_cons] at h; cases h
                rw [ofRight_eq_inr hbc0 hbc1] at h
                change (EffectAlgebra.oadd y₁ bc).map ofRight = some z at h
                rcases Option.map_eq_some_iff.mp h with ⟨w, hw, rfl⟩
                obtain ⟨ab, hab0, hab1, hab, hass⟩ := oadd_assoc_triple hy₁0 hy₃0 hbc hw
                change ((EffectAlgebra.oadd y₁ y₂).map ofRight).bind
                  (fun u ↦ oadd u (inr y₃ hy₃0 hy₃1)) = some (ofRight w)
                rw [hab, Option.map_some, Option.bind_some, ofRight_eq_inr hab0 hab1]
                change (EffectAlgebra.oadd ab y₃).map ofRight = some (ofRight w)
                rw [hass, Option.map_some]
            | _ => cases h

private lemma oadd_bind_assoc_proof (a b c : HorizontalSumEA E₁ E₂) :
    (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a) := by
  cases hR : (oadd b c).bind (oadd a) with
  | some z => exact oadd_assoc_some a b c z hR
  | none =>
    cases hL : (oadd a b).bind (oadd · c) with
    | none => rfl
    | some z =>
      have hR' : (oadd b a).bind (oadd c) = some z := by
        simpa [oadd_comm_proof a b, oadd_comm_proof _ c] using hL
      have hL' : (oadd b c).bind (oadd a) = some z := by
        simpa [oadd_comm_proof c b, oadd_comm_proof _ a] using oadd_assoc_some c b a z hR'
      exact absurd (hR.symm.trans hL') (by simp)

private lemma oadd_ocompl_proof (a : HorizontalSumEA E₁ E₂) :
    oadd a (ocompl a) = some one := by
  cases a with
  | zero => rfl
  | one => rfl
  | inl x hx0 hx1 =>
    have hxc0 : EffectAlgebra.ocompl x ≠ 0 := fun h ↦
      hx1 (by simpa using congrArg EffectAlgebra.ocompl h)
    have hxc1 : EffectAlgebra.ocompl x ≠ 1 := fun h ↦
      hx0 (by simpa using congrArg EffectAlgebra.ocompl h)
    change oadd (inl x hx0 hx1) (ofLeft (EffectAlgebra.ocompl x)) = some one
    rw [ofLeft_eq_inl hxc0 hxc1]
    change (EffectAlgebra.oadd x (EffectAlgebra.ocompl x)).map ofLeft = some one
    rw [EffectAlgebra.oadd_ocompl, Option.map_some, ofLeft_one_cons]
  | inr y hy0 hy1 =>
    have hyc0 : EffectAlgebra.ocompl y ≠ 0 := fun h ↦
      hy1 (by simpa using congrArg EffectAlgebra.ocompl h)
    have hyc1 : EffectAlgebra.ocompl y ≠ 1 := fun h ↦
      hy0 (by simpa using congrArg EffectAlgebra.ocompl h)
    change oadd (inr y hy0 hy1) (ofRight (EffectAlgebra.ocompl y)) = some one
    rw [ofRight_eq_inr hyc0 hyc1]
    change (EffectAlgebra.oadd y (EffectAlgebra.ocompl y)).map ofRight = some one
    rw [EffectAlgebra.oadd_ocompl, Option.map_some, ofRight_one_cons]

private lemma eq_ocompl_of_oadd_eq_one_proof {a b : HorizontalSumEA E₁ E₂}
    (h : oadd a b = some one) : b = ocompl a := by
  cases a with
  | zero =>
    change some b = some one at h
    exact Option.some.inj h
  | one =>
    cases b with
    | zero => rfl
    | _ => cases h
  | inl x hx0 hx1 =>
    cases b with
    | inl z hz0 hz1 =>
      change (EffectAlgebra.oadd x z).map ofLeft = some one at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hw1⟩
      obtain rfl : w = 1 := ofLeft_injective (hw1.trans ofLeft_one_cons.symm)
      obtain rfl : z = EffectAlgebra.ocompl x := EffectAlgebra.eq_ocompl_of_oadd_eq_one hw
      exact (ofLeft_eq_inl hz0 hz1).symm
    | _ => cases h
  | inr y hy0 hy1 =>
    cases b with
    | inr z hz0 hz1 =>
      change (EffectAlgebra.oadd y z).map ofRight = some one at h
      rcases Option.map_eq_some_iff.mp h with ⟨w, hw, hw1⟩
      obtain rfl : w = 1 := ofRight_injective (hw1.trans ofRight_one_cons.symm)
      obtain rfl : z = EffectAlgebra.ocompl y := EffectAlgebra.eq_ocompl_of_oadd_eq_one hw
      exact (ofRight_eq_inr hz0 hz1).symm
    | _ => cases h

/-- Effect algebra structure on the horizontal sum `HorizontalSumEA E₁ E₂`. -/
noncomputable instance instEffectAlgebra : EffectAlgebra (HorizontalSumEA E₁ E₂) :=
  EffectAlgebra.ofCore zero one oadd ocompl
    (fun h ↦ by cases h)
    (by exact oadd_comm_proof)
    (by exact oadd_bind_assoc_proof)
    (by exact oadd_ocompl_proof)
    (by exact eq_ocompl_of_oadd_eq_one_proof)
    (fun {a} h ↦ by cases a with | zero => rfl | _ => cases h)

/-- Normalization of `HorizontalSumEA.zero` to `0`. -/
theorem zero_eq : (HorizontalSumEA.zero : HorizontalSumEA E₁ E₂) = 0 :=
  rfl

/-- Normalization of `HorizontalSumEA.one` to `1`. -/
theorem one_eq : (HorizontalSumEA.one : HorizontalSumEA E₁ E₂) = 1 :=
  rfl

/-- `ofLeft` maps `0` to `0`. -/
@[simp]
theorem ofLeft_zero : (ofLeft (0 : E₁) : HorizontalSumEA E₁ E₂) = 0 :=
  ofLeft_zero_cons

/-- `ofLeft` maps `1` to `1`. -/
@[simp]
theorem ofLeft_one : (ofLeft (1 : E₁) : HorizontalSumEA E₁ E₂) = 1 :=
  ofLeft_one_cons

/-- `ofRight` maps `0` to `0`. -/
@[simp]
theorem ofRight_zero : (ofRight (0 : E₂) : HorizontalSumEA E₁ E₂) = 0 :=
  ofRight_zero_cons

/-- `ofRight` maps `1` to `1`. -/
@[simp]
theorem ofRight_one : (ofRight (1 : E₂) : HorizontalSumEA E₁ E₂) = 1 :=
  ofRight_one_cons

/-- `ofLeft x = 0` iff `x = 0`. -/
@[simp]
theorem ofLeft_eq_zero_iff {x : E₁} : (ofLeft x : HorizontalSumEA E₁ E₂) = 0 ↔ x = 0 := by
  rw [← ofLeft_zero (E₁ := E₁) (E₂ := E₂), ofLeft_inj]

/-- `ofLeft x = 1` iff `x = 1`. -/
@[simp]
theorem ofLeft_eq_one_iff {x : E₁} : (ofLeft x : HorizontalSumEA E₁ E₂) = 1 ↔ x = 1 := by
  rw [← ofLeft_one (E₁ := E₁) (E₂ := E₂), ofLeft_inj]

/-- `ofRight y = 0` iff `y = 0`. -/
@[simp]
theorem ofRight_eq_zero_iff {y : E₂} : (ofRight y : HorizontalSumEA E₁ E₂) = 0 ↔ y = 0 := by
  rw [← ofRight_zero (E₁ := E₁) (E₂ := E₂), ofRight_inj]

/-- `ofRight y = 1` iff `y = 1`. -/
@[simp]
theorem ofRight_eq_one_iff {y : E₂} : (ofRight y : HorizontalSumEA E₁ E₂) = 1 ↔ y = 1 := by
  rw [← ofRight_one (E₁ := E₁) (E₂ := E₂), ofRight_inj]

/-- Identification of `EffectAlgebra.oadd` with `HorizontalSumEA.oadd`. -/
theorem oadd_eq (u v : HorizontalSumEA E₁ E₂) :
    EffectAlgebra.oadd u v = oadd u v :=
  rfl

/-- Identification of `EffectAlgebra.ocompl` with `HorizontalSumEA.ocompl`. -/
theorem ocompl_eq (u : HorizontalSumEA E₁ E₂) :
    EffectAlgebra.ocompl u = ocompl u :=
  rfl

private lemma oadd_one_left_eq_none {E : Type*} [EffectAlgebra E] {y : E} (hy0 : y ≠ 0) :
    EffectAlgebra.oadd (1 : E) y = none := by
  cases hy : EffectAlgebra.oadd (1 : E) y with
  | none => rfl
  | some _ => rw [EffectAlgebra.one_oadd_eq_some_iff] at hy; exact absurd hy.1 hy0

private lemma oadd_one_right_eq_none {E : Type*} [EffectAlgebra E] {x : E} (hx0 : x ≠ 0) :
    EffectAlgebra.oadd x (1 : E) = none := by
  rw [EffectAlgebra.oadd_comm, oadd_one_left_eq_none hx0]

/-- `ofLeft` preserves partial orthogonal addition. -/
@[simp]
theorem oadd_ofLeft (x y : E₁) :
    EffectAlgebra.oadd (ofLeft x : HorizontalSumEA E₁ E₂) (ofLeft y) =
      (EffectAlgebra.oadd x y).map ofLeft := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ofLeft_zero, EffectAlgebra.zero_oadd, EffectAlgebra.zero_oadd, Option.map_some]
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [ofLeft_zero, EffectAlgebra.oadd_zero, EffectAlgebra.oadd_zero, Option.map_some]
    · rcases eq_or_ne x 1 with rfl | hx1
      · rw [ofLeft_one, oadd_one_left_eq_none hy0, Option.map_none]
        rcases eq_or_ne y 1 with rfl | hy1
        · rw [ofLeft_one]; rfl
        · rw [ofLeft_eq_inl hy0 hy1]; rfl
      · rcases eq_or_ne y 1 with rfl | hy1
        · rw [ofLeft_one, oadd_one_right_eq_none hx0, Option.map_none, ofLeft_eq_inl hx0 hx1]; rfl
        · rw [ofLeft_eq_inl hx0 hx1, ofLeft_eq_inl hy0 hy1]; rfl

/-- `ofRight` preserves partial orthogonal addition. -/
@[simp]
theorem oadd_ofRight (x y : E₂) :
    EffectAlgebra.oadd (ofRight x : HorizontalSumEA E₁ E₂) (ofRight y) =
      (EffectAlgebra.oadd x y).map ofRight := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ofRight_zero, EffectAlgebra.zero_oadd, EffectAlgebra.zero_oadd, Option.map_some]
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [ofRight_zero, EffectAlgebra.oadd_zero, EffectAlgebra.oadd_zero, Option.map_some]
    · rcases eq_or_ne x 1 with rfl | hx1
      · rw [ofRight_one, oadd_one_left_eq_none hy0, Option.map_none]
        rcases eq_or_ne y 1 with rfl | hy1
        · rw [ofRight_one]; rfl
        · rw [ofRight_eq_inr hy0 hy1]; rfl
      · rcases eq_or_ne y 1 with rfl | hy1
        · rw [ofRight_one, oadd_one_right_eq_none hx0, Option.map_none, ofRight_eq_inr hx0 hx1]; rfl
        · rw [ofRight_eq_inr hx0 hx1, ofRight_eq_inr hy0 hy1]; rfl

/-- Non-zero elements from opposite summands are not orthogonal (`oadd = none`). -/
theorem oadd_ofLeft_ofRight {x : E₁} {y : E₂} (hx : x ≠ 0) (hy : y ≠ 0) :
    EffectAlgebra.oadd (ofLeft x : HorizontalSumEA E₁ E₂) (ofRight y) = none := by
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [ofLeft_one, EffectAlgebra.oadd_eq_none_iff, EffectAlgebra.orth_one_left_iff,
      ofRight_eq_zero_iff]
    exact hy
  · rcases eq_or_ne y 1 with rfl | hy1
    · rw [ofRight_one, EffectAlgebra.oadd_eq_none_iff, EffectAlgebra.orth_one_right_iff,
        ofLeft_eq_zero_iff]
      exact hx
    · rw [ofLeft_eq_inl hx hx1, ofRight_eq_inr hy hy1]
      rfl

/-- Non-zero elements from opposite summands are not orthogonal (`oadd = none`). -/
theorem oadd_ofRight_ofLeft {y : E₂} {x : E₁} (hy : y ≠ 0) (hx : x ≠ 0) :
    EffectAlgebra.oadd (ofRight y : HorizontalSumEA E₁ E₂) (ofLeft x) = none := by
  rw [EffectAlgebra.oadd_comm, oadd_ofLeft_ofRight hx hy]

/-- `ofLeft` preserves orthosupplementation. -/
@[simp]
theorem ocompl_ofLeft (x : E₁) :
    EffectAlgebra.ocompl (ofLeft x : HorizontalSumEA E₁ E₂) =
      ofLeft (EffectAlgebra.ocompl x) := by
  symm
  apply EffectAlgebra.eq_ocompl_of_oadd_eq_one
  rw [oadd_ofLeft, EffectAlgebra.oadd_ocompl, Option.map_some, ofLeft_one]

/-- `ofRight` preserves orthosupplementation. -/
@[simp]
theorem ocompl_ofRight (x : E₂) :
    EffectAlgebra.ocompl (ofRight x : HorizontalSumEA E₁ E₂) =
      ofRight (EffectAlgebra.ocompl x) := by
  symm
  apply EffectAlgebra.eq_ocompl_of_oadd_eq_one
  rw [oadd_ofRight, EffectAlgebra.oadd_ocompl, Option.map_some, ofRight_one]

private lemma ofLeft_ne_inr {x : E₁} {y : E₂} {hy0 : y ≠ 0} {hy1 : y ≠ 1} :
    (ofLeft x : HorizontalSumEA E₁ E₂) ≠ inr y hy0 hy1 := by
  rcases eq_or_ne x 0 with rfl | h0 <;>
    [rw [ofLeft_zero]; rcases eq_or_ne x 1 with rfl | h1 <;>
      [rw [ofLeft_one]; rw [ofLeft_eq_inl h0 h1]]] <;> exact fun h ↦ by cases h

private lemma ofRight_ne_inl {y : E₂} {x : E₁} {hx0 : x ≠ 0} {hx1 : x ≠ 1} :
    (ofRight y : HorizontalSumEA E₁ E₂) ≠ inl x hx0 hx1 := by
  rcases eq_or_ne y 0 with rfl | h0 <;>
    [rw [ofRight_zero]; rcases eq_or_ne y 1 with rfl | h1 <;>
      [rw [ofRight_one]; rw [ofRight_eq_inr h0 h1]]] <;> exact fun h ↦ by cases h

/-- `ofLeft` is an order embedding. -/
@[simp]
theorem ofLeft_le_iff {x y : E₁} :
    (ofLeft x : HorizontalSumEA E₁ E₂) ≤ ofLeft y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (EffectAlgebra.le_iff_exists_oadd _ _).mp h with ⟨c, hc⟩
    cases c with
    | zero =>
      rw [zero_eq, EffectAlgebra.oadd_zero] at hc
      exact le_of_eq (ofLeft_injective (Option.some.inj hc))
    | one =>
      rw [one_eq, EffectAlgebra.oadd_one_eq_some_iff] at hc
      rw [ofLeft_injective (hc.1.trans ofLeft_zero.symm)]
      exact EffectAlgebra.zero_le y
    | inl z hz0 hz1 =>
      rw [← ofLeft_eq_inl hz0 hz1, oadd_ofLeft] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨_, hw, hwy⟩
      exact (EffectAlgebra.le_iff_exists_oadd x y).mpr ⟨z, (ofLeft_injective hwy) ▸ hw⟩
    | inr _ _ _ =>
      exfalso
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [ofLeft_zero, EffectAlgebra.zero_oadd] at hc
        exact ofLeft_ne_inr (Option.some.inj hc).symm
      · rcases eq_or_ne x 1 with rfl | hx1
        · rw [ofLeft_one, EffectAlgebra.one_oadd_eq_some_iff] at hc; cases hc.1
        · rw [ofLeft_eq_inl hx0 hx1] at hc; cases hc
  · obtain ⟨c, hc⟩ := (EffectAlgebra.le_iff_exists_oadd x y).mp h
    exact (EffectAlgebra.le_iff_exists_oadd _ _).mpr
      ⟨ofLeft c, by rw [oadd_ofLeft, hc, Option.map_some]⟩

/-- `ofRight` is an order embedding. -/
@[simp]
theorem ofRight_le_iff {x y : E₂} :
    (ofRight x : HorizontalSumEA E₁ E₂) ≤ ofRight y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (EffectAlgebra.le_iff_exists_oadd _ _).mp h with ⟨c, hc⟩
    cases c with
    | zero =>
      rw [zero_eq, EffectAlgebra.oadd_zero] at hc
      exact le_of_eq (ofRight_injective (Option.some.inj hc))
    | one =>
      rw [one_eq, EffectAlgebra.oadd_one_eq_some_iff] at hc
      rw [ofRight_injective (hc.1.trans ofRight_zero.symm)]
      exact EffectAlgebra.zero_le y
    | inl _ _ _ =>
      exfalso
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [ofRight_zero, EffectAlgebra.zero_oadd] at hc
        exact ofRight_ne_inl (Option.some.inj hc).symm
      · rcases eq_or_ne x 1 with rfl | hx1
        · rw [ofRight_one, EffectAlgebra.one_oadd_eq_some_iff] at hc; cases hc.1
        · rw [ofRight_eq_inr hx0 hx1] at hc; cases hc
    | inr z hz0 hz1 =>
      rw [← ofRight_eq_inr hz0 hz1, oadd_ofRight] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨_, hw, hwy⟩
      exact (EffectAlgebra.le_iff_exists_oadd x y).mpr ⟨z, (ofRight_injective hwy) ▸ hw⟩
  · obtain ⟨c, hc⟩ := (EffectAlgebra.le_iff_exists_oadd x y).mp h
    exact (EffectAlgebra.le_iff_exists_oadd _ _).mpr
      ⟨ofRight c, by rw [oadd_ofRight, hc, Option.map_some]⟩

/-- Every element of `HorizontalSumEA E₁ E₂` lies in the range of `ofLeft` or `ofRight`. -/
theorem eq_ofLeft_or_ofRight (u : HorizontalSumEA E₁ E₂) :
    (∃ x : E₁, u = ofLeft x) ∨ (∃ y : E₂, u = ofRight y) := by
  cases u with
  | zero => exact Or.inl ⟨0, ofLeft_zero.symm⟩
  | one => exact Or.inl ⟨1, ofLeft_one.symm⟩
  | inl x hx0 hx1 => exact Or.inl ⟨x, (ofLeft_eq_inl hx0 hx1).symm⟩
  | inr y hy0 hy1 => exact Or.inr ⟨y, (ofRight_eq_inr hy0 hy1).symm⟩

private lemma not_ofRight_le_ofLeft {x : E₁} {y : E₂}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ ((ofRight y : HorizontalSumEA E₁ E₂) ≤ ofLeft x) := by
  rw [ofRight_eq_inr hy0 hy1, ofLeft_eq_inl hx0 hx1, EffectAlgebra.le_iff_exists_oadd]
  rintro ⟨w, hw⟩
  cases w with
  | zero => rw [zero_eq, EffectAlgebra.oadd_zero] at hw; cases hw
  | one => rw [one_eq, EffectAlgebra.oadd_one_eq_some_iff] at hw; cases hw.1
  | inl _ _ _ => cases hw
  | inr z _ _ =>
    change (EffectAlgebra.oadd y z).map ofRight = some (inl x hx0 hx1) at hw
    exact ofRight_ne_inl (Option.map_eq_some_iff.mp hw).choose_spec.2

private lemma not_ofLeft_le_ofRight {x : E₁} {y : E₂}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ ((ofLeft x : HorizontalSumEA E₁ E₂) ≤ ofRight y) := by
  rw [ofLeft_eq_inl hx0 hx1, ofRight_eq_inr hy0 hy1, EffectAlgebra.le_iff_exists_oadd]
  rintro ⟨w, hw⟩
  cases w with
  | zero => rw [zero_eq, EffectAlgebra.oadd_zero] at hw; cases hw
  | one => rw [one_eq, EffectAlgebra.oadd_one_eq_some_iff] at hw; cases hw.1
  | inl z _ _ =>
    change (EffectAlgebra.oadd x z).map ofLeft = some (inr y hy0 hy1) at hw
    exact ofLeft_ne_inr (Option.map_eq_some_iff.mp hw).choose_spec.2
  | inr _ _ _ => cases hw

private lemma not_one_le_and_ocompl {E : Type*} [EffectAlgebra E] {x : E}
    (h1 : 1 ≤ x) (h2 : 1 ≤ EffectAlgebra.ocompl x) : False := by
  rw [EffectAlgebra.one_le_iff] at h1 h2
  rw [h1, EffectAlgebra.ocompl_one] at h2
  exact EffectAlgebra.zero_ne_one h2

/-- An element `ofLeft x` is sharp in `HorizontalSumEA E₁ E₂` iff `x` is sharp in `E₁`. -/
@[simp]
theorem isSharp_ofLeft_iff {x : E₁} :
    EffectAlgebra.IsSharp (ofLeft x : HorizontalSumEA E₁ E₂) ↔ EffectAlgebra.IsSharp x := by
  refine ⟨fun h y hyx hyxc ↦ ?_, fun h u hu1 hu2 ↦ ?_⟩
  · have hu := h (ofLeft_le_iff.mpr hyx)
      (by rw [ocompl_ofLeft]; exact ofLeft_le_iff.mpr hyxc)
    exact ofLeft_injective (hu.trans ofLeft_zero.symm)
  · rcases eq_ofLeft_or_ofRight u with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [ocompl_ofLeft] at hu2
      rw [h (ofLeft_le_iff.mp hu1) (ofLeft_le_iff.mp hu2), ofLeft_zero]
    · rcases eq_or_ne y 0 with rfl | hy0
      · exact ofRight_zero
      · rcases eq_or_ne y 1 with rfl | hy1
        · rw [ofRight_one] at hu1 hu2
          exact False.elim (not_one_le_and_ocompl hu1 hu2)
        · exfalso
          rcases eq_or_ne x 0 with rfl | hx0
          · rw [ofLeft_zero, EffectAlgebra.le_zero_iff, ofRight_eq_inr hy0 hy1] at hu1; cases hu1
          · rcases eq_or_ne x 1 with rfl | hx1
            · rw [ocompl_ofLeft, EffectAlgebra.ocompl_one, ofLeft_zero,
                EffectAlgebra.le_zero_iff, ofRight_eq_inr hy0 hy1] at hu2; cases hu2
            · exact not_ofRight_le_ofLeft hx0 hx1 hy0 hy1 hu1

/-- An element `ofRight y` is sharp in `HorizontalSumEA E₁ E₂` iff `y` is sharp in `E₂`. -/
@[simp]
theorem isSharp_ofRight_iff {y : E₂} :
    EffectAlgebra.IsSharp (ofRight y : HorizontalSumEA E₁ E₂) ↔ EffectAlgebra.IsSharp y := by
  refine ⟨fun h z hzy hzyc ↦ ?_, fun h u hu1 hu2 ↦ ?_⟩
  · have hu := h (ofRight_le_iff.mpr hzy)
      (by rw [ocompl_ofRight]; exact ofRight_le_iff.mpr hzyc)
    exact ofRight_injective (hu.trans ofRight_zero.symm)
  · rcases eq_ofLeft_or_ofRight u with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact ofLeft_zero
      · rcases eq_or_ne z 1 with rfl | hz1
        · rw [ofLeft_one] at hu1 hu2
          exact False.elim (not_one_le_and_ocompl hu1 hu2)
        · exfalso
          rcases eq_or_ne y 0 with rfl | hy0
          · rw [ofRight_zero, EffectAlgebra.le_zero_iff, ofLeft_eq_inl hz0 hz1] at hu1; cases hu1
          · rcases eq_or_ne y 1 with rfl | hy1
            · rw [ocompl_ofRight, EffectAlgebra.ocompl_one, ofRight_zero,
                EffectAlgebra.le_zero_iff, ofLeft_eq_inl hz0 hz1] at hu2; cases hu2
            · exact not_ofLeft_le_ofRight hz0 hz1 hy0 hy1 hu1
    · rw [ocompl_ofRight] at hu2
      rw [h (ofRight_le_iff.mp hu1) (ofRight_le_iff.mp hu2), ofRight_zero]

/-- Characterization of sharp elements in the horizontal sum of two ordered-ring unit intervals
`Set.Icc (0 : R) 1`: only `0` and `1` are sharp. -/
theorem isSharp_icc_sum_iff {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    EffectAlgebra.IsSharp u ↔ u = 0 ∨ u = 1 := by
  rcases eq_ofLeft_or_ofRight u with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [isSharp_ofLeft_iff, EffectAlgebra.isSharp_icc_iff, ofLeft_eq_zero_iff, ofLeft_eq_one_iff]
  · rw [isSharp_ofRight_iff, EffectAlgebra.isSharp_icc_iff, ofRight_eq_zero_iff, ofRight_eq_one_iff]

end Embeddings

end HorizontalSumEA

end QuantumLogic
