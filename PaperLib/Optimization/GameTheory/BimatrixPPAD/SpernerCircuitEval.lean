module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.SpernerCircuit

/-!
# Semantic Evaluation of the 2D Signed-Bank Sperner Circuit

This module proves `spernerCircuit_eval`, establishing that `spernerCircuit I` computes the exact
two indicator bits `(graphColor = 1, graphColor = 2)` of the signed-bank Sperner coloring on
`{0, ..., 2 ^ (I.dim + 5) - 1} ^ 2`.

## Main declarations

- `packXYBits`: packs the `2 * (n + 5)` LSB-first bits of `(x, y)`.
- `spernerCircuit_eval`: main semantic correctness theorem for `spernerCircuit I`.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability

/-! ### Bit-Decomposition Input Vector and Main Semantic Theorem -/

/-- Packs the `m = n + 5` LSB-first bits of `x` followed by the `m` LSB-first bits of `y` into
`Fin (2 * (n + 5)) → Bool`. -/
def packXYBits (n x y : ℕ) : Fin (2 * (n + 5)) → Bool := fun j ↦
  if j.1 < n + 5 then x.testBit j.1 else y.testBit (j.1 - (n + 5))

/-- Definitional formula for `packXYBits`. -/
theorem packXYBits_def (n x y : ℕ) (j : Fin (2 * (n + 5))) :
    packXYBits n x y j =
      if j.1 < n + 5 then x.testBit j.1 else y.testBit (j.1 - (n + 5)) := by rfl

/-- Packing `(0, 0)` yields the all-`false` input vector. -/
@[simp] theorem packXYBits_zero (n : ℕ) (j : Fin (2 * (n + 5))) :
    packXYBits n 0 0 j = false := by
  rw [packXYBits_def]; split_ifs <;> simp

private lemma flags4_of_mod16 {x : ℕ} {fv : Fin 30 → Bool} {off : ℕ} (hoff : off + 4 ≤ 30)
    (h : ∀ j (hj : j < 4), fv ⟨off + j, by omega⟩ = x.testBit j) :
    flags4 fv off hoff = x % 16 := by
  rw [flags4_def]
  have h0 := h 0 (by decide); simp only [add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  have h16 := Nat.mod_lt x (by decide : 0 < 16)
  have hdiv : ∀ k < 4, (x / 2 ^ k) % 2 = ((x % 16) / 2 ^ k) % 2 := by
    intro k hk
    have hdvd : 2 ^ k * 2 ∣ 16 := by
      interval_cases k <;> decide
    have hq := Nat.div_add_mod x 16
    obtain ⟨c, hc⟩ := hdvd
    have h1 : x / 2 ^ k = (x % 16) / 2 ^ k + (2 * c) * (x / 16) := by
      have : x = x % 16 + 2 ^ k * ((2 * c) * (x / 16)) := by
        have : 16 = 2 ^ k * (2 * c) := by linarith
        nlinarith
      conv_lhs => rw [this]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    rw [h1, show (2 * c) * (x / 16) = 2 * (c * (x / 16)) by ring, Nat.add_mul_mod_self_left]
  rw [hdiv 0 (by decide), hdiv 1 (by decide), hdiv 2 (by decide), hdiv 3 (by decide)]
  set r := x % 16
  interval_cases r <;> decide

private lemma testBit_div16_mod {n x i : ℕ} (hi : i < n) :
    ((x / 16) % 2 ^ n).testBit i = x.testBit (4 + i) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  rw [show 16 * 2 ^ i = 2 ^ (4 + i) by rw [pow_add]; ring]

private lemma testBit_top {n x : ℕ} (hx : x < 2 ^ (n + 5)) :
    x.testBit (n + 4) = decide (2 ^ (n + 4) ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (n + 5) = 2 ^ (n + 4) * 2 := by rw [pow_succ]
  have hlt : x / 2 ^ (n + 4) < 2 := Nat.div_lt_of_lt_mul (by omega)
  by_cases hge : 2 ^ (n + 4) ≤ x
  · have hq : x / 2 ^ (n + 4) = 1 := by
      have := Nat.div_pos hge (Nat.two_pow_pos (n + 4)); omega
    simp [hge, hq]
  · have hq : x / 2 ^ (n + 4) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

private lemma evalCircuitNat_lt {n : ℕ} (C : MultiCircuit n n) (a : ℕ) :
    evalCircuitNat C a < 2 ^ n := by
  rw [evalCircuitNat_def]; exact bitsToNat_lt n _

private lemma evalCircuitNat_testBit {n : ℕ} (C : MultiCircuit n n) {a : ℕ} (_ha : a < 2 ^ n)
    (i : Fin n) :
    (evalCircuitNat C a).testBit i.1 = C.eval (fun j : Fin n ↦ a.testBit j.1) i := by
  rw [evalCircuitNat_def, ← natToBits_def, natToBits_bitsToNat]
  congr 1; funext j; exact natToBits_def n a j

private lemma finalColorSpec_eq_graphColor {n x y : ℕ} {P S : ℕ → ℕ}
    (hn : 1 ≤ n) (hx : x < 2 ^ (n + 5)) (hy : y < 2 ^ (n + 5))
    (hP : ∀ u, P u < 2 ^ n) (hS : ∀ u, S u < 2 ^ n) :
    let xLo := (x / 16) % 2 ^ n
    let yLo := (y / 16) % 2 ^ n
    let X := decMod n xLo
    let Y := decMod n yLo
    let S0 := S 0; let PS0 := P S0; let SY := S Y; let PSY := P SY; let PX := P X; let SPX := S PX
    let fv : Fin 30 → Bool := fun j ↦ match j.1 with
      | 0 => x.testBit 0 | 1 => x.testBit 1 | 2 => x.testBit 2 | 3 => x.testBit 3
      | 4 => y.testBit 0 | 5 => y.testBit 1 | 6 => y.testBit 2 | 7 => y.testBit 3
      | 8 => x.testBit (n + 4) | 9 => y.testBit (n + 4)
      | 10 => decide (xLo = 0) | 11 => decide (yLo = 0) | 12 => decide (X = 0)
      | 13 => decide (S0 = 0) | 14 => decide (PS0 = 0) | 15 => decide (SY = 0)
      | 16 => decide (xLo = 2 ^ n - 1) | 17 => decide (yLo = 2 ^ n - 1)
      | 18 => decide (SY = Y) | 19 => decide (PSY = Y) | 20 => decide (PX = X)
      | 21 => decide (SPX = X) | 22 => decide (X = Y) | 23 => decide (SY = X)
      | 24 => decide (Y < X) | 25 => decide (X < SY) | 26 => decide (SY < X)
      | 27 => decide (X < PX) | 28 => decide (PX < Y) | _ => decide (Y < PX)
    finalColorSpec fv = graphColor (2 ^ n) P S (2 ^ (n + 5) - 1) (x, y) := by
  intro xLo yLo X Y S0 PS0 SY PSY PX SPX fv
  have hS0 : S0 < 2 ^ n := hS 0
  have hSY : SY < 2 ^ n := hS Y
  have hPX : PX < 2 ^ n := hP X
  have hdx : flags4 fv 0 (by omega) = x % 16 :=
    flags4_of_mod16 (by omega) fun j hj ↦ by interval_cases j <;> rfl
  have hdy : flags4 fv 4 (by omega) = y % 16 :=
    flags4_of_mod16 (by omega) fun j hj ↦ by interval_cases j <;> rfl
  have hxTop : fv ⟨8, by omega⟩ = decide (2 ^ (n + 4) ≤ x) := testBit_top hx
  have hyTop : fv ⟨9, by omega⟩ = decide (2 ^ (n + 4) ≤ y) := testBit_top hy
  have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hpow4 : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [pow_add]; ring
  have hpow5 : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [pow_add]; ring
  have hxDiv : x / 16 = xLo + (if 2 ^ (n + 4) ≤ x then 2 ^ n else 0) := by
    have hdiv_lt : x / 16 < 2 * 2 ^ n := by omega
    by_cases hge : 2 ^ (n + 4) ≤ x
    · have hq : 2 ^ n ≤ x / 16 := by omega
      have hmod : (x / 16) % 2 ^ n = x / 16 - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
      simp [hge, xLo, hmod]; omega
    · have hq : x / 16 < 2 ^ n := by omega
      simp [hge, xLo, Nat.mod_eq_of_lt hq]
  have hyDiv : y / 16 = yLo + (if 2 ^ (n + 4) ≤ y then 2 ^ n else 0) := by
    have hdiv_lt : y / 16 < 2 * 2 ^ n := by omega
    by_cases hge : 2 ^ (n + 4) ≤ y
    · have hq : 2 ^ n ≤ y / 16 := by omega
      have hmod : (y / 16) % 2 ^ n = y / 16 - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
      simp [hge, yLo, hmod]; omega
    · have hq : y / 16 < 2 ^ n := by omega
      simp [hge, yLo, Nat.mod_eq_of_lt hq]
  have hxEq : x = x % 16 + 16 * (x / 16) := by omega
  have hyEq : y = y % 16 + 16 * (y / 16) := by omega
  have hXIs0 : (decide (x % 16 = 0) && decide (xLo = 0) && !decide (2 ^ (n + 4) ≤ x)) =
      decide (x = 0) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hxDiv <;> omega
  have hYIs0 : (decide (y % 16 = 0) && decide (yLo = 0) && !decide (2 ^ (n + 4) ≤ y)) =
      decide (y = 0) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hyDiv <;> omega
  have hXIsM : (decide (x % 16 = 15) && decide (xLo = 2 ^ n - 1) && decide (2 ^ (n + 4) ≤ x)) =
      decide (x = 2 ^ (n + 5) - 1) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs at hxDiv <;> omega
  have hYIsM : (decide (y % 16 = 15) && decide (yLo = 2 ^ n - 1) && decide (2 ^ (n + 4) ≤ y)) =
      decide (y = 2 ^ (n + 5) - 1) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs at hyDiv <;> omega
  have hInBoxX : ((decide (2 ^ (n + 4) ≤ x) && decide (xLo = 0)) ||
      (!decide (2 ^ (n + 4) ≤ x) && !decide (xLo = 0))) =
      decide (16 ≤ x ∧ x < 16 * (2 ^ n + 1)) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hxDiv <;> omega
  have hInBoxY : ((decide (2 ^ (n + 4) ≤ y) && decide (yLo = 0)) ||
      (!decide (2 ^ (n + 4) ≤ y) && !decide (yLo = 0))) =
      decide (16 ≤ y ∧ y < 16 * (2 ^ n + 1)) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hyDiv <;> omega
  have hHo0 : (!decide (S0 = 0) && decide (PS0 = 0)) = activeOut (2 ^ n) P S 0 := by
    rw [activeOut_def, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hS0, h1, h1, h2⟩
    · rintro ⟨_, _, h1, h2⟩; exact ⟨h1, h2⟩
  have hHo : (!decide (SY = Y) && !decide (SY = 0) && decide (PSY = Y)) =
      activeOut (2 ^ n) P S Y := by
    rw [activeOut_def, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨hSY, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hHi : (!decide (PX = X) && !decide (X = 0) && decide (SPX = X)) =
      activeIn (2 ^ n) P S X := by
    rw [activeIn_def, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨hPX, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hX_box : 16 ≤ x ∧ x < 16 * (2 ^ n + 1) → X = x / 16 - 1 := by
    intro hbx; dsimp only [X]; rw [decMod_def]; split_ifs at hxDiv ⊢ <;> omega
  have hY_box : 16 ≤ y ∧ y < 16 * (2 ^ n + 1) → Y = y / 16 - 1 := by
    intro hby; dsimp only [Y]; rw [decMod_def]; split_ifs at hyDiv ⊢ <;> omega
  have hxHi0 : (!decide (2 ^ (n + 4) ≤ x) && decide (xLo = 0)) = decide (x < 16) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hxDiv <;> omega
  have hyHi0 : (!decide (2 ^ (n + 4) ≤ y) && decide (yLo = 0)) = decide (y < 16) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]; split_ifs at hyDiv <;> omega
  have hxHi1 : (decide (16 ≤ x ∧ x < 16 * (2 ^ n + 1)) && decide (X = 0)) =
      decide (16 ≤ x ∧ x < 32) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hbx, hX0⟩; have := hX_box hbx; omega
    · intro h16; have hbx : 16 ≤ x ∧ x < 16 * (2 ^ n + 1) := by omega
      exact ⟨hbx, by have := hX_box hbx; omega⟩
  rw [finalColorSpec_def]
  rw [hdx, hdy, hxTop, hyTop]
  change (let xIs0 := decide (x % 16 = 0) && decide (xLo = 0) && !decide (2 ^ (n + 4) ≤ x)
    let yIs0 := decide (y % 16 = 0) && decide (yLo = 0) && !decide (2 ^ (n + 4) ≤ y)
    let xIsM := decide (x % 16 = 15) && decide (xLo = 2 ^ n - 1) && decide (2 ^ (n + 4) ≤ x)
    let yIsM := decide (y % 16 = 15) && decide (yLo = 2 ^ n - 1) && decide (2 ^ (n + 4) ≤ y)
    let ho0 := !decide (S0 = 0) && decide (PS0 = 0)
    let ho := !decide (SY = Y) && !decide (SY = 0) && decide (PSY = Y)
    let hi := !decide (PX = X) && !decide (X = 0) && decide (SPX = X)
    let inBoxX := (decide (2 ^ (n + 4) ≤ x) && decide (xLo = 0)) ||
                  (!decide (2 ^ (n + 4) ≤ x) && !decide (xLo = 0))
    let inBoxY := (decide (2 ^ (n + 4) ≤ y) && decide (yLo = 0)) ||
                  (!decide (2 ^ (n + 4) ≤ y) && !decide (yLo = 0))
    if xIs0 || yIs0 || xIsM || yIsM then
      if yIs0 then 2 else if xIs0 then 1 else 0
    else if inBoxX && inBoxY then
      let k := if decide (X = Y) then
        tileKindDiag ho0 ho hi (decide (X < SY)) (decide (X < PX)) (decide (X = 0))
      else
        tileKindOff ho hi (decide (SY = X)) (decide (Y < X)) (decide (X < SY))
          (decide (SY < X)) (decide (PX < Y)) (decide (Y < PX))
      tileColor k (x % 16) (y % 16)
    else
      let xHi0 := !decide (2 ^ (n + 4) ≤ x) && decide (xLo = 0)
      let yHi0 := !decide (2 ^ (n + 4) ≤ y) && decide (yLo = 0)
      let xHi1 := inBoxX && decide (X = 0)
      if ho0 then
        if yHi0 && decide (y % 16 = 1) && (xHi0 || (xHi1 && decide (x % 16 ≤ 7))) then 1
        else if yHi0 && decide (y % 16 = 1) && xHi1 && decide (x % 16 = 8) then 2
        else if yHi0 && decide (2 ≤ y % 16) && xHi1 && decide (x % 16 = 7) then 1
        else if yHi0 && decide (2 ≤ y % 16) && xHi1 && decide (x % 16 = 8) then 2
        else 0
      else 0) = _
  dsimp only
  rw [hXIs0, hYIs0, hXIsM, hYIsM, hHo0, hHo, hHi, hInBoxX, hInBoxY, hxHi0, hyHi0, hxHi1,
    graphColor_def]
  by_cases hbdy : x = 0 ∨ y = 0 ∨ x = 2 ^ (n + 5) - 1 ∨ y = 2 ^ (n + 5) - 1
  · have hb : (decide (x = 0) || decide (y = 0) || decide (x = 2 ^ (n + 5) - 1) ||
        decide (y = 2 ^ (n + 5) - 1)) = true := by
      rcases hbdy with h | h | h | h <;> simp [h]
    simp only [hb, hbdy, ↓reduceIte]
    rw [boundaryColor_def]
    by_cases hy0 : y = 0
    · simp [hy0]
    · by_cases hx0 : x = 0 <;> simp [hy0, hx0]
  · have hx0 : x ≠ 0 := fun h ↦ hbdy (Or.inl h)
    have hy0 : y ≠ 0 := fun h ↦ hbdy (Or.inr (Or.inl h))
    have hxM : x ≠ 2 ^ (n + 5) - 1 := fun h ↦ hbdy (Or.inr (Or.inr (Or.inl h)))
    have hyM : y ≠ 2 ^ (n + 5) - 1 := fun h ↦ hbdy (Or.inr (Or.inr (Or.inr h)))
    have hb : (decide (x = 0) || decide (y = 0) || decide (x = 2 ^ (n + 5) - 1) ||
        decide (y = 2 ^ (n + 5) - 1)) = false := by
      simp [hx0, hy0, hxM, hyM]
    simp only [hb, hbdy, Bool.false_eq_true, ↓reduceIte]
    rw [graphInteriorColor_def]
    by_cases hbox : 16 ≤ x ∧ x < 16 * (2 ^ n + 1) ∧ 16 ≤ y ∧ y < 16 * (2 ^ n + 1)
    · have hboxB : (decide (16 ≤ x ∧ x < 16 * (2 ^ n + 1)) &&
          decide (16 ≤ y ∧ y < 16 * (2 ^ n + 1))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hbox.1, hbox.2.1⟩, hbox.2.2⟩
      rw [hboxB]
      simp only [hbox, ↓reduceIte]
      rw [tileKind_def]
      have hXe : X = x / 16 - 1 := hX_box ⟨hbox.1, hbox.2.1⟩
      have hYe : Y = y / 16 - 1 := hY_box hbox.2.2
      rw [← hXe, ← hYe]
      by_cases hxy : X = Y <;> simp [hxy, SY, PX]
    · have hboxB : (decide (16 ≤ x ∧ x < 16 * (2 ^ n + 1)) &&
          decide (16 ≤ y ∧ y < 16 * (2 ^ n + 1))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : 16 ≤ x ∧ x < 16 * (2 ^ n + 1)
        · exact Or.inr fun h2 ↦ hbox ⟨h1.1, h1.2, h2.1, h2.2⟩
        · exact Or.inl h1
      rw [hboxB]
      simp only [hbox, Bool.false_eq_true, ↓reduceIte]
      rw [marginTailColor_def]
      cases activeOut (2 ^ n) P S 0
      · simp
      · simp only [↓reduceIte]
        have hc1 : (decide (y < 16) && decide (y % 16 = 1) &&
            (decide (x < 16) || (decide (16 ≤ x ∧ x < 32) && decide (x % 16 ≤ 7)))) =
            decide (y = 1 ∧ x ≤ 23) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          omega
        have hc2 : (decide (y < 16) && decide (y % 16 = 1) &&
            decide (16 ≤ x ∧ x < 32) && decide (x % 16 = 8)) =
            decide (y = 1 ∧ x = 24) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have hc3 : (decide (y < 16) && decide (2 ≤ y % 16) &&
            decide (16 ≤ x ∧ x < 32) && decide (x % 16 = 7)) =
            decide (2 ≤ y ∧ y < 16 ∧ x = 23) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have hc4 : (decide (y < 16) && decide (2 ≤ y % 16) &&
            decide (16 ≤ x ∧ x < 32) && decide (x % 16 = 8)) =
            decide (2 ≤ y ∧ y < 16 ∧ x = 24) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [hc1, hc2, hc3, hc4]
        simp only [decide_eq_true_eq]

/-- Main semantic correctness theorem for `spernerCircuit I`: on the `2 * (I.dim + 5)` LSB-first
coordinate bits of `(x, y) ∈ {0, ..., 2 ^ (I.dim + 5) - 1} ^ 2`, output `0` equals
`decide (graphColor = 1)` and output `1` equals `decide (graphColor = 2)`. -/
theorem spernerCircuit_eval (I : EndOfTheLineInstance) {x y : ℕ}
    (hx : x < 2 ^ (I.dim + 5)) (hy : y < 2 ^ (I.dim + 5)) :
    let c := graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit) (evalCircuitNat I.succCircuit)
      (2 ^ (I.dim + 5) - 1) (x, y)
    (spernerCircuit I).eval (packXYBits I.dim x y) ⟨0, by decide⟩ = decide (c = 1) ∧
    (spernerCircuit I).eval (packXYBits I.dim x y) ⟨1, by decide⟩ = decide (c = 2) := by
  set n := I.dim
  have hn : 1 ≤ n := Nat.succ_pos _
  set s := I.succCircuit.size
  set p := I.predCircuit.size
  set v := packXYBits n x y
  set gv := gateValNat (spernerCircuit I) v
  have hgv : ∀ k < spernerSize n s p, gv k = evalGateCode v gv (spernerGateCode I k) :=
    fun k hk ↦ spernerCircuit_gateVal_eq I v hk
  set P := evalCircuitNat I.predCircuit
  set S := evalCircuitNat I.succCircuit
  set xLo := (x / 16) % 2 ^ n
  set yLo := (y / 16) % 2 ^ n
  have hxLo : xLo < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hyLo : yLo < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  set X := decMod n xLo
  set Y := decMod n yLo
  have hXlt : X < 2 ^ n := by dsimp only [X]; rw [decMod_def]; split_ifs <;> omega
  have hYlt : Y < 2 ^ n := by dsimp only [Y]; rw [decMod_def]; split_ifs <;> omega
  set S0 := S 0; set PS0 := P S0; set SY := S Y; set PSY := P SY; set PX := P X; set SPX := S PX
  have hS0 : S0 < 2 ^ n := evalCircuitNat_lt _ _
  have hPS0 : PS0 < 2 ^ n := evalCircuitNat_lt _ _
  have hSY : SY < 2 ^ n := evalCircuitNat_lt _ _
  have hPSY : PSY < 2 ^ n := evalCircuitNat_lt _ _
  have hPX : PX < 2 ^ n := evalCircuitNat_lt _ _
  have hSPX : SPX < 2 ^ n := evalCircuitNat_lt _ _
  -- Helper for input wire evaluation
  have hInX : ∀ j < n + 5, evalWireCode v gv (2 + j) = x.testBit j := by
    intro j hj
    rw [evalWire_input v gv (by omega)]; dsimp only [v, packXYBits]; simp [hj]
  have hInY : ∀ j < n + 5, evalWireCode v gv (n + 7 + j) = y.testBit j := by
    intro j hj
    rw [show n + 7 + j = 2 + (n + 5 + j) by omega, evalWire_input v gv (by omega)]
    dsimp only [v, packXYBits]
    have hge : ¬(n + 5 + j < n + 5) := by omega
    simp [hge]
  -- Input bit vectors `xLo`, `yLo`
  have hxLoW : ∀ i < n, evalWireCode v gv (6 + i) = xLo.testBit i := by
    intro i hi
    rw [show 6 + i = 2 + (4 + i) by omega, hInX (4 + i) (by omega), testBit_div16_mod hi]
  have hyLoW : ∀ i < n, evalWireCode v gv (n + 11 + i) = yLo.testBit i := by
    intro i hi
    rw [show n + 11 + i = n + 7 + (4 + i) by omega, hInY (4 + i) (by omega), testBit_div16_mod hi]
  -- Block 0 (`X`) and Block 1 (`Y`)
  have hXW : ∀ i < n, evalWireCode v gv (spernerW0 n + 5 * n + i) = X.testBit i := by
    simpa only [add_zero] using decOne_eval (base := 0) (inBase := 6) hxLo hxLoW fun r hr ↦ by
      rw [zero_add, hgv _ (by rw [spernerSize_def]; omega)]
      rw [spernerGateCode_def, spernerGateCodeRaw_def, ite_eq_left (by omega)]
  have hYW : ∀ i < n, evalWireCode v gv (spernerW0 n + 11 * n + i) = Y.testBit i := by
    have h := decOne_eval (base := 6 * n) (inBase := n + 11) hyLo hyLoW fun r hr ↦ by
      rw [hgv _ (by rw [spernerSize_def]; omega)]
      rw [spernerGateCode_def, spernerGateCodeRaw_def]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    intro i hi
    simpa only [show spernerW0 n + 6 * n + 5 * n + i = spernerW0 n + 11 * n + i by omega] using
      h i hi
  -- Blocks 2..7 (`S0`, `PS0`, `SY`, `PSY`, `PX`, `SPX`)
  have hS0W : ∀ i < n, evalWireCode v gv (spernerW0 n + 12 * n + s + i) = S0.testBit i := by
    have h := copyCirc_eval (v := v) (gv := gv) (base := 12 * n) (inWire := fun _ ↦ 0)
      (u := fun j : Fin n ↦ (0 : ℕ).testBit j.1) I.succCircuit
      (fun _ ↦ by rw [evalWireCode_def]; simp) (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    rw [h ⟨i, hi⟩, ← evalCircuitNat_testBit I.succCircuit (Nat.two_pow_pos n) ⟨i, hi⟩]
  have hPS0W : ∀ i < n, evalWireCode v gv (spernerW0 n + 13 * n + s + p + i) = PS0.testBit i := by
    have h := copyCirc_eval (base := 13 * n + s) (inWire := fun i ↦ spernerW0 n + 12 * n + s + i)
      (u := fun j : Fin n ↦ S0.testBit j.1) I.predCircuit
      (fun j ↦ hS0W j.1 j.2) (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    have hi' := h ⟨i, hi⟩
    rw [show spernerW0 n + (13 * n + s) + p + i = spernerW0 n + 13 * n + s + p + i by omega]
      at hi'
    rw [hi', ← evalCircuitNat_testBit I.predCircuit hS0 ⟨i, hi⟩]
  have hSYW : ∀ i < n,
      evalWireCode v gv (spernerW0 n + 14 * n + 2 * s + p + i) = SY.testBit i := by
    have h := copyCirc_eval (base := 14 * n + s + p) (inWire := fun i ↦ spernerW0 n + 11 * n + i)
      (u := fun j : Fin n ↦ Y.testBit j.1) I.succCircuit
      (fun j ↦ hYW j.1 j.2) (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    have hi' := h ⟨i, hi⟩
    rw [show spernerW0 n + (14 * n + s + p) + s + i =
      spernerW0 n + 14 * n + 2 * s + p + i by omega] at hi'
    rw [hi', ← evalCircuitNat_testBit I.succCircuit hYlt ⟨i, hi⟩]
  have hPSYW : ∀ i < n,
      evalWireCode v gv (spernerW0 n + 15 * n + 2 * s + 2 * p + i) = PSY.testBit i := by
    have h := copyCirc_eval (base := 15 * n + 2 * s + p)
      (inWire := fun i ↦ spernerW0 n + (14 * n + s + p) + s + i)
      (u := fun j : Fin n ↦ SY.testBit j.1) I.predCircuit
      (fun j ↦ by
        rw [show spernerW0 n + (14 * n + s + p) + s + j.1 =
          spernerW0 n + 14 * n + 2 * s + p + j.1 by omega]
        exact hSYW j.1 j.2)
      (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    have hi' := h ⟨i, hi⟩
    rw [show spernerW0 n + (15 * n + 2 * s + p) + p + i =
      spernerW0 n + 15 * n + 2 * s + 2 * p + i by omega] at hi'
    rw [hi', ← evalCircuitNat_testBit I.predCircuit hSY ⟨i, hi⟩]
  have hPXW : ∀ i < n,
      evalWireCode v gv (spernerW0 n + 16 * n + 2 * s + 3 * p + i) = PX.testBit i := by
    have h := copyCirc_eval (base := 16 * n + 2 * s + 2 * p)
      (inWire := fun i ↦ spernerW0 n + 5 * n + i)
      (u := fun j : Fin n ↦ X.testBit j.1) I.predCircuit
      (fun j ↦ hXW j.1 j.2) (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    have hi' := h ⟨i, hi⟩
    rw [show spernerW0 n + (16 * n + 2 * s + 2 * p) + p + i =
      spernerW0 n + 16 * n + 2 * s + 3 * p + i by omega] at hi'
    rw [hi', ← evalCircuitNat_testBit I.predCircuit hXlt ⟨i, hi⟩]
  have hSPXW : ∀ i < n,
      evalWireCode v gv (spernerW0 n + 17 * n + 3 * s + 3 * p + i) = SPX.testBit i := by
    have h := copyCirc_eval (base := 17 * n + 2 * s + 3 * p)
      (inWire := fun i ↦ spernerW0 n + (16 * n + 2 * s + 2 * p) + p + i)
      (u := fun j : Fin n ↦ PX.testBit j.1) I.succCircuit
      (fun j ↦ by
        rw [show spernerW0 n + (16 * n + 2 * s + 2 * p) + p + j.1 =
          spernerW0 n + 16 * n + 2 * s + 3 * p + j.1 by omega]
        exact hPXW j.1 j.2)
      (fun r hr ↦ by
        rw [hgv _ (by rw [spernerSize_def]; omega)]
        rw [spernerGateCode_def, spernerGateCodeRaw_def]
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    intro i hi
    have hi' := h ⟨i, hi⟩
    rw [show spernerW0 n + (17 * n + 2 * s + 3 * p) + s + i =
      spernerW0 n + 17 * n + 3 * s + 3 * p + i by omega] at hi'
    rw [hi', ← evalCircuitNat_testBit I.succCircuit hPX ⟨i, hi⟩]
  -- Helper for Block 8 gate lookup
  set bCmp := 18 * n + 3 * s + 3 * p
  have hCmpGate : ∀ r < 80 * n, gv (bCmp + r) = evalGateCode v gv (spernerCmpGate n s p r) := by
    intro r hr
    rw [hgv _ (by rw [spernerSize_def]; omega)]
    rw [spernerGateCode_def, spernerGateCodeRaw_def]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  -- Define the 30-bit flag vector `fv`
  let fv : Fin 30 → Bool := fun j ↦
    match j.1 with
    | 0 => x.testBit 0 | 1 => x.testBit 1 | 2 => x.testBit 2 | 3 => x.testBit 3
    | 4 => y.testBit 0 | 5 => y.testBit 1 | 6 => y.testBit 2 | 7 => y.testBit 3
    | 8 => x.testBit (n + 4) | 9 => y.testBit (n + 4)
    | 10 => decide (xLo = 0) | 11 => decide (yLo = 0) | 12 => decide (X = 0)
    | 13 => decide (S0 = 0) | 14 => decide (PS0 = 0) | 15 => decide (SY = 0)
    | 16 => decide (xLo = 2 ^ n - 1) | 17 => decide (yLo = 2 ^ n - 1)
    | 18 => decide (SY = Y) | 19 => decide (PSY = Y) | 20 => decide (PX = X)
    | 21 => decide (SPX = X) | 22 => decide (X = Y) | 23 => decide (SY = X)
    | 24 => decide (Y < X) | 25 => decide (X < SY) | 26 => decide (SY < X)
    | 27 => decide (X < PX) | 28 => decide (PX < Y) | _ => decide (Y < PX)
  have hFlags : ∀ j : Fin 30, evalWireCode v gv (spernerFlagWire n s p j.1) = fv j := by
    intro j
    fin_cases j <;> (
      rw [spernerFlagWire_def]
      dsimp only [fv]
      repeat rw [ite_eq_right (by decide)]
      try rw [ite_eq_left (by decide)])
    · exact hInX 0 (by omega)
    · exact hInX 1 (by omega)
    · exact hInX 2 (by omega)
    · exact hInX 3 (by omega)
    · simpa using hInY 0 (by omega)
    · simpa using hInY 1 (by omega)
    · simpa using hInY 2 (by omega)
    · simpa using hInY 3 (by omega)
    · rw [show n + 6 = 2 + (n + 4) by omega]; exact hInX (n + 4) (by omega)
    · rw [show 2 * n + 11 = n + 7 + (n + 4) by omega]; exact hInY (n + 4) (by omega)
    · exact allZero_eval hn hxLo hxLoW fun r hr ↦ by
        rw [hCmpGate r (by omega), spernerCmpGate_def, ite_eq_left (by omega)]
    · simpa only [show spernerW0 n + (bCmp + 2 * n) + 2 * n - 1 =
          spernerW0 n + bCmp + 4 * n - 1 by omega] using
        allZero_eval (base := bCmp + 2 * n) hn hyLo hyLoW fun r hr ↦ by
          rw [show bCmp + 2 * n + r = bCmp + (2 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def, ite_eq_right (by omega), ite_eq_left (by omega),
            Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 4 * n) + 2 * n - 1 =
          spernerW0 n + bCmp + 6 * n - 1 by omega] using
        allZero_eval (base := bCmp + 4 * n) hn hXlt hXW fun r hr ↦ by
          rw [show bCmp + 4 * n + r = bCmp + (4 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 6 * n) + 2 * n - 1 =
          spernerW0 n + bCmp + 8 * n - 1 by omega] using
        allZero_eval (base := bCmp + 6 * n) hn hS0 hS0W fun r hr ↦ by
          rw [show bCmp + 6 * n + r = bCmp + (6 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 8 * n) + 2 * n - 1 =
          spernerW0 n + bCmp + 10 * n - 1 by omega] using
        allZero_eval (base := bCmp + 8 * n) hn hPS0 hPS0W fun r hr ↦ by
          rw [show bCmp + 8 * n + r = bCmp + (8 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 10 * n) + 2 * n - 1 =
          spernerW0 n + bCmp + 12 * n - 1 by omega] using
        allZero_eval (base := bCmp + 10 * n) hn hSY hSYW fun r hr ↦ by
          rw [show bCmp + 10 * n + r = bCmp + (10 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 12 * n) + n - 1 =
          spernerW0 n + bCmp + 13 * n - 1 by omega] using
        allOne_eval (base := bCmp + 12 * n) hn hxLo hxLoW fun r hr ↦ by
          rw [show bCmp + 12 * n + r = bCmp + (12 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 13 * n) + n - 1 =
          spernerW0 n + bCmp + 14 * n - 1 by omega] using
        allOne_eval (base := bCmp + 13 * n) hn hyLo hyLoW fun r hr ↦ by
          rw [show bCmp + 13 * n + r = bCmp + (13 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 14 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 20 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 14 * n) hn hSY hYlt hSYW hYW fun r hr ↦ by
          rw [show bCmp + 14 * n + r = bCmp + (14 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 20 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 26 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 20 * n) hn hPSY hYlt hPSYW hYW fun r hr ↦ by
          rw [show bCmp + 20 * n + r = bCmp + (20 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 26 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 32 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 26 * n) hn hPX hXlt hPXW hXW fun r hr ↦ by
          rw [show bCmp + 26 * n + r = bCmp + (26 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 32 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 38 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 32 * n) hn hSPX hXlt hSPXW hXW fun r hr ↦ by
          rw [show bCmp + 32 * n + r = bCmp + (32 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 38 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 44 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 38 * n) hn hXlt hYlt hXW hYW fun r hr ↦ by
          rw [show bCmp + 38 * n + r = bCmp + (38 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 44 * n) + 6 * n - 1 =
          spernerW0 n + bCmp + 50 * n - 1 by omega] using
        eqVec_eval (base := bCmp + 44 * n) hn hSY hXlt hSYW hXW fun r hr ↦ by
          rw [show bCmp + 44 * n + r = bCmp + (44 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 50 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 55 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 50 * n) hn hYlt hXlt hYW hXW fun r hr ↦ by
          rw [show bCmp + 50 * n + r = bCmp + (50 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 55 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 60 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 55 * n) hn hXlt hSY hXW hSYW fun r hr ↦ by
          rw [show bCmp + 55 * n + r = bCmp + (55 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 60 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 65 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 60 * n) hn hSY hXlt hSYW hXW fun r hr ↦ by
          rw [show bCmp + 60 * n + r = bCmp + (60 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 65 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 70 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 65 * n) hn hXlt hPX hXW hPXW fun r hr ↦ by
          rw [show bCmp + 65 * n + r = bCmp + (65 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 70 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 75 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 70 * n) hn hPX hYlt hPXW hYW fun r hr ↦ by
          rw [show bCmp + 70 * n + r = bCmp + (70 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · simpa only [show spernerW0 n + (bCmp + 75 * n) + 5 * n - 1 =
          spernerW0 n + bCmp + 80 * n - 1 by omega] using
        ltVec_eval (base := bCmp + 75 * n) hn hYlt hPX hYW hPXW fun r hr ↦ by
          rw [show bCmp + 75 * n + r = bCmp + (75 * n + r) by omega, hCmpGate _ (by omega),
            spernerCmpGate_def]
          repeat rw [ite_eq_right (by omega)]
          rw [Nat.add_sub_cancel_left]
  -- Block 9: relocated `finalGateList`
  have hFinal := relocFinal_eval hFlags fun r hr ↦ by
    rw [hgv _ (by rw [spernerSize_def]; omega)]
    rw [spernerGateCode_def, spernerGateCodeRaw_def]
    repeat rw [ite_eq_right (by omega)]
    rw [Nat.add_sub_cancel_left]
  have hSpecEq := finalColorSpec_eq_graphColor hn hx hy
    (fun u ↦ evalCircuitNat_lt I.predCircuit u) (fun u ↦ evalCircuitNat_lt I.succCircuit u)
  have hFinalSpec := finalGateList_spec fv
  rw [hSpecEq] at hFinalSpec
  constructor
  · rw [spernerCircuit_eval_output_zero, spernerOut1_def]
    change evalWireCode v gv (relocFinalWire n s p finalOut1) = _
    rw [hFinal finalOut1 finalOut1_lt]; exact hFinalSpec.1
  · rw [spernerCircuit_eval_output_one, spernerOut2_def]
    change evalWireCode v gv (relocFinalWire n s p finalOut2) = _
    rw [hFinal finalOut2 finalOut2_lt]; exact hFinalSpec.2

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
