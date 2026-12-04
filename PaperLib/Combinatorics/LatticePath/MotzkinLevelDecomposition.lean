/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

/-!
# Level-Bounded Three-Weight Motzkin Paths and Univariate Flajolet Fractions

Three-weight Motzkin paths `(a, b, c)` at level `k → l` on `Combinatorics.MotzkinPath`,
Flajolet's continued-fraction master identity, and the Goulden--Jackson--Viennot off-diagonal
factorization in univariate formal power series rings `R⟦X⟧`.

## Main declarations

- `Combinatorics.MotzkinStep.weight3`, `Combinatorics.MotzkinPath.weight3`,
  `Combinatorics.MotzkinPath.IsLevelAt`, `Combinatorics.MotzkinLevelPath`,
  `Combinatorics.motzkinLevelPathEquiv`, `Combinatorics.MotzkinPath.IsIrredLevel`,
  `Combinatorics.irredLevelSuccSuccEquiv`: three-weight level paths, vertical shifts, and
  irreducible level-`k` decomposition.
- `Combinatorics.motzkinLevelAboveWeightSum`, `Combinatorics.motzkinLevelWeightSum`,
  `Combinatorics.motzkinIrredWeightSum`: level-bounded weighted sums, step recurrences,
  first-drop decomposition, and reversal symmetry.
- `Combinatorics.motzkinLevelSeries`, `Combinatorics.motzkinIrredSeries`,
  `Combinatorics.motzkinLevelSeries_self_eq_cfLimit`,
  `Combinatorics.motzkinLevelSeries_recurrence_lt`,
  `Combinatorics.motzkinLevelSeries_recurrence_gt`, `Combinatorics.motzkinLevelSeries_eq_prod`:
  generating series in `R⟦X⟧`, Flajolet's master theorem, and off-diagonal factorization.
-/

@[expose] public section

open scoped PowerSeries

namespace Combinatorics

/-! ### Three-weight Motzkin steps and level paths -/

namespace MotzkinStep

/-- Three-weight step weight starting at height `y`: `a y` for an up-step, `b y` for a down-step,
and `c y` for a level-step. -/
def weight3 {R : Type*} (a b c : ℕ → R) (y : ℕ) : MotzkinStep → R
  | .up => a y
  | .down => b y
  | .level => c y

@[simp, grind =] theorem weight3_up {R : Type*} (a b c : ℕ → R) (y : ℕ) :
    weight3 a b c y .up = a y := rfl

@[simp, grind =] theorem weight3_down {R : Type*} (a b c : ℕ → R) (y : ℕ) :
    weight3 a b c y .down = b y := rfl

@[simp, grind =] theorem weight3_level {R : Type*} (a b c : ℕ → R) (y : ℕ) :
    weight3 a b c y .level = c y := rfl

/-- Specializing up-step weights to `1` recovers the two-weight `MotzkinStep.weight c b`. -/
theorem weight3_one_left {R : Type*} [One R] (b c : ℕ → R) :
    weight3 (fun _ ↦ (1 : R)) b c = weight c b := by
  funext y s; cases s <;> rfl

/-- Shifting heights upward by `m` preserves valid `MotzkinStep` transitions. -/
theorem add_left_nextHeight? {y k : ℕ} {s : MotzkinStep} (m : ℕ)
    (h : s.nextHeight? y = some k) : s.nextHeight? (m + y) = some (m + k) := by
  cases s with
  | up => cases h; rfl
  | level => cases h; rfl
  | down => cases y with | zero => simp at h | succ => cases h; rfl

/-- Shifting heights downward by `m` preserves valid `MotzkinStep` transitions above height `m`.
-/
theorem sub_left_nextHeight? {m y k : ℕ} {s : MotzkinStep} (h : s.nextHeight? y = some k)
    (hmy : m ≤ y) (hmk : m ≤ k) : s.nextHeight? (y - m) = some (k - m) := by
  cases s with
  | up => obtain rfl : y + 1 = k := Option.some.inj h; simp [Nat.sub_add_comm hmy]
  | level => cases h; rfl
  | down =>
    cases y with
    | zero => simp at h
    | succ => obtain rfl : _ = k := Option.some.inj h; rw [Nat.succ_sub hmk]; rfl

end MotzkinStep

namespace MotzkinPath

/-- Three-weight multiplicative path weight assigning `a y` to up-steps, `b y` to down-steps, and
`c y` to level-steps starting from height `y`. -/
def weight3 {R : Type*} [Mul R] [One R] (a b c : ℕ → R) {p j l : ℕ} : MotzkinPath p j l → R
  | .nil _ => 1
  | .cons (j := j) s _ tail => s.weight3 a b c j * tail.weight3 a b c

@[simp, grind =] theorem weight3_nil {R : Type*} [Mul R] [One R] (a b c : ℕ → R) (j : ℕ) :
    (nil j).weight3 a b c = 1 := rfl

@[simp, grind =] theorem weight3_cons {R : Type*} [Mul R] [One R] (a b c : ℕ → R)
    {p j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k)
    (tail : MotzkinPath p k l) :
    (cons s hs tail).weight3 a b c = s.weight3 a b c j * tail.weight3 a b c := rfl

/-- Specializing `a ≡ 1` reduces `MotzkinPath.weight3 a b c` to `MotzkinPath.weight c b`. -/
theorem weight3_one_left {R : Type*} [Mul R] [One R] (b c : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) : ω.weight3 (fun _ ↦ 1) b c = ω.weight c b := by
  induction ω with
  | nil j => rfl
  | cons s hs tail ih => rw [weight3_cons, weight_cons, MotzkinStep.weight3_one_left, ih]

/-- Product formula for the three-weight of a Motzkin path along its steps. -/
theorem weight3_eq_prod {R : Type*} [CommMonoid R] (a b c : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) :
    ω.weight3 a b c = ∏ t : Fin p, (ω.step t).weight3 a b c (ω.height t.castSucc) := by
  induction ω with
  | nil j => simp
  | cons s hs tail ih => rw [weight3_cons, Fin.prod_univ_succ, ih]; rfl

/-- Appending a final step `s` multiplies `weight3` on the right by `s.weight3 a b c k`. -/
@[simp, grind =] theorem weight3_snoc {R : Type*} [Monoid R] (a b c : ℕ → R) {p j k l : ℕ}
    (ω : MotzkinPath p j k) (s : MotzkinStep) (hs : s.nextHeight? k = some l) :
    (ω.snoc s hs).weight3 a b c = ω.weight3 a b c * s.weight3 a b c k := by
  induction ω with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih, mul_assoc]

/-- Path reversal replaces `(a, b, c)` by `(fun i ↦ b (i + 1), fun i ↦ a (i - 1), c)`. -/
theorem weight3_reverse {R : Type*} [CommMonoid R] (a b c : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) :
    ω.reverse.weight3 (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c = ω.weight3 a b c := by
  induction ω with
  | nil j => rfl
  | @cons p j k l s hs tail ih =>
    rw [reverse_cons, weight3_snoc, ih, weight3_cons]
    cases s with
    | up => obtain rfl : j + 1 = k := Option.some.inj hs; simp [mul_comm]
    | level => obtain rfl : j = k := Option.some.inj hs; simp [mul_comm]
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = k := Option.some.inj hs; simp [mul_comm]

/-- Mapping step weights through a `MonoidWithZeroHom` commutes with `weight3`. -/
theorem map_weight3 {R S : Type*} [MonoidWithZero R] [MonoidWithZero S] (φ : R →*₀ S)
    (a b c : ℕ → R) {p j l : ℕ} (ω : MotzkinPath p j l) :
    φ (ω.weight3 a b c) =
      ω.weight3 (fun i ↦ φ (a i)) (fun i ↦ φ (b i)) (fun i ↦ φ (c i)) := by
  induction ω with
  | nil _ => simp
  | cons s _ _ ih => rw [weight3_cons, map_mul, weight3_cons, ih]; cases s <;> simp

private lemma height_snoc_castSucc_aux {p j k l : ℕ} (ω : MotzkinPath p j k)
    (s : MotzkinStep) (hs : s.nextHeight? k = some l) (t : Fin (p + 1)) :
    (ω.snoc s hs).height t.castSucc = ω.height t := by
  induction ω with
  | nil _ => obtain rfl := Fin.eq_zero t; rfl
  | cons _ _ _ ih => exact Fin.cases rfl (fun t' ↦ ih hs t') t

/-- Height growth bound: `ω.height t ≤ j + t.val` for every `t : Fin (p + 1)`. -/
theorem height_le_add {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin (p + 1)) :
    ω.height t ≤ j + t.val := by
  induction ω with
  | nil j => simp
  | @cons p j k l s hs tail ih =>
    refine Fin.cases (by simp) (fun t' ↦ ?_) t
    have hk : k ≤ j + 1 := by
      cases s <;> [obtain rfl := Option.some.inj hs; obtain rfl := Option.some.inj hs;
        cases j <;> simp_all] <;> omega
    have := ih t'; simp only [height_cons_succ, Fin.val_succ]; omega

/-- Predicate asserting that every vertex of `ω` has height at least `m`. -/
def IsLevelAt (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) : Prop :=
  ∀ t : Fin (p + 1), m ≤ ω.height t

@[grind =] theorem isLevelAt_iff (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.IsLevelAt m ↔ ∀ t : Fin (p + 1), m ≤ ω.height t := Iff.rfl

/-- Decidability of `IsLevelAt m`. -/
instance instDecidableIsLevelAt (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    Decidable (ω.IsLevelAt m) :=
  inferInstanceAs (Decidable (∀ t : Fin (p + 1), m ≤ ω.height t))

@[simp] theorem isLevelAt_zero {p j l : ℕ} (ω : MotzkinPath p j l) : ω.IsLevelAt 0 :=
  fun _ ↦ Nat.zero_le _

@[simp, grind =] theorem isLevelAt_nil (m j : ℕ) : (nil j).IsLevelAt m ↔ m ≤ j :=
  ⟨fun h ↦ h 0, fun hm _ ↦ hm⟩

@[simp, grind =] theorem isLevelAt_cons (m : ℕ) {p j k l : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    (cons s hs tail).IsLevelAt m ↔ m ≤ j ∧ tail.IsLevelAt m :=
  ⟨fun h ↦ ⟨by simpa using h 0, fun t ↦ by simpa using h t.succ⟩,
    fun ⟨hj, ht⟩ ↦ Fin.cases (by simpa using hj) (fun t' ↦ by simpa using ht t')⟩

/-- A snoc-extended path stays at height `≥ m` iff the prefix does and the new endpoint does. -/
theorem isLevelAt_snoc {m p j k l : ℕ} {ω : MotzkinPath p j k} (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) : (ω.snoc s hs).IsLevelAt m ↔ ω.IsLevelAt m ∧ m ≤ l := by
  induction ω with | nil _ => simp | cons _ _ _ ih => simp [ih, and_assoc]

@[simp, grind =] theorem isLevelAt_reverse {m p j l : ℕ} (ω : MotzkinPath p j l) :
    ω.reverse.IsLevelAt m ↔ ω.IsLevelAt m := by
  induction ω with
  | nil _ => rfl
  | cons s hs tail ih => rw [reverse_cons, isLevelAt_snoc, isLevelAt_cons, ih, and_comm]

/-- Shift every height of a Motzkin path upward by `m`. -/
def shiftAdd (m : ℕ) {p j l : ℕ} : MotzkinPath p j l → MotzkinPath p (m + j) (m + l)
  | .nil j => .nil (m + j)
  | .cons s hs tail => .cons s (MotzkinStep.add_left_nextHeight? m hs) (tail.shiftAdd m)

@[simp, grind =] theorem step_shiftAdd (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.shiftAdd m).step = ω.step := by
  induction ω with
  | nil j => funext i; exact i.elim0
  | cons _ _ _ ih => exact funext (Fin.cases rfl (fun i' ↦ congrFun ih i'))

@[simp, grind =] theorem height_shiftAdd (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l)
    (t : Fin (p + 1)) : (ω.shiftAdd m).height t = m + ω.height t := by
  induction ω with | nil j => rfl | cons _ _ _ ih => exact Fin.cases rfl (fun t' ↦ ih t') t

/-- Shifting a path upward by `m` places all vertices at height `≥ m`. -/
theorem isLevelAt_shiftAdd (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.shiftAdd m).IsLevelAt m := fun t ↦ by rw [height_shiftAdd]; exact Nat.le_add_right m _

@[simp, grind =] theorem weight3_shiftAdd {R : Type*} [Mul R] [One R] (a b c : ℕ → R)
    (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) :
    (ω.shiftAdd m).weight3 a b c =
      ω.weight3 (fun y ↦ a (m + y)) (fun y ↦ b (m + y)) (fun y ↦ c (m + y)) := by
  induction ω with
  | nil j => rfl
  | cons s _ _ ih => rw [shiftAdd, weight3_cons, weight3_cons, ih]; cases s <;> rfl

/-- Shift every height of a level-`m` Motzkin path downward by `m`. -/
def shiftDown (m : ℕ) : ∀ {p j l : ℕ} (ω : MotzkinPath p j l),
    ω.IsLevelAt m → MotzkinPath p (j - m) (l - m)
  | _, _, _, .nil j, _ => .nil (j - m)
  | _, _, _, .cons s hs tail, hω =>
    let htail : tail.IsLevelAt m := ((isLevelAt_cons m s hs tail).mp hω).2
    let hmj : m ≤ _ := ((isLevelAt_cons m s hs tail).mp hω).1
    let hmk : m ≤ _ := by simpa using htail 0
    .cons s (MotzkinStep.sub_left_nextHeight? hs hmj hmk) (tail.shiftDown m htail)

@[simp, grind =] theorem step_shiftDown (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l)
    (hω : ω.IsLevelAt m) : (ω.shiftDown m hω).step = ω.step := by
  induction ω with
  | nil j => funext i; exact i.elim0
  | cons _ _ _ ih => exact funext (Fin.cases rfl (fun i' ↦ congrFun (ih _) i'))

/-- Three-weight invariance under downward height shift `shiftDown`. -/
theorem weight3_shiftDown {R : Type*} [Mul R] [One R] (a b c : ℕ → R)
    (m : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) (hω : ω.IsLevelAt m) :
    (ω.shiftDown m hω).weight3 (fun y ↦ a (m + y)) (fun y ↦ b (m + y)) (fun y ↦ c (m + y)) =
      ω.weight3 a b c := by
  induction ω with
  | nil j => rfl
  | cons s hs tail ih =>
    have hm := (isLevelAt_cons m s hs tail).mp hω
    rw [shiftDown, weight3_cons, weight3_cons, ih hm.2]; cases s <;> simp [Nat.add_sub_of_le hm.1]

/-- Predicate characterizing **irreducible** Motzkin paths at level `k`: length `≥ 1`, staying at
height `≥ k`, and remaining strictly above `k` at all interior vertices `0 < t < p`. -/
def IsIrredLevel (k : ℕ) {p : ℕ} (ω : MotzkinPath p k k) : Prop :=
  1 ≤ p ∧ ω.IsLevelAt k ∧ ∀ t : Fin (p + 1), 0 < t.val → t.val < p → k < ω.height t

@[grind =] theorem isIrredLevel_iff (k : ℕ) {p : ℕ} (ω : MotzkinPath p k k) :
    ω.IsIrredLevel k ↔
      1 ≤ p ∧ ω.IsLevelAt k ∧ ∀ t : Fin (p + 1), 0 < t.val → t.val < p → k < ω.height t :=
  Iff.rfl

/-- Decidability of `IsIrredLevel k`. -/
instance instDecidableIsIrredLevel (k : ℕ) {p : ℕ} (ω : MotzkinPath p k k) :
    Decidable (ω.IsIrredLevel k) :=
  inferInstanceAs
    (Decidable (1 ≤ p ∧ ω.IsLevelAt k ∧ ∀ t : Fin (p + 1), 0 < t.val → t.val < p → k < ω.height t))

/-- There are no irreducible level-`k` paths of length `0`. -/
theorem isEmpty_irredLevel_zero (k : ℕ) : IsEmpty { ω : MotzkinPath 0 k k // ω.IsIrredLevel k } :=
  ⟨fun ⟨_, h⟩ ↦ absurd h.1 (by omega)⟩

/-- The unique length-`1` irreducible level-`k` path is the single level step. -/
instance instUniqueIrredLevelOne (k : ℕ) :
    Unique { ω : MotzkinPath 1 k k // ω.IsIrredLevel k } where
  default := ⟨.cons .level (MotzkinStep.nextHeight?_level k) (.nil k),
    ⟨le_rfl, (isLevelAt_cons k .level (MotzkinStep.nextHeight?_level k) (.nil k)).mpr
      ⟨le_rfl, (isLevelAt_nil k k).mpr le_rfl⟩, fun t ht0 htp ↦ by omega⟩⟩
  uniq := fun ⟨ω, _⟩ ↦ by
    cases ω with | cons s hs tail => cases tail with | nil _ =>
      cases s with | up => simp at hs | down => cases k <;> simp at hs | level => rfl

/-- Cast the endpoints of a Motzkin path along propositional endpoint equalities. -/
def castEndpoints {p j j' l l' : ℕ} (hj : j = j') (hl : l = l') (ω : MotzkinPath p j l) :
    MotzkinPath p j' l' := by subst hj hl; exact ω

@[simp, grind =] theorem step_castEndpoints {p j j' l l' : ℕ} (hj : j = j') (hl : l = l')
    (ω : MotzkinPath p j l) : (castEndpoints hj hl ω).step = ω.step := by subst hj hl; rfl

@[simp, grind =] theorem isLevelAt_castEndpoints {m p j j' l l' : ℕ} (hj : j = j') (hl : l = l')
    (ω : MotzkinPath p j l) : (castEndpoints hj hl ω).IsLevelAt m ↔ ω.IsLevelAt m := by
  subst hj hl; rfl

end MotzkinPath

/-- A **level-`k → l` Motzkin path** of length `p`: a `MotzkinPath p k l` whose heights never fall
below `min k l`. -/
abbrev MotzkinLevelPath (p k l : ℕ) : Type :=
  { ω : MotzkinPath p k l // ω.IsLevelAt (min k l) }

/-- Vertical-shift bijection identifying level-`k → l` paths with standard Motzkin paths from
`k - min k l` to `l - min k l`. -/
def motzkinLevelPathEquiv (p k l : ℕ) :
    MotzkinLevelPath p k l ≃ MotzkinPath p (k - min k l) (l - min k l) where
  toFun ω := ω.1.shiftDown (min k l) ω.2
  invFun τ :=
    ⟨MotzkinPath.castEndpoints (Nat.add_sub_of_le (min_le_left k l))
        (Nat.add_sub_of_le (min_le_right k l)) (τ.shiftAdd (min k l)),
      (MotzkinPath.isLevelAt_castEndpoints _ _ _).mpr (τ.isLevelAt_shiftAdd (min k l))⟩
  left_inv ω := Subtype.ext (MotzkinPath.step_injective (funext fun i ↦ by
    simp [MotzkinPath.step_castEndpoints]))
  right_inv τ := MotzkinPath.step_injective (funext fun i ↦ by
    simp [MotzkinPath.step_castEndpoints])

@[simp, grind =] theorem motzkinLevelPathEquiv_apply {p k l : ℕ} (ω : MotzkinLevelPath p k l) :
    motzkinLevelPathEquiv p k l ω = ω.1.shiftDown (min k l) ω.2 := rfl

/-- Three-weight transformation under the vertical-shift equivalence `motzkinLevelPathEquiv`. -/
theorem weight3_motzkinLevelPathEquiv {R : Type*} [Mul R] [One R] (a b c : ℕ → R)
    {p k l : ℕ} (ω : MotzkinLevelPath p k l) :
    (motzkinLevelPathEquiv p k l ω).weight3 (fun y ↦ a (min k l + y))
        (fun y ↦ b (min k l + y)) (fun y ↦ c (min k l + y)) =
      ω.1.weight3 a b c :=
  MotzkinPath.weight3_shiftDown a b c (min k l) ω.1 ω.2

/-- Inverse three-weight transformation under `(motzkinLevelPathEquiv p k l).symm`. -/
theorem weight3_motzkinLevelPathEquiv_symm {R : Type*} [Mul R] [One R] (a b c : ℕ → R)
    {p k l : ℕ} (τ : MotzkinPath p (k - min k l) (l - min k l)) :
    ((motzkinLevelPathEquiv p k l).symm τ).1.weight3 a b c =
      τ.weight3 (fun y ↦ a (min k l + y)) (fun y ↦ b (min k l + y))
        (fun y ↦ c (min k l + y)) := by
  have h := weight3_motzkinLevelPathEquiv a b c ((motzkinLevelPathEquiv p k l).symm τ)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Reversal equivalence between `MotzkinLevelPath p k l` and `MotzkinLevelPath p l k`. -/
def motzkinLevelPathReverseEquiv (p k l : ℕ) :
    MotzkinLevelPath p k l ≃ MotzkinLevelPath p l k where
  toFun ω := ⟨ω.1.reverse, by rw [min_comm, MotzkinPath.isLevelAt_reverse]; exact ω.2⟩
  invFun ω := ⟨ω.1.reverse, by rw [min_comm, MotzkinPath.isLevelAt_reverse]; exact ω.2⟩
  left_inv ω := Subtype.ext (MotzkinPath.reverse_reverse ω.1)
  right_inv ω := Subtype.ext (MotzkinPath.reverse_reverse ω.1)

@[simp, grind =] theorem motzkinLevelPathReverseEquiv_apply {p k l : ℕ}
    (ω : MotzkinLevelPath p k l) :
    (motzkinLevelPathReverseEquiv p k l ω).1 = ω.1.reverse := rfl

/-- Bijection identifying irreducible length-`(p + 2)` level-`k` paths with level-`(k + 1)`
paths of length `p` flanked by an initial up-step `k → k + 1` and a final down-step `k + 1 → k`.
-/
def irredLevelSuccSuccEquiv (p k : ℕ) :
    { ω : MotzkinPath (p + 2) k k // ω.IsIrredLevel k } ≃ MotzkinLevelPath p (k + 1) (k + 1) :=
  have not_first_level : ∀ {ω : MotzkinPath (p + 2) k k}, ω.IsIrredLevel k →
      ∀ {t : MotzkinPath (p + 1) k k},
      MotzkinPath.equivSuccLeft (p + 1) k k ω = .inr (.inl t) → False :=
    fun {_} hω {_} hL ↦ by
      have h := (MotzkinPath.equivSuccLeft (p + 1) k k).eq_symm_apply.mpr hL
      have h1 := hω.2.2 (0 : Fin (p + 2)).succ (by simp) (by simp)
      rw [h, MotzkinPath.equivSuccLeft_symm_inr_inl] at h1
      erw [MotzkinPath.height_cons_succ, MotzkinPath.height_zero] at h1
      exact Nat.lt_irrefl k h1
  have not_first_down : ∀ {ω : MotzkinPath (p + 2) k k}, ω.IsIrredLevel k →
      ∀ y, MotzkinPath.equivSuccLeft (p + 1) k k ω = .inr (.inr y) → False :=
    fun {_} hω y hL ↦ by
      cases k with
      | zero => exact y.elim
      | succ k' =>
        dsimp only at y hL
        have h := (MotzkinPath.equivSuccLeft (p + 1) (k' + 1) (k' + 1)).eq_symm_apply.mpr hL
        have h1 := hω.2.1 (0 : Fin (p + 2)).succ
        rw [h, MotzkinPath.equivSuccLeft_symm_inr_inr] at h1
        erw [MotzkinPath.height_cons_succ, MotzkinPath.height_zero] at h1
        omega
  have not_last_up : ∀ {ω : MotzkinPath (p + 2) k k}, ω.IsIrredLevel k →
      ∀ {hpt : MotzkinStep.nextHeight? k .up = some (k + 1)}
        {tail : MotzkinPath (p + 1) (k + 1) k}, ω = .cons .up hpt tail →
      ∀ y, MotzkinPath.equivSuccRight p (k + 1) k tail = .inl y → False :=
    fun {_} hω {_} {_} hωeq y hR ↦ by
      cases k with
      | zero => exact y.elim
      | succ k' =>
        dsimp only at y hR
        have h := (MotzkinPath.equivSuccRight p (k' + 2) (k' + 1)).eq_symm_apply.mpr hR
        have hl := hω.2.1 (Fin.last p).castSucc.succ
        rw [hωeq, MotzkinPath.height_cons_succ, h, MotzkinPath.equivSuccRight_symm_inl] at hl
        erw [MotzkinPath.height_snoc_castSucc_aux, MotzkinPath.height_last] at hl
        omega
  have not_last_level : ∀ {ω : MotzkinPath (p + 2) k k}, ω.IsIrredLevel k →
      ∀ {hpt : MotzkinStep.nextHeight? k .up = some (k + 1)}
        {tail : MotzkinPath (p + 1) (k + 1) k}, ω = .cons .up hpt tail →
      ∀ {m : MotzkinPath p (k + 1) k},
      MotzkinPath.equivSuccRight p (k + 1) k tail = .inr (.inl m) → False :=
    fun {_} hω {_} {_} hωeq {_} hR ↦ by
      have h := (MotzkinPath.equivSuccRight p (k + 1) k).eq_symm_apply.mpr hR
      have hl := hω.2.2 (Fin.last p).castSucc.succ (by simp) (by simp)
      rw [hωeq, MotzkinPath.height_cons_succ, h, MotzkinPath.equivSuccRight_symm_inr_inl] at hl
      erw [MotzkinPath.height_snoc_castSucc_aux, MotzkinPath.height_last] at hl
      exact Nat.lt_irrefl k hl
  let toFun : { ω : MotzkinPath (p + 2) k k // ω.IsIrredLevel k } →
      MotzkinLevelPath p (k + 1) (k + 1) := fun ω ↦
    match hL : MotzkinPath.equivSuccLeft (p + 1) k k ω.1 with
    | .inl tail =>
      have hω : ω.1 = .cons .up rfl tail := by
        simpa [MotzkinPath.equivSuccLeft_symm_inl] using
          (MotzkinPath.equivSuccLeft (p + 1) k k).eq_symm_apply.mpr hL
      match hR : MotzkinPath.equivSuccRight p (k + 1) k tail with
      | .inr (.inr mid) =>
        ⟨mid, fun t ↦ by
          have hmid := (MotzkinPath.equivSuccRight p (k + 1) k).eq_symm_apply.mpr hR
          have ht := ω.2.2.2 t.castSucc.succ (by simp) (by simpa using t.isLt)
          rw [hω] at ht
          erw [MotzkinPath.height_cons_succ, hmid, MotzkinPath.equivSuccRight_symm_inr_inr,
            MotzkinPath.height_snoc_castSucc_aux] at ht
          simp only [min_self]; omega⟩
      | .inl y => False.elim (not_last_up ω.2 hω y hR)
      | .inr (.inl _) => False.elim (not_last_level ω.2 hω hR)
    | .inr (.inl _) => False.elim (not_first_level ω.2 hL)
    | .inr (.inr y) => False.elim (not_first_down ω.2 y hL)
  let invFun : MotzkinLevelPath p (k + 1) (k + 1) →
      { ω : MotzkinPath (p + 2) k k // ω.IsIrredLevel k } := fun τ ↦
    ⟨.cons .up (MotzkinStep.nextHeight?_up k)
        (τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ k)), by
      refine ⟨by omega, ?_, fun t ht0 htp ↦ ?_⟩
      · rw [MotzkinPath.isLevelAt_cons]
        exact ⟨le_rfl, (MotzkinPath.isLevelAt_snoc .down _).mpr
          ⟨fun t ↦ le_trans (Nat.le_succ k) (by simpa using τ.2 t), le_rfl⟩⟩
      · rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
        · simp at ht0
        · have ht' : t'.val < p + 1 := by simpa [Fin.val_succ] using htp
          rw [MotzkinPath.height_cons_succ,
            show t' = (⟨t'.val, ht'⟩ : Fin (p + 1)).castSucc from rfl,
            MotzkinPath.height_snoc_castSucc_aux]
          exact Nat.lt_of_succ_le (by simpa using τ.2 ⟨t'.val, ht'⟩)⟩
  have left_inv : Function.LeftInverse invFun toFun := fun ω ↦ by
    apply Subtype.ext; dsimp only [toFun, invFun]
    split <;> rename_i tail hL
    · have hω : ω.1 = .cons .up rfl tail := by
        simpa [MotzkinPath.equivSuccLeft_symm_inl] using
          (MotzkinPath.equivSuccLeft (p + 1) k k).eq_symm_apply.mpr hL
      split <;> rename_i mid hR
      · have h := (MotzkinPath.equivSuccRight p (k + 1) k).eq_symm_apply.mpr hR
        rw [MotzkinPath.equivSuccRight_symm_inr_inr] at h; rw [← h, ← hω]
      · exact False.elim (not_last_up ω.2 hω mid hR)
      · exact False.elim (not_last_level ω.2 hω hR)
    · exact False.elim (not_first_level ω.2 hL)
    · exact False.elim (not_first_down ω.2 tail hL)
  ⟨toFun, invFun, left_inv, fun τ ↦ by
    have h1 : (MotzkinPath.equivSuccLeft (p + 1) k k).symm
          (.inl ((MotzkinPath.equivSuccRight p (k + 1) k).symm
            (.inr (.inr (toFun (invFun τ)).1)))) =
        (MotzkinPath.equivSuccLeft (p + 1) k k).symm
          (.inl ((MotzkinPath.equivSuccRight p (k + 1) k).symm (.inr (.inr τ.1)))) :=
      congrArg Subtype.val (left_inv (invFun τ))
    have h2 := (MotzkinPath.equivSuccLeft (p + 1) k k).symm.injective h1
    have h4 := (MotzkinPath.equivSuccRight p (k + 1) k).symm.injective (Sum.inl.inj h2)
    exact Subtype.ext (Sum.inr.inj (Sum.inr.inj h4))⟩

/-- Multiplicative weight relation under `irredLevelSuccSuccEquiv.symm`. -/
theorem weight3_irredLevelSuccSuccEquiv_symm {R : Type*} [CommMonoid R] (a b c : ℕ → R)
    {p k : ℕ} (τ : MotzkinLevelPath p (k + 1) (k + 1)) :
    ((irredLevelSuccSuccEquiv p k).symm τ).1.weight3 a b c =
      a k * b (k + 1) * τ.1.weight3 a b c := by
  change (MotzkinPath.cons .up (MotzkinStep.nextHeight?_up k)
    (τ.1.snoc .down (MotzkinStep.nextHeight?_down_succ k))).weight3 a b c = _
  rw [MotzkinPath.weight3_cons, MotzkinStep.weight3_up, MotzkinPath.weight3_snoc,
    MotzkinStep.weight3_down, mul_comm (τ.1.weight3 a b c), ← mul_assoc]

/-! ### Weighted path sums, recurrences, and reversal symmetry -/

/-- Weighted sum over all `j → l` Motzkin paths of length `p` staying at height `≥ m`. -/
def motzkinLevelAboveWeightSum {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p m j l : ℕ) : R :=
  ∑ ω : { ω : MotzkinPath p j l // ω.IsLevelAt m }, ω.1.weight3 a b c

theorem motzkinLevelAboveWeightSum_def {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p m j l : ℕ) :
    motzkinLevelAboveWeightSum a b c p m j l =
      ∑ ω : { ω : MotzkinPath p j l // ω.IsLevelAt m }, ω.1.weight3 a b c := rfl

@[simp, grind =] theorem motzkinLevelAboveWeightSum_zero {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (m j l : ℕ) :
    motzkinLevelAboveWeightSum a b c 0 m j l = if m ≤ j ∧ j = l then 1 else 0 := by
  rw [motzkinLevelAboveWeightSum_def]
  by_cases h : m ≤ j ∧ j = l
  · rcases h with ⟨hm, rfl⟩
    have hu : ∀ ω : { ω : MotzkinPath 0 j j // ω.IsLevelAt m },
        ω = ⟨.nil j, (MotzkinPath.isLevelAt_nil m j).mpr hm⟩ := fun ⟨ω, _⟩ ↦ by cases ω; rfl
    rw [Finset.sum_eq_single ⟨.nil j, (MotzkinPath.isLevelAt_nil m j).mpr hm⟩
      (fun ω _ hne ↦ absurd (hu ω) hne) (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    simp [hm]
  · have : IsEmpty { ω : MotzkinPath 0 j l // ω.IsLevelAt m } :=
      ⟨fun ⟨ω, hω⟩ ↦ by cases ω; exact h ⟨(MotzkinPath.isLevelAt_nil m j).mp hω, rfl⟩⟩
    simp [h]

private lemma sum_subtype_eq_sum_ite {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : { x : α // P x }, f x.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun x ↦ if P x then f x else 0),
    Finset.sum_congr rfl fun x _ ↦ ite_eq_left x.2,
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right x.2, add_zero]

private lemma sum_ite_isLevel_cons {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {p m j k l : ℕ} (s : MotzkinStep) (hs : s.nextHeight? j = some k) (hm : m ≤ j) :
    (∑ t : MotzkinPath p k l,
      if (MotzkinPath.cons s hs t).IsLevelAt m then (MotzkinPath.cons s hs t).weight3 a b c
      else 0) =
      s.weight3 a b c j *
        ∑ t : MotzkinPath p k l, if t.IsLevelAt m then t.weight3 a b c else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [MotzkinPath.isLevelAt_cons, MotzkinPath.weight3_cons, hm, true_and, mul_ite, mul_zero]

private lemma sum_ite_isLevel_cons_down {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {p m j' l : ℕ} (hm : m ≤ j' + 1) :
    (∑ y : MotzkinPath p j' l,
      if ((MotzkinPath.equivSuccLeft p (j' + 1) l).symm (.inr (.inr y))).IsLevelAt m then
        ((MotzkinPath.equivSuccLeft p (j' + 1) l).symm (.inr (.inr y))).weight3 a b c
      else 0) =
      if m < j' + 1 then
        b (j' + 1) * ∑ t : MotzkinPath p j' l, if t.IsLevelAt m then t.weight3 a b c else 0
      else 0 := by
  by_cases hmj : m < j' + 1
  · rw [ite_eq_left hmj]
    exact sum_ite_isLevel_cons a b c .down (MotzkinStep.nextHeight?_down_succ j') hm
  · rw [ite_eq_right hmj]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    change (if (MotzkinPath.cons .down (MotzkinStep.nextHeight?_down_succ j') y).IsLevelAt m
      then _ else 0) = 0
    simp only [MotzkinPath.isLevelAt_cons]
    exact ite_eq_right fun hy ↦ by have h0 := hy.2 0; simp at h0; omega

/-- First-step recurrence for `motzkinLevelAboveWeightSum` at `m ≤ j`. -/
theorem motzkinLevelAboveWeightSum_succ_left {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (p : ℕ) {m j l : ℕ} (hm : m ≤ j) :
    motzkinLevelAboveWeightSum a b c (p + 1) m j l =
      a j * motzkinLevelAboveWeightSum a b c p m (j + 1) l +
        c j * motzkinLevelAboveWeightSum a b c p m j l +
        if m < j then b j * motzkinLevelAboveWeightSum a b c p m (j - 1) l else 0 := by
  simp only [motzkinLevelAboveWeightSum_def, sum_subtype_eq_sum_ite]
  cases j with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    let _ : Fintype (MotzkinPath p 1 l ⊕ MotzkinPath p 0 l ⊕ Empty) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft p 0 l).symm _
      (fun ω ↦ if ω.IsLevelAt 0 then ω.weight3 a b c else 0) (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hempty : (∑ y : Empty, if ((MotzkinPath.equivSuccLeft p 0 l).symm
        (.inr (.inr y))).IsLevelAt 0 then ((MotzkinPath.equivSuccLeft p 0 l).symm
          (.inr (.inr y))).weight3 a b c else 0) = 0 := Fintype.sum_empty _
    rw [hempty, add_zero]
    erw [sum_ite_isLevel_cons a b c .up (MotzkinStep.nextHeight?_up 0) hm,
      sum_ite_isLevel_cons a b c .level (MotzkinStep.nextHeight?_level 0) hm]
    simp only [MotzkinStep.weight3_up, MotzkinStep.weight3_level, lt_self_iff_false, ↓reduceIte,
      add_zero]
  | succ j' =>
    let _ : Fintype (MotzkinPath p (j' + 2) l ⊕ MotzkinPath p (j' + 1) l ⊕
      MotzkinPath p j' l) := inferInstance
    rw [← Fintype.sum_equiv (MotzkinPath.equivSuccLeft p (j' + 1) l).symm _
      (fun ω ↦ if ω.IsLevelAt m then ω.weight3 a b c else 0) (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, sum_ite_isLevel_cons_down a b c hm]
    erw [sum_ite_isLevel_cons a b c .up (MotzkinStep.nextHeight?_up (j' + 1)) hm,
      sum_ite_isLevel_cons a b c .level (MotzkinStep.nextHeight?_level (j' + 1)) hm]
    simp

/-- First-drop decomposition for `motzkinLevelAboveWeightSum`: any path from `j > k` to `k`
staying at height `≥ k` splits uniquely at its first visit to height `k`. -/
theorem motzkinLevelAboveWeightSum_first_drop {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (p : ℕ) {k j : ℕ} (hkj : k < j) :
    motzkinLevelAboveWeightSum a b c p k j k =
      ∑ r ∈ Finset.range p,
        motzkinLevelAboveWeightSum a b c r (k + 1) j (k + 1) *
          (b (k + 1) * motzkinLevelAboveWeightSum a b c (p - 1 - r) k k k) := by
  induction p generalizing j with
  | zero => simp [show j ≠ k by omega]
  | succ p ih =>
    rw [motzkinLevelAboveWeightSum_succ_left a b c p (le_of_lt hkj), ite_eq_left hkj,
      Finset.sum_range_succ']
    have h0 : motzkinLevelAboveWeightSum a b c 0 (k + 1) j (k + 1) *
          (b (k + 1) * motzkinLevelAboveWeightSum a b c (p + 1 - 1 - 0) k k k) =
        if j = k + 1 then b (k + 1) * motzkinLevelAboveWeightSum a b c p k k k else 0 := by
      simp only [motzkinLevelAboveWeightSum_zero, Nat.add_sub_cancel, Nat.sub_zero]
      split_ifs <;> simp_all
    have hstep : ∀ r ∈ Finset.range p,
        motzkinLevelAboveWeightSum a b c (r + 1) (k + 1) j (k + 1) *
          (b (k + 1) * motzkinLevelAboveWeightSum a b c (p + 1 - 1 - (r + 1)) k k k) =
        a j * (motzkinLevelAboveWeightSum a b c r (k + 1) (j + 1) (k + 1) *
            (b (k + 1) * motzkinLevelAboveWeightSum a b c (p - 1 - r) k k k)) +
          c j * (motzkinLevelAboveWeightSum a b c r (k + 1) j (k + 1) *
            (b (k + 1) * motzkinLevelAboveWeightSum a b c (p - 1 - r) k k k)) +
          if k + 1 < j then b j * (motzkinLevelAboveWeightSum a b c r (k + 1) (j - 1) (k + 1) *
              (b (k + 1) * motzkinLevelAboveWeightSum a b c (p - 1 - r) k k k)) else 0 :=
      fun r _ ↦ by
        rw [motzkinLevelAboveWeightSum_succ_left a b c r (by omega : k + 1 ≤ j),
          show p + 1 - 1 - (r + 1) = p - 1 - r by omega]
        by_cases hkj1 : k + 1 < j <;> simp [hkj1] <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← ih (by omega : k < j + 1), ← ih hkj, h0]
    by_cases hkj1 : k + 1 < j
    · simp only [ite_eq_left hkj1, ← Finset.mul_sum, ite_eq_right (by omega : j ≠ k + 1), add_zero]
      rw [ih (by omega : k < j - 1)]
    · obtain rfl : j = k + 1 := by omega
      simp

/-- Weighted sum over all level-`k → l` Motzkin paths of length `p` with up-weights `a`,
down-weights `b`, and level-weights `c`. -/
def motzkinLevelWeightSum {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p k l : ℕ) : R :=
  ∑ ω : MotzkinLevelPath p k l, ω.1.weight3 a b c

theorem motzkinLevelWeightSum_def {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p k l : ℕ) :
    motzkinLevelWeightSum a b c p k l = ∑ ω : MotzkinLevelPath p k l, ω.1.weight3 a b c := rfl

theorem motzkinLevelWeightSum_eq_above {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p k l : ℕ) :
    motzkinLevelWeightSum a b c p k l = motzkinLevelAboveWeightSum a b c p (min k l) k l := rfl

@[simp, grind =] theorem motzkinLevelWeightSum_zero {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (k l : ℕ) :
    motzkinLevelWeightSum a b c 0 k l = if k = l then 1 else 0 := by
  rw [motzkinLevelWeightSum_eq_above, motzkinLevelAboveWeightSum_zero]
  by_cases h : k = l <;> simp [h]

/-- Vertical-shift reduction of `motzkinLevelWeightSum` down to `k - min k l → l - min k l`. -/
theorem motzkinLevelWeightSum_shift {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p k l : ℕ) :
    motzkinLevelWeightSum a b c p k l =
      ∑ τ : MotzkinPath p (k - min k l) (l - min k l),
        τ.weight3 (fun y ↦ a (min k l + y)) (fun y ↦ b (min k l + y))
          (fun y ↦ c (min k l + y)) :=
  Fintype.sum_equiv (motzkinLevelPathEquiv p k l) _ _ fun ω ↦
    (weight3_motzkinLevelPathEquiv a b c ω).symm

/-- When `a ≡ 1` and `k = 0 ∨ l = 0`, `motzkinLevelWeightSum` coincides with `motzkinWeightSum`. -/
theorem motzkinLevelWeightSum_one_left_eq_motzkinWeightSum {R : Type*} [CommSemiring R]
    (b c : ℕ → R) (p : ℕ) {k l : ℕ} (hkl : k = 0 ∨ l = 0) :
    motzkinLevelWeightSum (fun _ ↦ 1) b c p k l = motzkinWeightSum c b p k l := by
  have hmin : min k l = 0 := by rcases hkl with rfl | rfl <;> simp
  rw [motzkinLevelWeightSum_shift, hmin]
  simp only [Nat.sub_zero, Nat.zero_add, MotzkinPath.weight3_one_left, motzkinWeightSum_def]

/-- Path reversal identity for `motzkinLevelWeightSum`. -/
theorem motzkinLevelWeightSum_reverse {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p k l : ℕ) :
    motzkinLevelWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c p l k =
      motzkinLevelWeightSum a b c p k l := by
  rw [motzkinLevelWeightSum_def, ← Fintype.sum_equiv (motzkinLevelPathReverseEquiv p k l)
    (fun ω ↦ ω.1.reverse.weight3 (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c) _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun ω _ ↦ MotzkinPath.weight3_reverse a b c ω.1

/-- First-return recurrence for diagonal level-`k` path sums of length `p + 1`. -/
theorem motzkinLevelWeightSum_self_succ {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p k : ℕ) :
    motzkinLevelWeightSum a b c (p + 1) k k =
      c k * motzkinLevelWeightSum a b c p k k +
        ∑ r ∈ Finset.range p,
          motzkinLevelWeightSum a b c r (k + 1) (k + 1) *
            (a k * b (k + 1) * motzkinLevelWeightSum a b c (p - 1 - r) k k) := by
  rw [motzkinLevelWeightSum_eq_above,
    motzkinLevelAboveWeightSum_succ_left a b c p (min_le_left k k),
    min_self, ite_eq_right (lt_irrefl k), add_zero]
  cases p with
  | zero => simp [motzkinLevelWeightSum_zero]
  | succ p' =>
    rw [motzkinLevelAboveWeightSum_first_drop a b c (p' + 1) (Nat.lt_succ_self k), Finset.mul_sum]
    have hcongr : ∀ r ∈ Finset.range (p' + 1),
        a k * (motzkinLevelAboveWeightSum a b c r (k + 1) (k + 1) (k + 1) *
          (b (k + 1) * motzkinLevelAboveWeightSum a b c (p' + 1 - 1 - r) k k k)) =
        motzkinLevelWeightSum a b c r (k + 1) (k + 1) *
          (a k * b (k + 1) * motzkinLevelWeightSum a b c (p' + 1 - 1 - r) k k) := fun r _ ↦ by
      simp only [motzkinLevelWeightSum_eq_above, min_self]; ring
    rw [Finset.sum_congr rfl hcongr, motzkinLevelWeightSum_eq_above, min_self, add_comm]

/-- Diagonal level-`k` path sums are invariant under swapping `(a, b)` along path reversal. -/
theorem motzkinLevelWeightSum_self_reverse {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p k : ℕ) :
    motzkinLevelWeightSum (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c p k k =
      motzkinLevelWeightSum a b c p k k :=
  motzkinLevelWeightSum_reverse a b c p k k

/-- Weighted sum over irreducible level-`k` Motzkin paths of length `p`. -/
def motzkinIrredWeightSum {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p k : ℕ) : R :=
  ∑ ω : { ω : MotzkinPath p k k // ω.IsIrredLevel k }, ω.1.weight3 a b c

theorem motzkinIrredWeightSum_def {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (p k : ℕ) :
    motzkinIrredWeightSum a b c p k =
      ∑ ω : { ω : MotzkinPath p k k // ω.IsIrredLevel k }, ω.1.weight3 a b c := rfl

@[simp, grind =] theorem motzkinIrredWeightSum_zero {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (a b c : ℕ → R) (k : ℕ) : motzkinIrredWeightSum a b c 0 k = 0 := by
  have := MotzkinPath.isEmpty_irredLevel_zero k
  rw [motzkinIrredWeightSum_def, Fintype.sum_empty]

@[simp, grind =] theorem motzkinIrredWeightSum_one {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (k : ℕ) : motzkinIrredWeightSum a b c 1 k = c k := by
  rw [motzkinIrredWeightSum_def, Fintype.sum_unique]
  change (MotzkinPath.cons .level (MotzkinStep.nextHeight?_level k) (.nil k)).weight3 a b c = c k
  simp

@[simp, grind =] theorem motzkinIrredWeightSum_succ_succ {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (p k : ℕ) :
    motzkinIrredWeightSum a b c (p + 2) k =
      a k * b (k + 1) * motzkinLevelWeightSum a b c p (k + 1) (k + 1) := by
  rw [motzkinIrredWeightSum_def, motzkinLevelWeightSum_def,
    ← Fintype.sum_equiv (irredLevelSuccSuccEquiv p k).symm _ (fun ω ↦ ω.1.weight3 a b c)
      (fun τ ↦ (weight3_irredLevelSuccSuccEquiv_symm a b c τ).symm), Finset.mul_sum]

/-! ### Univariate generating series in `R⟦X⟧` and Flajolet's master identity -/

/-- Univariate generating series in `R⟦X⟧` enumerating level-`k → l` Motzkin paths weighted by
`(a, b, c)`: `∑_p motzkinLevelWeightSum a b c p k l * X ^ p`. -/
def motzkinLevelSeries {R : Type*} [Semiring R] (a b c : ℕ → R) (k l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun p ↦ motzkinLevelWeightSum a b c p k l

theorem motzkinLevelSeries_def {R : Type*} [Semiring R] (a b c : ℕ → R) (k l : ℕ) :
    motzkinLevelSeries a b c k l = PowerSeries.mk fun p ↦ motzkinLevelWeightSum a b c p k l := rfl

@[simp, grind =] theorem coeff_motzkinLevelSeries {R : Type*} [Semiring R]
    (a b c : ℕ → R) (p k l : ℕ) :
    PowerSeries.coeff p (motzkinLevelSeries a b c k l) = motzkinLevelWeightSum a b c p k l :=
  PowerSeries.coeff_mk p _

@[simp] theorem constantCoeff_motzkinLevelSeries {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (k l : ℕ) :
    PowerSeries.constantCoeff (motzkinLevelSeries a b c k l) = if k = l then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motzkinLevelSeries,
    motzkinLevelWeightSum_zero]

/-- Diagonal generating series `motzkinLevelSeries a b c k k` is a unit in `R⟦X⟧`. -/
theorem isUnit_motzkinLevelSeries_self {R : Type*} [CommRing R] (a b c : ℕ → R) (k : ℕ) :
    IsUnit (motzkinLevelSeries a b c k k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_motzkinLevelSeries, ite_eq_left rfl]
  exact isUnit_one

/-- Ring homomorphisms commute with `motzkinLevelSeries`. -/
theorem map_motzkinLevelSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (a b c : ℕ → R) (k l : ℕ) :
    PowerSeries.map φ (motzkinLevelSeries a b c k l) =
      motzkinLevelSeries (fun i ↦ φ (a i)) (fun i ↦ φ (b i)) (fun i ↦ φ (c i)) k l := by
  ext p
  rw [PowerSeries.coeff_map, coeff_motzkinLevelSeries, coeff_motzkinLevelSeries,
    motzkinLevelWeightSum_def, motzkinLevelWeightSum_def, map_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ MotzkinPath.map_weight3 (φ : R →*₀ S) a b c ω.1

private lemma motzkinLevelSeries_reverse {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (k l : ℕ) :
    motzkinLevelSeries (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c l k =
      motzkinLevelSeries a b c k l := by
  ext p; simp [motzkinLevelWeightSum_reverse]

/-- Univariate generating series in `R⟦X⟧` of irreducible level-`k` Motzkin paths. -/
def motzkinIrredSeries {R : Type*} [Semiring R] (a b c : ℕ → R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun p ↦ motzkinIrredWeightSum a b c p k

theorem motzkinIrredSeries_def {R : Type*} [Semiring R] (a b c : ℕ → R) (k : ℕ) :
    motzkinIrredSeries a b c k = PowerSeries.mk fun p ↦ motzkinIrredWeightSum a b c p k := rfl

@[simp, grind =] theorem coeff_motzkinIrredSeries {R : Type*} [Semiring R]
    (a b c : ℕ → R) (p k : ℕ) :
    PowerSeries.coeff p (motzkinIrredSeries a b c k) = motzkinIrredWeightSum a b c p k :=
  PowerSeries.coeff_mk p _

@[simp] theorem constantCoeff_motzkinIrredSeries {R : Type*} [Semiring R]
    (a b c : ℕ → R) (k : ℕ) :
    PowerSeries.constantCoeff (motzkinIrredSeries a b c k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motzkinIrredSeries,
    motzkinIrredWeightSum_zero]

private lemma coeff_X_mul_zero {R : Type*} [Semiring R] (f : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_X_mul_succ {R : Type*} [Semiring R] (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun r s ↦
      PowerSeries.coeff r PowerSeries.X * PowerSeries.coeff s f), Finset.sum_eq_single 1
      (fun b _ hb ↦ by rw [PowerSeries.coeff_X, ite_eq_right hb, zero_mul])
      (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn)]
  simp

/-- Irreducible level-`k` decomposition (`eq.master.2`):
`f_k^⋆ = c_k X + a_k b_{k+1} X^2 f_{k+1}` in `R⟦X⟧`. -/
theorem motzkinIrredSeries_eq {R : Type*} [CommSemiring R] (a b c : ℕ → R) (k : ℕ) :
    motzkinIrredSeries a b c k =
      PowerSeries.C (c k) * PowerSeries.X +
        PowerSeries.C (a k * b (k + 1)) * PowerSeries.X ^ 2 *
          motzkinLevelSeries a b c (k + 1) (k + 1) := by
  ext p
  rcases p with _ | _ | p'
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [show PowerSeries.C (c k) * PowerSeries.X = PowerSeries.X * PowerSeries.C (c k) by ring,
      mul_assoc, pow_two, coeff_X_mul_zero]
  · rw [coeff_motzkinIrredSeries, motzkinIrredWeightSum_succ_succ, map_add,
      show PowerSeries.C (c k) * PowerSeries.X = PowerSeries.X * PowerSeries.C (c k) by ring,
      coeff_X_mul_succ, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero p'), zero_add,
      mul_assoc (PowerSeries.C (a k * b (k + 1))), PowerSeries.coeff_C_mul, pow_two,
      mul_assoc PowerSeries.X PowerSeries.X, coeff_X_mul_succ, coeff_X_mul_succ,
      coeff_motzkinLevelSeries]

/-- First-return equation (`eq.master.1`): `f_k = 1 + f_k^⋆ * f_k` in `R⟦X⟧`. -/
theorem motzkinLevelSeries_self_eq_one_add_irred_mul {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) (k : ℕ) :
    motzkinLevelSeries a b c k k =
      1 + motzkinIrredSeries a b c k * motzkinLevelSeries a b c k k := by
  ext p
  cases p with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ p' =>
    rw [coeff_motzkinLevelSeries, motzkinLevelWeightSum_self_succ, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero p'), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun r s ↦
        PowerSeries.coeff r (motzkinIrredSeries a b c k) *
          PowerSeries.coeff s (motzkinLevelSeries a b c k k)),
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, coeff_motzkinIrredSeries, motzkinIrredWeightSum_zero, zero_mul,
      add_zero]
    cases p' with
    | zero => simp
    | succ p'' =>
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, coeff_motzkinLevelSeries,
        show (0 + 1 : ℕ) = 1 from rfl, motzkinIrredWeightSum_one]
      rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show r + 1 + 1 = r + 2 by omega, motzkinIrredWeightSum_succ_succ,
        show p'' + 1 + 1 - (r + 2) = p'' - r by omega]; ring

/-- Master recurrence (`eq.master.3`): `(1 - c_k X - a_k b_{k+1} X^2 f_{k+1}) * f_k = 1` in `R⟦X⟧`.
-/
theorem motzkinLevelSeries_self_mul_shift {R : Type*} [CommRing R] (a b c : ℕ → R) (k : ℕ) :
    (1 - PowerSeries.C (c k) * PowerSeries.X -
        PowerSeries.C (a k * b (k + 1)) * PowerSeries.X ^ 2 *
          motzkinLevelSeries a b c (k + 1) (k + 1)) *
      motzkinLevelSeries a b c k k = 1 := by
  have h := motzkinLevelSeries_self_eq_one_add_irred_mul a b c k
  rw [motzkinIrredSeries_eq] at h; linear_combination h

/-- Product form of Flajolet's master theorem in `R⟦X⟧`. -/
theorem motzkinLevelSeries_self_mul_cfLimit {R : Type*} [CommRing R] (a b c : ℕ → R) (k : ℕ) :
    motzkinLevelSeries a b c k k *
      PowerSeries.cfLimit (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
        (fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2)) = 1 := by
  let A : ℕ → R⟦X⟧ := fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X
  let B : ℕ → R⟦X⟧ := fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2)
  let g : ℕ → R⟦X⟧ := fun j ↦ Ring.inverse (motzkinLevelSeries a b c (k + j) (k + j))
  have hf_u : ∀ j, IsUnit (motzkinLevelSeries a b c (k + j) (k + j)) :=
    fun j ↦ isUnit_motzkinLevelSeries_self a b c (k + j)
  have hg : ∀ j, g j = A j + B j * Ring.inverse (g (j + 1)) := fun j ↦ by
    have h1 : (A j + B j * Ring.inverse (g (j + 1))) *
        motzkinLevelSeries a b c (k + j) (k + j) =
        g j * motzkinLevelSeries a b c (k + j) (k + j) := by
      rw [Ring.inverse_inverse (hf_u (j + 1)), Ring.inverse_mul_cancel _ (hf_u j)]
      simpa only [A, B, Nat.add_assoc, sub_eq_add_neg, neg_mul] using
        motzkinLevelSeries_self_mul_shift a b c (k + j)
    exact ((hf_u j).mul_right_cancel h1).symm
  rw [← PowerSeries.eq_cfLimit_of_shift (fun j ↦ by simp [A]) (fun j ↦ by simp [B]) hg]
  simpa only [g, Nat.add_zero] using Ring.mul_inverse_cancel _ (hf_u 0)

/-- **Flajolet's master theorem** in univariate formal power series `R⟦X⟧`:
`motzkinLevelSeries a b c k k` equals `Ring.inverse (PowerSeries.cfLimit ...)` for partial
denominators `1 - C (c (k + j)) * X` and partial numerators
`-(C (a (k + j) * b (k + j + 1)) * X^2)`. -/
theorem motzkinLevelSeries_self_eq_cfLimit {R : Type*} [CommRing R] (a b c : ℕ → R) (k : ℕ) :
    motzkinLevelSeries a b c k k =
      Ring.inverse (PowerSeries.cfLimit (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
        (fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2))) := by
  let L := PowerSeries.cfLimit (fun j ↦ 1 - PowerSeries.C (c (k + j)) * PowerSeries.X)
    (fun j ↦ -(PowerSeries.C (a (k + j) * b (k + j + 1)) * PowerSeries.X ^ 2))
  have hLu : IsUnit L := PowerSeries.isUnit_cfLimit (by simp) (by simp)
  exact hLu.mul_right_cancel
    ((motzkinLevelSeries_self_mul_cfLimit a b c k).trans (Ring.inverse_mul_cancel L hLu).symm)

/-! ### Off-diagonal recurrences and Goulden--Jackson--Viennot factorization -/

/-- Right-side recurrence for `motzkinLevelSeries a b c k l` when `l < k`. -/
theorem motzkinLevelSeries_recurrence_gt_right {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {k l : ℕ} (hlk : l < k) :
    motzkinLevelSeries a b c k l =
      motzkinLevelSeries a b c k (l + 1) * (PowerSeries.C (b (l + 1)) * PowerSeries.X) *
        motzkinLevelSeries a b c l l := by
  ext p
  rw [coeff_motzkinLevelSeries, motzkinLevelWeightSum_eq_above,
    show min k l = l from min_eq_right (le_of_lt hlk),
    motzkinLevelAboveWeightSum_first_drop a b c p hlk]
  cases p with
  | zero => simp
  | succ p' =>
    rw [mul_assoc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f :=
      fun r s ↦ PowerSeries.coeff r (motzkinLevelSeries a b c k (l + 1)) *
        PowerSeries.coeff s (PowerSeries.C (b (l + 1)) * PowerSeries.X *
          motzkinLevelSeries a b c l l))]
    conv_rhs => rw [Nat.succ_eq_add_one, Finset.sum_range_succ, Nat.sub_self,
      mul_assoc (PowerSeries.C (b (l + 1))), PowerSeries.coeff_C_mul, coeff_X_mul_zero,
      mul_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrp : r < p' + 1 := Finset.mem_range.mp hr
    simp only [coeff_motzkinLevelSeries, motzkinLevelWeightSum_eq_above,
      show min k (l + 1) = l + 1 from min_eq_right hlk, PowerSeries.coeff_C_mul,
      show p' + 1 - r = (p' - r) + 1 by omega, coeff_X_mul_succ, min_self, Nat.add_sub_cancel]

/-- Off-diagonal recurrence for `motzkinLevelSeries a b c k l` when `k < l`:
last visit to height `k` followed by an up-step `k → k + 1`. -/
theorem motzkinLevelSeries_recurrence_lt {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {k l : ℕ} (hkl : k < l) :
    motzkinLevelSeries a b c k l =
      motzkinLevelSeries a b c k k * (PowerSeries.C (a k) * PowerSeries.X) *
        motzkinLevelSeries a b c (k + 1) l := by
  rw [← motzkinLevelSeries_reverse a b c k l,
    motzkinLevelSeries_recurrence_gt_right (fun i ↦ b (i + 1)) (fun i ↦ a (i - 1)) c hkl,
    Nat.add_sub_cancel, motzkinLevelSeries_reverse, motzkinLevelSeries_reverse]
  ring

/-- Goulden--Jackson--Viennot product formula for `motzkinLevelSeries a b c k l` when `k ≤ l`. -/
theorem motzkinLevelSeries_eq_prod_of_le {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {k l : ℕ} (hkl : k ≤ l) :
    motzkinLevelSeries a b c k l =
      (∏ j ∈ Finset.Ico k l,
          motzkinLevelSeries a b c j j * (PowerSeries.C (a j) * PowerSeries.X)) *
        motzkinLevelSeries a b c l l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [motzkinLevelSeries_recurrence_lt a b c (by omega : k < k + (d + 1)),
      show k + (d + 1) = (k + 1) + d by omega, ih (k := k + 1) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : k < (k + 1) + d)]
    ring

/-- Goulden--Jackson--Viennot product formula for `motzkinLevelSeries a b c k l` when `l ≤ k`. -/
theorem motzkinLevelSeries_eq_prod_of_ge {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {k l : ℕ} (hlk : l ≤ k) :
    motzkinLevelSeries a b c k l =
      motzkinLevelSeries a b c k k *
        ∏ j ∈ Finset.Ico l k,
          PowerSeries.C (b (j + 1)) * PowerSeries.X * motzkinLevelSeries a b c j j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    rw [motzkinLevelSeries_recurrence_gt_right a b c (by omega : l < l + (d + 1)),
      show l + (d + 1) = (l + 1) + d by omega, ih (l := l + 1) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : l < (l + 1) + d)]
    ring

/-- Left-side recurrence for `motzkinLevelSeries a b c k l` when `l < k`:
first exit below `k` via a down-step `k → k - 1`. -/
theorem motzkinLevelSeries_recurrence_gt {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {k l : ℕ} (hlk : l < k) :
    motzkinLevelSeries a b c k l =
      motzkinLevelSeries a b c k k * (PowerSeries.C (b k) * PowerSeries.X) *
        motzkinLevelSeries a b c (k - 1) l := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, motzkinLevelSeries_eq_prod_of_ge a b c (le_of_lt hlk),
    motzkinLevelSeries_eq_prod_of_ge a b c (Nat.le_of_lt_succ hlk),
    Finset.prod_Ico_succ_top (Nat.le_of_lt_succ hlk)]
  ring

/-- Unified **Goulden--Jackson--Viennot off-diagonal factorization** in `R⟦X⟧`. -/
theorem motzkinLevelSeries_eq_prod {R : Type*} [CommSemiring R] (a b c : ℕ → R) (k l : ℕ) :
    motzkinLevelSeries a b c k l =
      if k ≤ l then
        (∏ j ∈ Finset.Ico k l,
            motzkinLevelSeries a b c j j * (PowerSeries.C (a j) * PowerSeries.X)) *
          motzkinLevelSeries a b c l l
      else
        motzkinLevelSeries a b c k k *
          ∏ j ∈ Finset.Ico l k,
            PowerSeries.C (b (j + 1)) * PowerSeries.X * motzkinLevelSeries a b c j j := by
  split_ifs with h
  · exact motzkinLevelSeries_eq_prod_of_le a b c h
  · exact motzkinLevelSeries_eq_prod_of_ge a b c (le_of_not_ge h)

end Combinatorics
