module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import PaperLib.GroupTheory.Sequenceable.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.Sequenceable.AbelianInduction

/-!
# Odd-Order Solvable Normal Extension Theorem for Terraces

This module formalizes the Anderson–Ihrig normal extension theorem for terraces across normal
odd-order abelian and solvable subgroups of finite groups.

Given an additive group `A`, an *even-odd balanced additive terrace* (`IsAddBalancedTerrace`) is a
bijective sequence `y : Fin (2 * k + 1) → A` with `y 0 = 0` whose odd-step consecutive differences
`d_{2r + 1}` and even-step consecutive differences `d_{2r + 2}` each represent every nonzero inverse
pair `{a, -a}` in `A` uniquely. We construct balanced additive terraces on odd cyclic groups via
Williams's alternating sequence, extend them to direct products by a signed snake traversal, and
deduce via primary decomposition that every finite commutative additive group of odd cardinality
admits a balanced additive terrace. We then lift terraces from `M ⧸ N` to `M` across any normal
odd-order commutative subgroup `N` using twisted conjugation-inversion automorphisms, and across any
normal odd-order solvable subgroup `N` by strong induction on `Nat.card N` along its commutator
subgroup.

## Main definitions

* `PaperLib.AndersonIhrig.IsAddBalancedTerrace`: even-odd balanced additive terrace on an additive
  group of odd size `2 * k + 1`.

## Main results

* `PaperLib.AndersonIhrig.exists_isAddBalancedTerrace_zmod_odd`: Williams's alternating sequence is
  an even-odd balanced additive terrace on `ZMod (2 * k + 1)`.
* `PaperLib.AndersonIhrig.exists_isAddBalancedTerrace_prod`: direct product of two finite additive
  commutative groups with even-odd balanced additive terraces admits one via a snake product.
* `PaperLib.AndersonIhrig.exists_isAddBalancedTerrace_of_odd`: every finite additive commutative
  group of odd cardinality admits an even-odd balanced additive terrace.
* `PaperLib.AndersonIhrig.isTerraced_of_odd_isMulCommutative_normal`: if `N` is a normal commutative
  subgroup of odd cardinality in a finite group `M` and `M ⧸ N` is terraced, then `M` is terraced.
* `PaperLib.AndersonIhrig.isTerraced_of_odd_isSolvable_normal`: if `N` is a normal solvable subgroup
  of odd cardinality in a finite group `M` and `M ⧸ N` is terraced, then `M` is terraced.

## References

* E. J. Williams, *Experimental designs balanced for the estimation of residual effects of
  treatments*, Austral. J. Sci. Res. Ser. A **2** (1949), 149–168.
* B. A. Anderson and E. C. Ihrig, *All groups of odd order have starter-translate 2-sequencings*,
  Australas. J. Combin. **6** (1992), 135–146.
* B. A. Anderson and E. C. Ihrig, *Every finite solvable group with a unique element of order two,
  except the quaternion group, has a symmetric sequencing*, J. Combin. Des. **1** (1993), no. 1,
  3–14.
-/

public section

namespace PaperLib.AndersonIhrig

/-! ### 1. Even-Odd Balanced Additive Terraces and Odd Cyclic Groups -/

/-- An even-odd balanced additive terrace on an additive group `A` of size `2 * k + 1`: `y 0 = 0`,
`y` is bijective, and both the odd-indexed consecutive differences `d_{2r + 1}` and the even-indexed
consecutive differences `d_{2r + 2}` (`0 ≤ r < k`) hit every nonzero inverse pair `{a, -a}` in `A`
uniquely. -/
@[expose]
def IsAddBalancedTerrace {A : Type*} [AddGroup A] {k : ℕ} (y : Fin (2 * k + 1) → A) : Prop :=
  y 0 = 0 ∧ Function.Bijective y ∧
    (∀ a : A, a ≠ 0 → ∃! r : Fin k,
      addConsecutiveDiff y ⟨2 * r.1 + 1, by omega⟩ = a ∨
        addConsecutiveDiff y ⟨2 * r.1 + 1, by omega⟩ = -a) ∧
    (∀ a : A, a ≠ 0 → ∃! r : Fin k,
      addConsecutiveDiff y ⟨2 * r.1 + 2, by omega⟩ = a ∨
        addConsecutiveDiff y ⟨2 * r.1 + 2, by omega⟩ = -a)

private lemma isAddBalancedTerrace_comp_addEquiv {A B : Type*} [AddGroup A] [AddGroup B] {k : ℕ}
    (e : A ≃+ B) {y : Fin (2 * k + 1) → A} (hy : IsAddBalancedTerrace y) :
    IsAddBalancedTerrace (e ∘ y) := by
  rcases hy with ⟨hy0, hbij, hodd, heven⟩
  have hiff : ∀ (idx : Fin (2 * k + 1)) (b : B),
      (addConsecutiveDiff (e ∘ y) idx = b ∨ addConsecutiveDiff (e ∘ y) idx = -b) ↔
      (addConsecutiveDiff y idx = e.symm b ∨ addConsecutiveDiff y idx = -e.symm b) := fun idx b ↦ by
    rw [e.addConsecutiveDiff_comp, ← map_neg e.symm, e.eq_symm_apply, e.eq_symm_apply]
  refine ⟨by simp [hy0], e.bijective.comp hbij, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have ha : e.symm b ≠ 0 := fun h0 ↦ hb (by simpa using congr_arg e h0)
    obtain ⟨r₀, hr₀, huniq⟩ := hodd (e.symm b) ha
    exact ⟨r₀, (hiff _ b).mpr hr₀, fun r hr ↦ huniq r ((hiff _ b).mp hr)⟩
  · have ha : e.symm b ≠ 0 := fun h0 ↦ hb (by simpa using congr_arg e h0)
    obtain ⟨r₀, hr₀, huniq⟩ := heven (e.symm b) ha
    exact ⟨r₀, (hiff _ b).mpr hr₀, fun r hr ↦ huniq r ((hiff _ b).mp hr)⟩

private def williamsZModSeq (k : ℕ) (i : Fin (2 * k + 1)) : ZMod (2 * k + 1) :=
  if i.1 = 0 then 0
  else if i.1 % 2 = 1 then (((i.1 + 1) / 2 : ℕ) : ZMod (2 * k + 1))
  else -(((i.1 / 2 : ℕ) : ZMod (2 * k + 1)))

private def williamsZModInv (k : ℕ) (u : ZMod (2 * k + 1)) : Fin (2 * k + 1) :=
  if h0 : u.val = 0 then ⟨0, by omega⟩
  else if hk : u.val ≤ k then ⟨2 * u.val - 1, by omega⟩
  else ⟨2 * (2 * k + 1 - u.val), by have hlt := u.val_lt; omega⟩

private lemma zmod_neg_natCast_of_le {k m : ℕ} (hm : m ≤ 2 * k + 1) :
    -((m : ℕ) : ZMod (2 * k + 1)) = ((2 * k + 1 - m : ℕ) : ZMod (2 * k + 1)) := by
  symm
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
  have hsum : 2 * k + 1 - m + m = 2 * k + 1 := by omega
  rw [hsum, ZMod.natCast_self]

private lemma williamsZModSeq_bijective (k : ℕ) : Function.Bijective (williamsZModSeq k) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨williamsZModInv k, fun i ↦ ?_, fun u ↦ ?_⟩
  · rcases i with ⟨n, hn⟩
    dsimp only [williamsZModSeq, williamsZModInv]
    by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hodd : n % 2 = 1
      · have hm_lt : (n + 1) / 2 < 2 * k + 1 := by omega
        have hm_nz : (n + 1) / 2 ≠ 0 := by omega
        have hm_le : (n + 1) / 2 ≤ k := by omega
        simp only [hn0, hodd, ↓reduceIte, ZMod.val_natCast_of_lt hm_lt, hm_nz, hm_le, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · have hsub_lt : 2 * k + 1 - n / 2 < 2 * k + 1 := by omega
        have hsub_nz : 2 * k + 1 - n / 2 ≠ 0 := by omega
        have hsub_gt : ¬ 2 * k + 1 - n / 2 ≤ k := by omega
        simp only [hn0, hodd, ↓reduceIte, zmod_neg_natCast_of_le (show n / 2 ≤ 2 * k + 1 by omega),
          ZMod.val_natCast_of_lt hsub_lt, hsub_nz, hsub_gt, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
  · have hlt := u.val_lt
    dsimp only [williamsZModInv, williamsZModSeq]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceDIte, ↓reduceIte]
      rw [← ZMod.natCast_zmod_val u, hu0, Nat.cast_zero]
    · by_cases huk : u.val ≤ k
      · have hpos : 2 * u.val - 1 ≠ 0 := by omega
        have hmod : (2 * u.val - 1) % 2 = 1 := by omega
        have hdiv : (2 * u.val - 1 + 1) / 2 = u.val := by omega
        simp only [hu0, huk, ↓reduceDIte, hpos, hmod, ↓reduceIte, hdiv, ZMod.natCast_zmod_val]
      · have hpos : 2 * (2 * k + 1 - u.val) ≠ 0 := by omega
        have hmod : ¬ (2 * (2 * k + 1 - u.val)) % 2 = 1 := by omega
        have hdiv : 2 * (2 * k + 1 - u.val) / 2 = 2 * k + 1 - u.val := by omega
        have hsub : 2 * k + 1 - (2 * k + 1 - u.val) = u.val := by omega
        simp only [hu0, huk, ↓reduceDIte, hpos, hmod, ↓reduceIte, hdiv,
          zmod_neg_natCast_of_le (show 2 * k + 1 - u.val ≤ 2 * k + 1 by omega), hsub,
          ZMod.natCast_zmod_val]

private lemma addConsecutiveDiff_williamsZModSeq_odd (k : ℕ) (r : Fin k) :
    addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 1, by omega⟩ =
      ((2 * r.1 + 1 : ℕ) : ZMod (2 * k + 1)) := by
  rw [addConsecutiveDiff_mk_succ]
  dsimp only [williamsZModSeq]
  have h1 : 2 * r.1 + 1 ≠ 0 := by omega
  have h2 : (2 * r.1 + 1) % 2 = 1 := by omega
  have h3 : (2 * r.1 + 1 + 1) / 2 = r.1 + 1 := by omega
  simp only [h1, h2, ↓reduceIte, h3]
  by_cases hr0 : r.1 = 0
  · simp [hr0]
  · have h4 : 2 * r.1 ≠ 0 := by omega
    have h5 : ¬ (2 * r.1) % 2 = 1 := by omega
    have h6 : 2 * r.1 / 2 = r.1 := by omega
    simp only [h4, h5, ↓reduceIte, h6, neg_neg]
    push_cast
    ring

private lemma addConsecutiveDiff_williamsZModSeq_even (k : ℕ) (r : Fin k) :
    addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 2, by omega⟩ =
      -((2 * r.1 + 2 : ℕ) : ZMod (2 * k + 1)) := by
  change addConsecutiveDiff (williamsZModSeq k) ⟨(2 * r.1 + 1) + 1, by omega⟩ = _
  rw [addConsecutiveDiff_mk_succ]
  dsimp only [williamsZModSeq]
  have h1 : 2 * r.1 + 1 ≠ 0 := by omega
  have h2 : (2 * r.1 + 1) % 2 = 1 := by omega
  have h3 : (2 * r.1 + 1 + 1) / 2 = r.1 + 1 := by omega
  have h4 : 2 * r.1 + 1 + 1 ≠ 0 := by omega
  have h5 : ¬ (2 * r.1 + 1 + 1) % 2 = 1 := by omega
  simp only [h1, h2, h4, h5, ↓reduceIte, h3]
  push_cast
  ring

/-- Williams's alternating sequence `0, 1, -1, 2, -2, …, k, -k` is an even-odd balanced additive
terrace on `ZMod (2 * k + 1)`. -/
theorem exists_isAddBalancedTerrace_zmod_odd (k : ℕ) :
    ∃ y : Fin (2 * k + 1) → ZMod (2 * k + 1), IsAddBalancedTerrace y := by
  have hval_bounds : ∀ {a : ZMod (2 * k + 1)}, a ≠ 0 →
      1 ≤ a.val ∧ a.val < 2 * k + 1 ∧ (-a).val = 2 * k + 1 - a.val := by
    intro a ha
    have hlt := a.val_lt
    have hpos : 1 ≤ a.val := by
      by_contra hle
      have h0 : a.val = 0 := by omega
      exact ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
    refine ⟨hpos, hlt, ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [zmod_neg_natCast_of_le (by omega), ZMod.val_natCast_of_lt (by omega)]
  have hcast_eq : ∀ {m : ℕ}, m < 2 * k + 1 → ∀ x : ZMod (2 * k + 1),
      ((m : ℕ) : ZMod (2 * k + 1)) = x ↔ m = x.val := fun hm x ↦
    ⟨fun h ↦ by rw [← h, ZMod.val_natCast_of_lt hm],
     fun h ↦ by rw [h, ZMod.natCast_zmod_val]⟩
  refine ⟨williamsZModSeq k, rfl, williamsZModSeq_bijective k, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨hpos, hlt, hneg⟩ := hval_bounds ha
    have hiff : ∀ r : Fin k,
        (addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 1, by omega⟩ = a ∨
          addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 1, by omega⟩ = -a) ↔
        (2 * r.1 + 1 = a.val ∨ 2 * r.1 + 1 = 2 * k + 1 - a.val) := fun r ↦ by
      rw [addConsecutiveDiff_williamsZModSeq_odd, hcast_eq (by omega) a,
        hcast_eq (by omega) (-a), hneg]
    by_cases hp : a.val % 2 = 1
    · refine ⟨⟨a.val / 2, by omega⟩, (hiff _).mpr (by dsimp only; omega), fun r hr ↦ ?_⟩
      have hr' := (hiff r).mp hr
      exact Fin.ext (by dsimp only; omega)
    · refine ⟨⟨(2 * k - a.val) / 2, by omega⟩, (hiff _).mpr (by dsimp only; omega), fun r hr ↦ ?_⟩
      have hr' := (hiff r).mp hr
      exact Fin.ext (by dsimp only; omega)
  · obtain ⟨hpos, hlt, hneg⟩ := hval_bounds ha
    have hiff : ∀ r : Fin k,
        (addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 2, by omega⟩ = a ∨
          addConsecutiveDiff (williamsZModSeq k) ⟨2 * r.1 + 2, by omega⟩ = -a) ↔
        (2 * r.1 + 2 = 2 * k + 1 - a.val ∨ 2 * r.1 + 2 = a.val) := fun r ↦ by
      rw [addConsecutiveDiff_williamsZModSeq_even, neg_eq_iff_eq_neg, neg_inj,
        hcast_eq (by omega) (-a), hcast_eq (by omega) a, hneg]
    by_cases hp : a.val % 2 = 1
    · refine ⟨⟨(2 * k - 1 - a.val) / 2, by omega⟩,
        (hiff _).mpr (by dsimp only; omega), fun r hr ↦ ?_⟩
      have hr' := (hiff r).mp hr
      exact Fin.ext (by dsimp only; omega)
    · refine ⟨⟨a.val / 2 - 1, by omega⟩, (hiff _).mpr (by dsimp only; omega), fun r hr ↦ ?_⟩
      have hr' := (hiff r).mp hr
      exact Fin.ext (by dsimp only; omega)

/-! ### 2. Snake Traversal Utilities and Direct Product Theorem -/

private def snakeCol (w s j : ℕ) : ℕ :=
  if s % 2 = 0 then j else w - j

private lemma snakeCol_lt {w s j : ℕ} (hj : j < w + 1) : snakeCol w s j < w + 1 := by
  dsimp only [snakeCol]
  split_ifs <;> omega

private lemma snakeCol_involutive {w j : ℕ} (s : ℕ) (hj : j ≤ w) :
    snakeCol w s (snakeCol w s j) = j := by
  dsimp only [snakeCol]
  split_ifs <;> omega

private def sgnAdd {G : Type*} [AddGroup G] (m : ℕ) (v : G) : G :=
  if m % 2 = 0 then v else -v

private lemma sgnAdd_involutive {G : Type*} [AddGroup G] (m : ℕ) (v : G) :
    sgnAdd m (sgnAdd m v) = v := by
  dsimp only [sgnAdd]
  split_ifs <;> simp

private lemma sgnAdd_even {G : Type*} [AddGroup G] {m : ℕ} (hm : m % 2 = 0) (v : G) :
    sgnAdd m v = v := by
  simp [sgnAdd, hm]

private lemma sgnAdd_pred_step {B : Type*} [AddCommGroup B] {m : ℕ} (hm : 1 ≤ m) (v : B) :
    -sgnAdd (m - 1) v + sgnAdd m v = sgnAdd m (v + v) := by
  by_cases h : m % 2 = 0
  · have h1 : ¬ (m - 1) % 2 = 0 := by omega
    simp only [sgnAdd, h, h1, ↓reduceIte, neg_neg]
  · have h1 : (m - 1) % 2 = 0 := by omega
    simp only [sgnAdd, h, h1, ↓reduceIte]
    abel

private lemma sgnAdd_succ_step {B : Type*} [AddCommGroup B] {m : ℕ} (hm : 1 ≤ m) (v : B) :
    -sgnAdd m v + sgnAdd (m - 1) v = -sgnAdd m (v + v) := by
  have h := sgnAdd_pred_step hm v
  calc -sgnAdd m v + sgnAdd (m - 1) v = -(-sgnAdd (m - 1) v + sgnAdd m v) := by abel
    _ = -sgnAdd m (v + v) := by rw [h]

private lemma div_mod_mul_add {q : ℕ} (hq : 0 < q) (s : ℕ) {j : ℕ} (hj : j < q) :
    (s * q + j) / q = s ∧ (s * q + j) % q = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private lemma succ_mul_sub_one {q : ℕ} (hq : 0 < q) (s : ℕ) :
    (s + 1) * q - 1 = s * q + (q - 1) := by
  rw [Nat.succ_mul]
  omega

private lemma pos_of_mul_eq_pos {s q m : ℕ} (hm : 0 < m) (heq : s * q = m) : 1 ≤ s := by
  rcases s with _ | s
  · rw [zero_mul] at heq
    omega
  · omega

private lemma mul_add_lt_mul {n q s j : ℕ} (hs : s < n + 1) (hj : j < q) :
    s * q + j < (n + 1) * q := by
  have hs_le : s * q ≤ n * q := Nat.mul_le_mul_right q (by omega)
  have htot : (n + 1) * q = n * q + q := Nat.succ_mul n q
  omega

private lemma mod_two_mul_odd_add (s a j : ℕ) :
    (s * (2 * a + 1) + j) % 2 = (s + j) % 2 := by
  have hm : (s * (2 * a + 1)) % 2 = s % 2 := by
    rw [Nat.mul_mod, show (2 * a + 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
  rw [Nat.add_mod, hm, ← Nat.add_mod]

private lemma bijective_double_of_isAddBalancedTerrace {B : Type*} [AddCommGroup B] {b : ℕ}
    {y : Fin (2 * b + 1) → B} (hy : IsAddBalancedTerrace y) :
    Function.Bijective (fun s : Fin (2 * b + 1) ↦ y s + y s) := by
  have _ : Finite B := Finite.of_surjective y hy.2.1.2
  have hcard : Nat.card B = 2 * b + 1 := by
    rw [Nat.card_congr (Equiv.ofBijective y hy.2.1).symm, Nat.card_fin]
  have hoddB : Odd (Nat.card B) := ⟨b, hcard⟩
  have hinj : Function.Injective (fun v : B ↦ v + v) := by
    intro v₁ v₂ h
    have h2 : 2 • (v₁ - v₂) = 0 := by
      rw [two_nsmul]
      calc (v₁ - v₂) + (v₁ - v₂) = (v₁ + v₁) - (v₂ + v₂) := by abel
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((two_nsmul_eq_zero_iff_eq_zero_of_odd_natCard hoddB (v₁ - v₂)).mp h2)
  exact (Finite.injective_iff_bijective.mp hinj).comp hy.2.1

private lemma ne_neg_self_of_isAddBalancedTerrace {A : Type*} [AddGroup A] {a : ℕ}
    {x : Fin (2 * a + 1) → A} (hx : IsAddBalancedTerrace x) {u : A} (hu : u ≠ 0) :
    u ≠ -u := by
  have _ : Finite A := Finite.of_surjective x hx.2.1.2
  have hcard : Nat.card A = 2 * a + 1 := by
    rw [Nat.card_congr (Equiv.ofBijective x hx.2.1).symm, Nat.card_fin]
  have hoddA : Odd (Nat.card A) := ⟨a, hcard⟩
  intro heq
  have h2 : 2 • u = 0 := by
    rw [two_nsmul]
    nth_rw 2 [heq]
    exact add_neg_cancel u
  exact hu ((two_nsmul_eq_zero_iff_eq_zero_of_odd_natCard hoddA u).mp h2)

/-- If two finite additive commutative groups `A` and `B` admit even-odd balanced additive terraces
of lengths `2 * a + 1` and `2 * b + 1`, then `A × B` admits an even-odd balanced additive terrace
of length `(2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1`. -/
theorem exists_isAddBalancedTerrace_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {a b : ℕ} {x : Fin (2 * a + 1) → A} {y : Fin (2 * b + 1) → B}
    (hx : IsAddBalancedTerrace x) (hy : IsAddBalancedTerrace y) :
    ∃ (c : ℕ) (z : Fin (2 * c + 1) → A × B), IsAddBalancedTerrace z := by
  classical
  let c : ℕ := 2 * a * b + a + b
  let q : ℕ := 2 * a + 1
  have hq_pos : 0 < q := by omega
  have hlen : 2 * c + 1 = (2 * b + 1) * q := by dsimp only [c, q]; ring
  let z : Fin (2 * c + 1) → A × B := fun i ↦
    let s := i.1 / q
    let j := i.1 % q
    have hs : s < 2 * b + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ i.2)
    have hj : j < q := Nat.mod_lt _ hq_pos
    (x ⟨snakeCol (2 * a) s j, snakeCol_lt hj⟩, sgnAdd (snakeCol (2 * a) s j) (y ⟨s, hs⟩))
  have hz0 : z 0 = 0 := by
    dsimp only [z]
    ext
    · simp [snakeCol, hx.1]
    · simp [snakeCol, sgnAdd, hy.1]
  have hz_bij : Function.Bijective z := by
    refine ⟨fun i₁ i₂ heq ↦ ?_, fun ⟨u, w⟩ ↦ ?_⟩
    · have hf := congr_arg Prod.fst heq
      have hsnd := congr_arg Prod.snd heq
      dsimp only [z] at hf hsnd
      have hcl_eq : snakeCol (2 * a) (i₁.1 / q) (i₁.1 % q) =
          snakeCol (2 * a) (i₂.1 / q) (i₂.1 % q) := congr_arg Fin.val (hx.2.1.1 hf)
      have hy_eq : y ⟨i₁.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ i₁.2)⟩ =
          y ⟨i₂.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ i₂.2)⟩ := by
        rw [hcl_eq] at hsnd
        simpa only [sgnAdd_involutive] using
          congr_arg (sgnAdd (snakeCol (2 * a) (i₂.1 / q) (i₂.1 % q))) hsnd
      have hs_eq : i₁.1 / q = i₂.1 / q := congr_arg Fin.val (hy.2.1.1 hy_eq)
      rw [hs_eq] at hcl_eq
      have hj1 : i₁.1 % q < 2 * a + 1 := Nat.mod_lt _ hq_pos
      have hj2 : i₂.1 % q < 2 * a + 1 := Nat.mod_lt _ hq_pos
      have hj_eq : i₁.1 % q = i₂.1 % q := by
        have hinv := congr_arg (snakeCol (2 * a) (i₂.1 / q)) hcl_eq
        rwa [snakeCol_involutive _ (by omega), snakeCol_involutive _ (by omega)] at hinv
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 q, ← Nat.div_add_mod i₂.1 q, hs_eq, hj_eq])
    · obtain ⟨c₀, rfl⟩ := hx.2.1.2 u
      obtain ⟨s₀, hs₀⟩ := hy.2.1.2 (sgnAdd c₀.1 w)
      let j₀ : ℕ := snakeCol (2 * a) s₀.1 c₀.1
      have hj₀ : j₀ < q := snakeCol_lt c₀.2
      have hi₀ : s₀.1 * q + j₀ < 2 * c + 1 := hlen ▸ mul_add_lt_mul s₀.2 hj₀
      obtain ⟨hdiv, hmod⟩ := div_mod_mul_add hq_pos s₀.1 hj₀
      refine ⟨⟨s₀.1 * q + j₀, hi₀⟩, ?_⟩
      dsimp only [z]
      have hcl₀ : snakeCol (2 * a) ((s₀.1 * q + j₀) / q) ((s₀.1 * q + j₀) % q) = c₀.1 := by
        rw [hdiv, hmod]
        exact snakeCol_involutive s₀.1 (by omega)
      have hc_fin : (⟨snakeCol (2 * a) ((s₀.1 * q + j₀) / q) ((s₀.1 * q + j₀) % q),
          snakeCol_lt (Nat.mod_lt _ hq_pos)⟩ : Fin (2 * a + 1)) = c₀ := Fin.ext hcl₀
      have hs_fin : (⟨(s₀.1 * q + j₀) / q,
          (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ hi₀)⟩ : Fin (2 * b + 1)) = s₀ :=
        Fin.ext hdiv
      ext <;> dsimp only
      · rw [hc_fin]
      · rw [hcl₀, hs_fin, hs₀, sgnAdd_involutive]
  have hdiff_turn : ∀ {s' : ℕ} (hs' : s' + 1 < 2 * b + 1),
      addConsecutiveDiff z ⟨(s' + 1) * q,
        hlen ▸ Nat.mul_lt_mul_of_pos_right hs' hq_pos⟩ =
      (0, addConsecutiveDiff y ⟨s' + 1, hs'⟩) := by
    intro s' hs'
    have hpos : 0 < (s' + 1) * q := Nat.mul_pos (by omega) hq_pos
    rw [addConsecutiveDiff_of_pos z (i := ⟨(s' + 1) * q, _⟩) hpos]
    have hprev_fin : (⟨(s' + 1) * q - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlen ▸ Nat.mul_lt_mul_of_pos_right hs' hq_pos)⟩ :
        Fin (2 * c + 1)) =
        ⟨s' * q + 2 * a, hlen ▸ mul_add_lt_mul (Nat.lt_of_succ_lt hs') (by omega)⟩ :=
      Fin.ext (succ_mul_sub_one hq_pos s')
    rw [hprev_fin]
    obtain ⟨hd1, hm1⟩ := div_mod_mul_add hq_pos s' (show 2 * a < q by omega)
    obtain ⟨hd2, hm2⟩ := div_mod_mul_add hq_pos (s' + 1) hq_pos
    simp only [add_zero] at hd2 hm2
    dsimp only [z]
    have hsf1 : (⟨(s' * q + 2 * a) / q, by rw [hd1]; omega⟩ : Fin (2 * b + 1)) =
        ⟨s', Nat.lt_of_succ_lt hs'⟩ := Fin.ext hd1
    have hsf2 : (⟨((s' + 1) * q) / q, by rw [hd2]; exact hs'⟩ : Fin (2 * b + 1)) =
        ⟨s' + 1, hs'⟩ := Fin.ext hd2
    by_cases hp : s' % 2 = 0
    · have hp1 : ¬ (s' + 1) % 2 = 0 := by omega
      have hcl1 : snakeCol (2 * a) ((s' * q + 2 * a) / q) ((s' * q + 2 * a) % q) = 2 * a := by
        rw [hd1, hm1]; simp [snakeCol, hp]
      have hcl2 : snakeCol (2 * a) (((s' + 1) * q) / q) (((s' + 1) * q) % q) = 2 * a := by
        rw [hd2, hm2]; simp [snakeCol, hp1]
      have hcf1 : (⟨snakeCol (2 * a) ((s' * q + 2 * a) / q) ((s' * q + 2 * a) % q),
          by rw [hcl1]; omega⟩ : Fin (2 * a + 1)) = ⟨2 * a, by omega⟩ := Fin.ext hcl1
      have hcf2 : (⟨snakeCol (2 * a) (((s' + 1) * q) / q) (((s' + 1) * q) % q),
          by rw [hcl2]; omega⟩ : Fin (2 * a + 1)) = ⟨2 * a, by omega⟩ := Fin.ext hcl2
      ext
      · simp only [Prod.fst_add, Prod.fst_neg, hcf1, hcf2, neg_add_cancel]
      · simp only [Prod.snd_add, Prod.snd_neg, hcl1, hcl2, hsf1, hsf2,
          sgnAdd_even (show (2 * a) % 2 = 0 by omega), addConsecutiveDiff_mk_succ]
    · have hp1 : (s' + 1) % 2 = 0 := by omega
      have hcl1 : snakeCol (2 * a) ((s' * q + 2 * a) / q) ((s' * q + 2 * a) % q) = 0 := by
        rw [hd1, hm1]; simp [snakeCol, hp]
      have hcl2 : snakeCol (2 * a) (((s' + 1) * q) / q) (((s' + 1) * q) % q) = 0 := by
        rw [hd2, hm2]; simp [snakeCol, hp1]
      have hcf1 : (⟨snakeCol (2 * a) ((s' * q + 2 * a) / q) ((s' * q + 2 * a) % q),
          by rw [hcl1]; omega⟩ : Fin (2 * a + 1)) = ⟨0, by omega⟩ := Fin.ext hcl1
      have hcf2 : (⟨snakeCol (2 * a) (((s' + 1) * q) / q) (((s' + 1) * q) % q),
          by rw [hcl2]; omega⟩ : Fin (2 * a + 1)) = ⟨0, by omega⟩ := Fin.ext hcl2
      ext
      · simp only [Prod.fst_add, Prod.fst_neg, hcf1, hcf2, neg_add_cancel]
      · simp only [Prod.snd_add, Prod.snd_neg, hcl1, hcl2, hsf1, hsf2,
          sgnAdd_even (m := 0) rfl, addConsecutiveDiff_mk_succ]
  have hdiff_intra : ∀ {s j : ℕ} (hs : s < 2 * b + 1) (hj1 : 1 ≤ j) (hj2 : j < q),
      let u := snakeCol (2 * a + 1) s j
      have hu2 : u < 2 * a + 1 := by dsimp only [u, snakeCol, q] at hj2 ⊢; split_ifs <;> omega
      addConsecutiveDiff z ⟨s * q + j, hlen ▸ mul_add_lt_mul hs hj2⟩ =
      sgnAdd s (addConsecutiveDiff x ⟨u, hu2⟩, sgnAdd u (y ⟨s, hs⟩ + y ⟨s, hs⟩)) := by
    intro s j hs hj1 hj2 u hu2
    have hu1 : 1 ≤ u := by dsimp only [u, snakeCol, q] at hj2 ⊢; split_ifs <;> omega
    have hpos : 0 < s * q + j := by omega
    rw [addConsecutiveDiff_of_pos z (i := ⟨s * q + j, hlen ▸ mul_add_lt_mul hs hj2⟩) hpos]
    have hprev_fin : (⟨s * q + j - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hlen ▸ mul_add_lt_mul hs hj2)⟩ : Fin (2 * c + 1)) =
        ⟨s * q + (j - 1), hlen ▸ mul_add_lt_mul hs (by omega)⟩ := Fin.ext (by dsimp only; omega)
    rw [hprev_fin]
    obtain ⟨hd1, hm1⟩ := div_mod_mul_add hq_pos s (show j - 1 < q by omega)
    obtain ⟨hd2, hm2⟩ := div_mod_mul_add hq_pos s hj2
    dsimp only [z]
    have hsf1 : (⟨(s * q + (j - 1)) / q, by rw [hd1]; exact hs⟩ : Fin (2 * b + 1)) =
        ⟨s, hs⟩ := Fin.ext hd1
    have hsf2 : (⟨(s * q + j) / q, by rw [hd2]; exact hs⟩ : Fin (2 * b + 1)) =
        ⟨s, hs⟩ := Fin.ext hd2
    by_cases hp : s % 2 = 0
    · have hu_eq : u = j := by simp [u, snakeCol, hp]
      have hcl1 : snakeCol (2 * a) ((s * q + (j - 1)) / q) ((s * q + (j - 1)) % q) = u - 1 := by
        rw [hd1, hm1, hu_eq]; simp [snakeCol, hp]
      have hcl2 : snakeCol (2 * a) ((s * q + j) / q) ((s * q + j) % q) = u := by
        rw [hd2, hm2, hu_eq]; simp [snakeCol, hp]
      have hcf1 : (⟨snakeCol (2 * a) ((s * q + (j - 1)) / q) ((s * q + (j - 1)) % q),
          by rw [hcl1]; omega⟩ : Fin (2 * a + 1)) = ⟨u - 1, by omega⟩ := Fin.ext hcl1
      have hcf2 : (⟨snakeCol (2 * a) ((s * q + j) / q) ((s * q + j) % q),
          by rw [hcl2]; exact hu2⟩ : Fin (2 * a + 1)) = ⟨u, hu2⟩ := Fin.ext hcl2
      rw [sgnAdd_even hp]
      ext
      · simp only [Prod.fst_add, Prod.fst_neg, hcf1, hcf2]
        rw [addConsecutiveDiff_of_pos x (i := ⟨u, hu2⟩) (by dsimp only; omega)]
      · simp only [Prod.snd_add, Prod.snd_neg, hcl1, hcl2, hsf1, hsf2, sgnAdd_pred_step hu1]
    · have hu_eq : u = 2 * a + 1 - j := by simp [u, snakeCol, hp]
      have hcl1 : snakeCol (2 * a) ((s * q + (j - 1)) / q) ((s * q + (j - 1)) % q) = u := by
        rw [hd1, hm1, hu_eq]; dsimp only [snakeCol]; simp only [hp, ↓reduceIte]; omega
      have hcl2 : snakeCol (2 * a) ((s * q + j) / q) ((s * q + j) % q) = u - 1 := by
        rw [hd2, hm2, hu_eq]; dsimp only [snakeCol]; simp only [hp, ↓reduceIte]; omega
      have hcf1 : (⟨snakeCol (2 * a) ((s * q + (j - 1)) / q) ((s * q + (j - 1)) % q),
          by rw [hcl1]; exact hu2⟩ : Fin (2 * a + 1)) = ⟨u, hu2⟩ := Fin.ext hcl1
      have hcf2 : (⟨snakeCol (2 * a) ((s * q + j) / q) ((s * q + j) % q),
          by rw [hcl2]; omega⟩ : Fin (2 * a + 1)) = ⟨u - 1, by omega⟩ := Fin.ext hcl2
      have hsgn_odd : ∀ p : A × B, sgnAdd s p = -p := fun p ↦ by simp [sgnAdd, hp]
      rw [hsgn_odd]
      ext
      · simp only [Prod.fst_add, Prod.fst_neg, hcf1, hcf2]
        rw [addConsecutiveDiff_of_pos x (i := ⟨u, hu2⟩) (by dsimp only; omega)]
        abel
      · simp only [Prod.snd_add, Prod.snd_neg, hcl1, hcl2, hsf1, hsf2, sgnAdd_succ_step hu1]
  have hdbl := bijective_double_of_isAddBalancedTerrace hy
  have hsgn_pair_iff : ∀ (m : ℕ) (p t : A × B),
      (sgnAdd m p = t ∨ sgnAdd m p = -t) ↔ (p = t ∨ p = -t) := fun m p t ↦ by
    dsimp only [sgnAdd]
    split_ifs
    · rfl
    · rw [neg_eq_iff_eq_neg, neg_inj, or_comm]
  have hx_ne_zero : ∀ {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u < 2 * a + 1),
      addConsecutiveDiff x ⟨u, hu2⟩ ≠ 0 := by
    intro u hu1 hu2 h0
    rw [addConsecutiveDiff_of_pos x (i := ⟨u, hu2⟩) (by dsimp only; omega), neg_add_eq_zero] at h0
    have heq : u - 1 = u := congr_arg Fin.val (hx.2.1.1 h0)
    omega
  have hparity : ∀ (δ : ℕ) (hδ : δ ≤ 1),
      (∀ u : A, u ≠ 0 → ∃! r : Fin a,
        addConsecutiveDiff x ⟨2 * r.1 + 1 + δ, by omega⟩ = u ∨
          addConsecutiveDiff x ⟨2 * r.1 + 1 + δ, by omega⟩ = -u) →
      (∀ w : B, w ≠ 0 → ∃! r : Fin b,
        addConsecutiveDiff y ⟨2 * r.1 + 1 + δ, by omega⟩ = w ∨
          addConsecutiveDiff y ⟨2 * r.1 + 1 + δ, by omega⟩ = -w) →
      ∀ p : A × B, p ≠ 0 → ∃! R : Fin c,
        addConsecutiveDiff z ⟨2 * R.1 + 1 + δ, by omega⟩ = p ∨
          addConsecutiveDiff z ⟨2 * R.1 + 1 + δ, by omega⟩ = -p := by
    intro δ hδ hx_δ hy_δ ⟨u₀, w₀⟩ hne
    by_cases hu₀ : u₀ = 0
    · subst hu₀
      have hw₀ : w₀ ≠ 0 := fun hw ↦ hne (Prod.ext rfl hw)
      obtain ⟨rB, hrB, huniqB⟩ := hy_δ w₀ hw₀
      let s_star : ℕ := 2 * rB.1 + 1 + δ
      have hidx_lt : s_star * q < 2 * c + 1 :=
        hlen ▸ Nat.mul_lt_mul_of_pos_right (show s_star < 2 * b + 1 by dsimp [s_star]; omega) hq_pos
      have hidx_mod : (s_star * q) % 2 = (1 + δ) % 2 := by
        have hp := mod_two_mul_odd_add s_star a 0
        dsimp only [s_star, q] at hp ⊢
        omega
      have hidx_ge : 1 + δ ≤ s_star * q := by
        have hs_ge : 1 + δ ≤ s_star := by dsimp only [s_star]; omega
        calc 1 + δ = (1 + δ) * 1 := (Nat.mul_one _).symm
          _ ≤ s_star * q := Nat.mul_le_mul hs_ge hq_pos
      let R₀ : Fin c := ⟨(s_star * q - (1 + δ)) / 2, by omega⟩
      have hR₀_val : 2 * R₀.1 + 1 + δ = s_star * q := by dsimp only [R₀]; omega
      refine ⟨R₀, ?_, fun R hR ↦ ?_⟩
      · dsimp only
        have hfin : (⟨2 * R₀.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) = ⟨s_star * q, hidx_lt⟩ :=
          Fin.ext hR₀_val
        have hfin_turn : (⟨s_star * q, hidx_lt⟩ : Fin (2 * c + 1)) =
            ⟨((2 * rB.1 + δ) + 1) * q,
              hlen ▸ Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ :=
          Fin.ext (by dsimp only [s_star]; congr 1; omega)
        rw [hfin, hfin_turn, hdiff_turn (s' := 2 * rB.1 + δ) (by omega)]
        have hy_fin : (⟨2 * rB.1 + δ + 1, by omega⟩ : Fin (2 * b + 1)) =
            ⟨2 * rB.1 + 1 + δ, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hy_fin]
        rcases hrB with h1 | h1 <;> [left; right] <;> ext <;> simp [h1]
      · dsimp only at hR
        let m : ℕ := 2 * R.1 + 1 + δ
        have hm_lt : m < 2 * c + 1 := by dsimp only [m]; omega
        let s : ℕ := m / q
        let j : ℕ := m % q
        have hs : s < 2 * b + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ hm_lt)
        have hj : j < q := Nat.mod_lt _ hq_pos
        have hm_decomp : s * q + j = m := by rw [Nat.mul_comm, Nat.div_add_mod]
        by_cases hj0 : j = 0
        · have hs_mul : s * q = m := by rw [← hm_decomp, hj0, add_zero]
          have hs_pos : 1 ≤ s := pos_of_mul_eq_pos (by dsimp only [m]; omega) hs_mul
          have hs_mod : s % 2 = (1 + δ) % 2 := by
            have hp := mod_two_mul_odd_add s a 0
            rw [add_zero, show s * (2 * a + 1) = m from hs_mul] at hp
            dsimp only [m] at hp
            omega
          have hs_ge : 1 + δ ≤ s := by omega
          let r' : Fin b := ⟨(s - (1 + δ)) / 2, by omega⟩
          have hs_eq : 2 * r'.1 + 1 + δ = s := by dsimp only [r']; omega
          have hfin : (⟨2 * R.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) =
              ⟨((2 * r'.1 + δ) + 1) * q,
                hlen ▸ Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ :=
            Fin.ext (by dsimp only; change m = _; rw [← hs_mul]; congr 1; omega)
          rw [hfin, hdiff_turn (s' := 2 * r'.1 + δ) (by omega)] at hR
          have hy_fin : (⟨2 * r'.1 + δ + 1, by omega⟩ : Fin (2 * b + 1)) =
              ⟨2 * r'.1 + 1 + δ, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hy_fin] at hR
          have hr' : addConsecutiveDiff y ⟨2 * r'.1 + 1 + δ, by omega⟩ = w₀ ∨
              addConsecutiveDiff y ⟨2 * r'.1 + 1 + δ, by omega⟩ = -w₀ :=
            hR.imp (congr_arg Prod.snd) (congr_arg Prod.snd)
          have hr_eq : r' = rB := huniqB r' hr'
          have hm_eq : 2 * R.1 + 1 + δ = 2 * R₀.1 + 1 + δ := by
            change m = 2 * R₀.1 + 1 + δ
            rw [hR₀_val, ← hs_mul, ← hs_eq, hr_eq]
          exact Fin.ext (by omega)
        · exfalso
          have hfin : (⟨2 * R.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) =
              ⟨s * q + j, hlen ▸ mul_add_lt_mul hs hj⟩ := Fin.ext hm_decomp.symm
          rw [hfin, hdiff_intra hs (by omega) hj, hsgn_pair_iff] at hR
          have hu_lt : snakeCol (2 * a + 1) s j < 2 * a + 1 := by
            dsimp only [snakeCol, q] at hj ⊢; split_ifs <;> omega
          have hf0 : addConsecutiveDiff x ⟨snakeCol (2 * a + 1) s j, hu_lt⟩ = 0 := by
            rcases hR with h1 | h1
            · exact congr_arg Prod.fst h1
            · simpa using congr_arg Prod.fst h1
          exact hx_ne_zero (by dsimp only [snakeCol, q] at hj ⊢; split_ifs <;> omega) hu_lt hf0
    · have hu_neg : u₀ ≠ -u₀ := ne_neg_self_of_isAddBalancedTerrace hx hu₀
      obtain ⟨rA, hrA, huniqA⟩ := hx_δ u₀ hu₀
      let u_star : ℕ := 2 * rA.1 + 1 + δ
      let target_w : B :=
        if addConsecutiveDiff x ⟨u_star, by omega⟩ = u₀ then sgnAdd u_star w₀
        else sgnAdd u_star (-w₀)
      obtain ⟨s₀, hs₀⟩ := hdbl.2 target_w
      dsimp only at hs₀
      let j₀ : ℕ := snakeCol (2 * a + 1) s₀.1 u_star
      have hj₀1 : 1 ≤ j₀ := by dsimp only [j₀, snakeCol, u_star]; split_ifs <;> omega
      have hj₀2 : j₀ < q := by dsimp only [j₀, snakeCol, u_star, q]; split_ifs <;> omega
      have hidx_lt : s₀.1 * q + j₀ < 2 * c + 1 := hlen ▸ mul_add_lt_mul s₀.2 hj₀2
      have hidx_mod : (s₀.1 * q + j₀) % 2 = (1 + δ) % 2 := by
        rw [mod_two_mul_odd_add]
        dsimp only [j₀, snakeCol, u_star]
        split_ifs <;> omega
      have hidx_ge : 1 + δ ≤ s₀.1 * q + j₀ := by
        by_cases hp : s₀.1 % 2 = 0
        · have hj_eq : j₀ = u_star := by simp [j₀, snakeCol, hp]
          dsimp only [u_star] at hj_eq
          omega
        · have hsq_pos : 1 ≤ s₀.1 * q := Nat.mul_pos (by omega) hq_pos
          omega
      let R₀ : Fin c := ⟨(s₀.1 * q + j₀ - (1 + δ)) / 2, by omega⟩
      have hR₀_val : 2 * R₀.1 + 1 + δ = s₀.1 * q + j₀ := by dsimp only [R₀]; omega
      refine ⟨R₀, ?_, fun R hR ↦ ?_⟩
      · dsimp only
        have hfin : (⟨2 * R₀.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) =
            ⟨s₀.1 * q + j₀, hlen ▸ mul_add_lt_mul s₀.2 hj₀2⟩ := Fin.ext hR₀_val
        rw [hfin, hdiff_intra s₀.2 hj₀1 hj₀2, hsgn_pair_iff]
        have hu_rec : snakeCol (2 * a + 1) s₀.1 j₀ = u_star :=
          snakeCol_involutive s₀.1 (by dsimp only [u_star]; omega)
        have hfin_u : (⟨snakeCol (2 * a + 1) s₀.1 j₀, by rw [hu_rec]; dsimp only [u_star]; omega⟩ :
            Fin (2 * a + 1)) = ⟨u_star, by omega⟩ := Fin.ext hu_rec
        rw [hfin_u]
        simp only [hu_rec, Fin.eta]
        have hrA' : addConsecutiveDiff x ⟨u_star, by omega⟩ = u₀ ∨
            addConsecutiveDiff x ⟨u_star, by omega⟩ = -u₀ := hrA
        rcases hrA' with hx_pos | hx_neg
        · left
          have htw : target_w = sgnAdd u_star w₀ := by simp [target_w, hx_pos]
          rw [hx_pos, hs₀, htw, sgnAdd_involutive]
        · right
          have hne_pos : addConsecutiveDiff x ⟨u_star, by omega⟩ ≠ u₀ :=
            fun hp ↦ hu_neg (hp.symm.trans hx_neg)
          have htw : target_w = sgnAdd u_star (-w₀) := by simp [target_w, hne_pos]
          rw [hx_neg, hs₀, htw, sgnAdd_involutive]
          rfl
      · dsimp only at hR
        let m : ℕ := 2 * R.1 + 1 + δ
        have hm_lt : m < 2 * c + 1 := by dsimp only [m]; omega
        let s : ℕ := m / q
        let j : ℕ := m % q
        have hs : s < 2 * b + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr (hlen ▸ hm_lt)
        have hj : j < q := Nat.mod_lt _ hq_pos
        have hm_decomp : s * q + j = m := by rw [Nat.mul_comm, Nat.div_add_mod]
        by_cases hj0 : j = 0
        · exfalso
          have hs_mul : s * q = m := by rw [← hm_decomp, hj0, add_zero]
          have hs_pos : 1 ≤ s := pos_of_mul_eq_pos (by dsimp only [m]; omega) hs_mul
          have hfin : (⟨2 * R.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) =
              ⟨((s - 1) + 1) * q, hlen ▸ Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ :=
            Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hs_pos, hs_mul])
          rw [hfin, hdiff_turn (s' := s - 1) (by omega)] at hR
          rcases hR with h1 | h1
          · exact hu₀ (congr_arg Prod.fst h1).symm
          · exact hu₀ (neg_eq_zero.mp (congr_arg Prod.fst h1).symm)
        · have hfin : (⟨2 * R.1 + 1 + δ, by omega⟩ : Fin (2 * c + 1)) =
              ⟨s * q + j, hlen ▸ mul_add_lt_mul hs hj⟩ := Fin.ext hm_decomp.symm
          rw [hfin, hdiff_intra hs (by omega) hj, hsgn_pair_iff] at hR
          let u : ℕ := snakeCol (2 * a + 1) s j
          have hu1 : 1 ≤ u := by dsimp only [u, snakeCol, q] at hj ⊢; split_ifs <;> omega
          have hu2 : u < 2 * a + 1 := by dsimp only [u, snakeCol, q] at hj ⊢; split_ifs <;> omega
          have hu_mod : u % 2 = (1 + δ) % 2 := by
            have hp := mod_two_mul_odd_add s a j
            rw [show s * (2 * a + 1) + j = m from hm_decomp] at hp
            dsimp only [u, snakeCol, m, q] at hj hp ⊢
            split_ifs <;> omega
          let r' : Fin a := ⟨(u - (1 + δ)) / 2, by omega⟩
          have hu_eq : 2 * r'.1 + 1 + δ = u := by dsimp only [r']; omega
          have hfin_u : (⟨snakeCol (2 * a + 1) s j, hu2⟩ : Fin (2 * a + 1)) =
              ⟨2 * r'.1 + 1 + δ, by omega⟩ := Fin.ext hu_eq.symm
          have hr' : addConsecutiveDiff x ⟨2 * r'.1 + 1 + δ, by omega⟩ = u₀ ∨
              addConsecutiveDiff x ⟨2 * r'.1 + 1 + δ, by omega⟩ = -u₀ := by
            rw [← hfin_u]
            exact hR.imp (congr_arg Prod.fst) (congr_arg Prod.fst)
          have hr_eq : r' = rA := huniqA r' hr'
          have hu_star : snakeCol (2 * a + 1) s j = u_star := by
            change u = u_star
            rw [← hu_eq, hr_eq]
          have hfin_ustar : (⟨snakeCol (2 * a + 1) s j, hu2⟩ : Fin (2 * a + 1)) =
              ⟨u_star, by omega⟩ := Fin.ext hu_star
          have hdbl_eq : y ⟨s, hs⟩ + y ⟨s, hs⟩ = target_w := by
            rcases hR with h1 | h1
            · have hf := (congr_arg (addConsecutiveDiff x) hfin_ustar).symm.trans
                (congr_arg Prod.fst h1)
              have hsnd := congr_arg Prod.snd h1
              dsimp only at hsnd
              rw [hu_star] at hsnd
              have htw : target_w = sgnAdd u_star w₀ := by simp [target_w, hf]
              rw [htw, ← hsnd, sgnAdd_involutive]
            · have hf := (congr_arg (addConsecutiveDiff x) hfin_ustar).symm.trans
                (congr_arg Prod.fst h1)
              have hsnd := congr_arg Prod.snd h1
              have hne_pos : addConsecutiveDiff x ⟨u_star, by omega⟩ ≠ u₀ :=
                fun hp ↦ hu_neg (hp.symm.trans hf)
              dsimp only [Prod.snd_neg] at hsnd
              rw [hu_star] at hsnd
              have htw : target_w = sgnAdd u_star (-w₀) := by simp [target_w, hne_pos]
              rw [htw, ← hsnd, sgnAdd_involutive]
          have hs_eq : s = s₀.1 := congr_arg Fin.val (hdbl.1 (hdbl_eq.trans hs₀.symm))
          have hj_eq : j = j₀ := by
            have hinv := congr_arg (snakeCol (2 * a + 1) s) hu_star
            rw [snakeCol_involutive s (by omega), hs_eq] at hinv
            exact hinv
          have hm_eq : 2 * R.1 + 1 + δ = 2 * R₀.1 + 1 + δ := by
            change m = 2 * R₀.1 + 1 + δ
            rw [hR₀_val, ← hs_eq, ← hj_eq, hm_decomp]
          exact Fin.ext (by omega)
  refine ⟨c, z, hz0, hz_bij, ?_, ?_⟩
  · exact hparity 0 (by omega) hx.2.2.1 hy.2.2.1
  · intro p hp
    have hev_x : ∀ u : A, u ≠ 0 → ∃! r : Fin a,
        addConsecutiveDiff x ⟨2 * r.1 + 1 + 1, by omega⟩ = u ∨
          addConsecutiveDiff x ⟨2 * r.1 + 1 + 1, by omega⟩ = -u := hx.2.2.2
    have hev_y : ∀ w : B, w ≠ 0 → ∃! r : Fin b,
        addConsecutiveDiff y ⟨2 * r.1 + 1 + 1, by omega⟩ = w ∨
          addConsecutiveDiff y ⟨2 * r.1 + 1 + 1, by omega⟩ = -w := hy.2.2.2
    exact hparity 1 (by omega) hev_x hev_y p hp

/-! ### 3. Primary Decomposition and Finite Odd-Order Abelian Groups -/

private lemma odd_of_dvd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  rcases h with ⟨c, rfl⟩
  rcases hb with ⟨m, hm⟩
  by_cases ha : a % 2 = 1
  · exact ⟨a / 2, by omega⟩
  · exfalso
    have hev : 2 * (a / 2) = a := by omega
    have hmul : a * c = 2 * (a / 2 * c) := by
      calc a * c = (2 * (a / 2)) * c := by rw [hev]
        _ = 2 * (a / 2 * c) := by ring
    omega

private def piFinSuccSplitAddEquiv {r : ℕ} (F : Fin (r + 1) → Type*) [∀ j, AddCommGroup (F j)] :
    (∀ j : Fin (r + 1), F j) ≃+ (∀ j : Fin r, F j.castSucc) × F (Fin.last r) where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last r))
  invFun p i := Fin.lastCases p.2 (fun j ↦ p.1 j) i
  left_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := Prod.ext (funext fun j ↦ by simp) (by simp)
  map_add' _ _ := rfl

/-- Every finite additive commutative group `A` of odd cardinality admits an even-odd balanced
additive terrace. -/
theorem exists_isAddBalancedTerrace_of_odd {A : Type*} [AddCommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) :
    ∃ (k : ℕ) (y : Fin (2 * k + 1) → A), IsAddBalancedTerrace y := by
  obtain ⟨k₂, r, m, hm, ⟨e⟩⟩ := AddCommGroup.exists_addEquiv_pi_zmod_two_prod A
  have instNZ : ∀ j : Fin r, NeZero (m j) := fun j ↦ by
    rcases hm j with ⟨_, hgt⟩ | ⟨n, _, hmj⟩
    · exact ⟨by omega⟩
    · rw [hmj]
      infer_instance
  have hcard_eq : Nat.card A = 2 ^ k₂ * ∏ j : Fin r, m j := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  have hk₂ : k₂ = 0 := by
    by_contra hk
    have hdvd : 2 ∣ Nat.card A := by
      rw [hcard_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk) _
    rcases hdvd with ⟨d, hd⟩
    rcases hodd with ⟨u, hu⟩
    omega
  subst hk₂
  have hm_odd : ∀ j : Fin r, Odd (m j) := fun j ↦ by
    have hdvd : m j ∣ Nat.card A := by
      rw [hcard_eq, pow_zero, one_mul]
      exact Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    exact odd_of_dvd hodd hdvd
  have hpi : ∀ (s : ℕ) (f : Fin s → ℕ), (∀ j, Odd (f j)) →
      ∃ (k : ℕ) (y : Fin (2 * k + 1) → ∀ j : Fin s, ZMod (f j)), IsAddBalancedTerrace y := by
    intro s
    induction s with
    | zero =>
      intro f _
      refine ⟨0, fun _ j ↦ Fin.elim0 j, funext fun j ↦ Fin.elim0 j, ?_,
        fun a ha ↦ False.elim (ha (funext fun j ↦ Fin.elim0 j)),
        fun a ha ↦ False.elim (ha (funext fun j ↦ Fin.elim0 j))⟩
      exact ⟨fun i₁ i₂ _ ↦ Fin.ext (by omega), fun g ↦ ⟨0, funext fun j ↦ Fin.elim0 j⟩⟩
    | succ s ih =>
      intro f hf
      obtain ⟨a, x, hx⟩ := ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
      obtain ⟨b, hb⟩ := hf (Fin.last s)
      obtain ⟨y₀, hy₀⟩ := exists_isAddBalancedTerrace_zmod_odd b
      have hy : IsAddBalancedTerrace ((ZMod.ringEquivCongr hb.symm).toAddEquiv ∘ y₀) :=
        isAddBalancedTerrace_comp_addEquiv (ZMod.ringEquivCongr hb.symm).toAddEquiv hy₀
      obtain ⟨c, z, hz⟩ := exists_isAddBalancedTerrace_prod hx hy
      let eSucc := (piFinSuccSplitAddEquiv (fun j ↦ ZMod (f j))).symm
      exact ⟨c, eSucc ∘ z, isAddBalancedTerrace_comp_addEquiv eSucc hz⟩
  obtain ⟨k, y_pi, hy_pi⟩ := hpi r m hm_odd
  let eDrop : (∀ j : Fin r, ZMod (m j)) ≃+ (Fin 0 → ZMod 2) × (∀ j : Fin r, ZMod (m j)) :=
    { toFun := fun g ↦ (fun i ↦ Fin.elim0 i, g)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
      map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl }
  exact ⟨k, (eDrop.trans e.symm) ∘ y_pi,
    isAddBalancedTerrace_comp_addEquiv (eDrop.trans e.symm) hy_pi⟩

/-! ### 4. Terrace Lift Across Odd-Order Commutative and Solvable Normal Subgroups -/

/-- If `N` is a normal commutative subgroup of odd cardinality in a finite group `M` and the
quotient `M ⧸ N` is terraced, then `M` is terraced. -/
theorem isTerraced_of_odd_isMulCommutative_normal {M : Type*} [Group M] [Finite M]
    (N : Subgroup M) [N.Normal] [IsMulCommutative N]
    (hodd : Odd (Nat.card N)) (hq : IsTerraced (M ⧸ N)) :
    IsTerraced M := by
  classical
  have hodd_add : Odd (Nat.card (Additive N)) := by
    rwa [Nat.card_congr Additive.ofMul.symm]
  obtain ⟨k, y_add, hy_add⟩ :=
    @exists_isAddBalancedTerrace_of_odd (Additive N)
      (@Additive.addCommGroup N { (inferInstance : Group N) with mul_comm := mul_comm' })
      inferInstance hodd_add
  let y : Fin (2 * k + 1) → N := fun s ↦ Additive.toMul (y_add s)
  have hy_bij : Function.Bijective y := Additive.toMul.bijective.comp hy_add.2.1
  have hy_pair_iff : ∀ {m : ℕ} (hm : m + 1 < 2 * k + 1) (u : N),
      ((y ⟨m, Nat.lt_of_succ_lt hm⟩)⁻¹ * y ⟨m + 1, hm⟩ = u ∨
        (y ⟨m, Nat.lt_of_succ_lt hm⟩)⁻¹ * y ⟨m + 1, hm⟩ = u⁻¹) ↔
      (addConsecutiveDiff y_add ⟨m + 1, hm⟩ = Additive.ofMul u ∨
        addConsecutiveDiff y_add ⟨m + 1, hm⟩ = -Additive.ofMul u) := by
    intro m hm u
    have hq_eq : (y ⟨m, Nat.lt_of_succ_lt hm⟩)⁻¹ * y ⟨m + 1, hm⟩ =
        Additive.toMul (addConsecutiveDiff y_add ⟨m + 1, hm⟩) := by
      simp [y, addConsecutiveDiff_mk_succ]
    rw [hq_eq]
    have h1 : Additive.toMul (addConsecutiveDiff y_add ⟨m + 1, hm⟩) = u ↔
        addConsecutiveDiff y_add ⟨m + 1, hm⟩ = Additive.ofMul u :=
      Additive.toMul.eq_symm_apply.symm
    have h2 : Additive.toMul (addConsecutiveDiff y_add ⟨m + 1, hm⟩) = u⁻¹ ↔
        addConsecutiveDiff y_add ⟨m + 1, hm⟩ = -Additive.ofMul u :=
      Additive.toMul.eq_symm_apply.symm
    exact or_congr h1 h2
  have hy_odd : ∀ u : N, u ≠ 1 → ∃! r : Fin k,
      (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ = u ∨
        (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ = u⁻¹ := fun u hu ↦ by
    obtain ⟨r₀, hr₀, huniq⟩ := hy_add.2.2.1 (Additive.ofMul u) hu
    exact ⟨r₀, (hy_pair_iff (by omega) u).mpr hr₀,
      fun r hr ↦ huniq r ((hy_pair_iff (by omega) u).mp hr)⟩
  have hy_even : ∀ u : N, u ≠ 1 → ∃! r : Fin k,
      (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u ∨
        (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u⁻¹ := fun u hu ↦ by
    obtain ⟨r₀, hr₀, huniq⟩ := hy_add.2.2.2 (Additive.ofMul u) hu
    exact ⟨r₀, (hy_pair_iff (m := 2 * r₀.1 + 1) (by omega) u).mpr hr₀,
      fun r hr ↦ huniq r ((hy_pair_iff (m := 2 * r.1 + 1) (by omega) u).mp hr)⟩
  have hsqN_bij : Function.Bijective (fun u : N ↦ u ^ 2) := by
    refine Finite.injective_iff_bijective.mp (fun u₁ u₂ h ↦ ?_)
    have h1 : (u₁ * u₂⁻¹) ^ 2 = 1 := by
      calc (u₁ * u₂⁻¹) ^ 2 = (u₁ * u₂⁻¹) * (u₁ * u₂⁻¹) := sq _
        _ = u₁ * (u₂⁻¹ * u₁) * u₂⁻¹ := by group
        _ = u₁ * (u₁ * u₂⁻¹) * u₂⁻¹ := by rw [mul_comm' u₂⁻¹ u₁]
        _ = u₁ ^ 2 * (u₂ ^ 2)⁻¹ := by simp [sq, mul_assoc]
        _ = 1 := by rw [h, mul_inv_cancel]
    exact mul_inv_eq_one.mp ((sq_eq_one_iff_eq_one_of_odd_natCard hodd _).mp h1)
  obtain ⟨q, tbar, hq_pos, htbar0, htbar⟩ := isTerraced_iff_exists_isNormalizedTerrace.mp hq
  let π : M →* M ⧸ N := QuotientGroup.mk' N
  have hπ_ker : ∀ {x : M}, x ∈ N ↔ π x = 1 := fun {x} ↦ by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let rep : Fin q → M := fun c ↦
    if c.1 = 0 then 1 else Classical.choose (hπ_surj (tbar c))
  have hrep0 : rep ⟨0, hq_pos⟩ = 1 := by simp [rep]
  have hrep_π : ∀ c : Fin q, π (rep c) = tbar c := fun c ↦ by
    dsimp only [rep]
    split_ifs with hc0
    · have hc : c = ⟨0, hq_pos⟩ := Fin.ext hc0
      rw [hc, map_one, htbar0]
    · exact Classical.choose_spec (hπ_surj (tbar c))
  let d : Fin q → M := consecutiveQuotient rep
  have hd_π : ∀ c : Fin q, π (d c) = consecutiveQuotient tbar c := fun c ↦ by
    have hcomp : π ∘ rep = tbar := funext hrep_π
    rw [← hcomp, π.consecutiveQuotient_comp]
  have htbar_ne_one : ∀ {c : Fin q}, 0 < c.1 → consecutiveQuotient tbar c ≠ 1 := by
    intro c hc heq
    have hcard1 := ((isTerrace_iff_card_filter tbar).mp htbar).2.2 1 (by simp)
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
    have hmem0 : (⟨0, hq_pos⟩ : Fin q) ∈
        Finset.univ.filter (fun i ↦ consecutiveQuotient tbar i = 1) := by simp
    have hmemc : c ∈ Finset.univ.filter (fun i ↦ consecutiveQuotient tbar i = 1) := by simp [heq]
    rw [hc₀, Finset.mem_singleton] at hmem0 hmemc
    have h0 : c.1 = 0 := congr_arg Fin.val (hmemc.trans hmem0.symm)
    omega
  let conjInv (m : M) : N ≃* N :=
    { toFun := fun u ↦ ⟨m⁻¹ * u.1 * m, by
        simpa using (inferInstance : N.Normal).conj_mem u.1 u.2 m⁻¹⟩
      invFun := fun u ↦ ⟨m * u.1 * m⁻¹, (inferInstance : N.Normal).conj_mem u.1 u.2 m⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun u ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun u v ↦ Subtype.ext (by dsimp only [Subgroup.coe_mul]; group) }
  let invEquiv : N ≃* N :=
    { toFun := fun u ↦ u⁻¹
      invFun := fun u ↦ u⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun u v ↦ by rw [mul_inv_rev, mul_comm'] }
  let βAux : ℕ → (N ≃* N) := fun n ↦
    Nat.rec (MulEquiv.refl N)
      (fun m prev ↦ if hm : m + 1 < q then
        prev.trans ((conjInv (d ⟨m + 1, hm⟩)).trans invEquiv) else MulEquiv.refl N) n
  let β (c : Fin q) : N ≃* N := βAux c.1
  have hβ0 : β ⟨0, hq_pos⟩ = MulEquiv.refl N := rfl
  have hβ_step : ∀ {m : ℕ} (hm : m + 1 < q) (u : N),
      (rep ⟨m, Nat.lt_of_succ_lt hm⟩ * (β ⟨m, Nat.lt_of_succ_lt hm⟩ u).1)⁻¹ *
        (rep ⟨m + 1, hm⟩ * (β ⟨m + 1, hm⟩ u).1) =
      d ⟨m + 1, hm⟩ * ((β ⟨m + 1, hm⟩ u ^ 2).1) := by
    intro m hm u
    have hβ_succ : (β ⟨m + 1, hm⟩ u).1 =
        (d ⟨m + 1, hm⟩)⁻¹ * ((β ⟨m, Nat.lt_of_succ_lt hm⟩ u).1)⁻¹ * d ⟨m + 1, hm⟩ := by
      change (βAux (m + 1) u).1 = _
      dsimp only [βAux]
      simp only [hm, ↓reduceDIte, MulEquiv.trans_apply]
      change ((d ⟨m + 1, hm⟩)⁻¹ * (β ⟨m, Nat.lt_of_succ_lt hm⟩ u).1 * d ⟨m + 1, hm⟩)⁻¹ = _
      group
    have hd_def : d ⟨m + 1, hm⟩ = (rep ⟨m, Nat.lt_of_succ_lt hm⟩)⁻¹ * rep ⟨m + 1, hm⟩ :=
      consecutiveQuotient_mk_succ rep hm
    rw [Subgroup.coe_pow, sq, hβ_succ, hd_def]
    group
  have hcol_bij : ∀ c : Fin q, Function.Bijective (fun s : Fin (2 * k + 1) ↦ β c (y s) ^ 2) :=
    fun c ↦ hsqN_bij.comp ((β c).bijective.comp hy_bij)
  let nM : ℕ := (2 * k + 1) * q
  have hnM_pos : 0 < nM := Nat.mul_pos (by omega) hq_pos
  have hcol_bound : ∀ {s j : ℕ}, j < q → snakeCol (q - 1) s j < q := by
    intro s j hj
    have hj' : j < (q - 1) + 1 := by omega
    have hlt := snakeCol_lt (s := s) hj'
    omega
  let g : Fin nM → M := fun i ↦
    let s := i.1 / q
    let j := i.1 % q
    have hs : s < 2 * k + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr i.2
    have hj : j < q := Nat.mod_lt _ hq_pos
    let col : Fin q := ⟨snakeCol (q - 1) s j, hcol_bound hj⟩
    rep col * (β col (y ⟨s, hs⟩)).1
  have hπ_elem_N : ∀ u : N, π u.1 = 1 := fun u ↦ hπ_ker.mp u.2
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i₁ i₂ heq ↦ ?_, fun m ↦ ?_⟩
    · have hπ_eq : π (g i₁) = π (g i₂) := congr_arg π heq
      dsimp only [g] at hπ_eq heq
      rw [map_mul, map_mul, hπ_elem_N, hπ_elem_N, mul_one, mul_one, hrep_π, hrep_π] at hπ_eq
      have hcol_fin := htbar.bijective.1 hπ_eq
      have hcol_eq : snakeCol (q - 1) (i₁.1 / q) (i₁.1 % q) =
          snakeCol (q - 1) (i₂.1 / q) (i₂.1 % q) := congr_arg Fin.val hcol_fin
      let col₂ : Fin q :=
        ⟨snakeCol (q - 1) (i₂.1 / q) (i₂.1 % q), hcol_bound (Nat.mod_lt _ hq_pos)⟩
      have hN_eq : β col₂ (y ⟨i₁.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr i₁.2⟩) =
          β col₂ (y ⟨i₂.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr i₂.2⟩) := by
        apply Subtype.ext
        exact mul_left_cancel (by simpa only [hcol_fin] using heq)
      have hs_eq : i₁.1 / q = i₂.1 / q :=
        congr_arg Fin.val (hy_bij.1 ((β col₂).injective hN_eq))
      rw [hs_eq] at hcol_eq
      have hj1 : i₁.1 % q < q := Nat.mod_lt _ hq_pos
      have hj2 : i₂.1 % q < q := Nat.mod_lt _ hq_pos
      have hj_eq : i₁.1 % q = i₂.1 % q := by
        have hinv := congr_arg (snakeCol (q - 1) (i₂.1 / q)) hcol_eq
        rwa [snakeCol_involutive _ (by omega), snakeCol_involutive _ (by omega)] at hinv
      exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 q, ← Nat.div_add_mod i₂.1 q, hs_eq, hj_eq])
    · obtain ⟨c₀, hc₀⟩ := htbar.bijective.2 (π m)
      have hmem : (rep c₀)⁻¹ * m ∈ N := by
        rw [hπ_ker, map_mul, map_inv, hrep_π, hc₀, inv_mul_cancel]
      obtain ⟨s₀, hs₀⟩ := ((β c₀).bijective.comp hy_bij).2 ⟨(rep c₀)⁻¹ * m, hmem⟩
      dsimp only [Function.comp_apply] at hs₀
      let j₀ : ℕ := snakeCol (q - 1) s₀.1 c₀.1
      have hj₀ : j₀ < q := hcol_bound c₀.2
      have hi₀ : s₀.1 * q + j₀ < nM := mul_add_lt_mul s₀.2 hj₀
      obtain ⟨hdiv, hmod⟩ := div_mod_mul_add hq_pos s₀.1 hj₀
      refine ⟨⟨s₀.1 * q + j₀, hi₀⟩, ?_⟩
      dsimp only [g]
      have hcol₀ : snakeCol (q - 1) ((s₀.1 * q + j₀) / q) ((s₀.1 * q + j₀) % q) = c₀.1 := by
        rw [hdiv, hmod]
        exact snakeCol_involutive s₀.1 (by omega)
      have hc_fin : (⟨snakeCol (q - 1) ((s₀.1 * q + j₀) / q) ((s₀.1 * q + j₀) % q),
          by rw [hcol₀]; exact c₀.2⟩ : Fin q) = c₀ := Fin.ext hcol₀
      have hs_fin : (⟨(s₀.1 * q + j₀) / q, by rw [hdiv]; exact s₀.2⟩ : Fin (2 * k + 1)) = s₀ :=
        Fin.ext hdiv
      rw [hc_fin, hs_fin, hs₀]
      exact mul_inv_cancel_left (rep c₀) m
  have hg_turn_odd : ∀ r : Fin k,
      consecutiveQuotient g ⟨(2 * r.1 + 1) * q,
        Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ =
      (β ⟨q - 1, by omega⟩ ((y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩)).1 := by
    intro r
    have hpos : 0 < (2 * r.1 + 1) * q := Nat.mul_pos (by omega) hq_pos
    rw [consecutiveQuotient_of_pos g
      (i := ⟨(2 * r.1 + 1) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩) hpos]
    have hprev_fin : (⟨(2 * r.1 + 1) * q - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_right (by omega) hq_pos)⟩ :
        Fin nM) = ⟨(2 * r.1) * q + (q - 1), mul_add_lt_mul (by omega) (by omega)⟩ :=
      Fin.ext (succ_mul_sub_one hq_pos (2 * r.1))
    rw [hprev_fin]
    obtain ⟨hd1, hm1⟩ := div_mod_mul_add hq_pos (2 * r.1) (show q - 1 < q by omega)
    obtain ⟨hd2, hm2⟩ := div_mod_mul_add hq_pos (2 * r.1 + 1) hq_pos
    simp only [add_zero] at hd2 hm2
    dsimp only [g]
    have hc1 : snakeCol (q - 1) (((2 * r.1) * q + (q - 1)) / q)
        (((2 * r.1) * q + (q - 1)) % q) = q - 1 := by
      rw [hd1, hm1]; simp [snakeCol]
    have hc2 : snakeCol (q - 1) (((2 * r.1 + 1) * q) / q) (((2 * r.1 + 1) * q) % q) = q - 1 := by
      rw [hd2, hm2]; simp [snakeCol]
    have hcf1 : (⟨snakeCol (q - 1) (((2 * r.1) * q + (q - 1)) / q)
        (((2 * r.1) * q + (q - 1)) % q), by rw [hc1]; omega⟩ : Fin q) = ⟨q - 1, by omega⟩ :=
      Fin.ext hc1
    have hcf2 : (⟨snakeCol (q - 1) (((2 * r.1 + 1) * q) / q) (((2 * r.1 + 1) * q) % q),
        by rw [hc2]; omega⟩ : Fin q) = ⟨q - 1, by omega⟩ := Fin.ext hc2
    have hsf1 : (⟨((2 * r.1) * q + (q - 1)) / q, by rw [hd1]; omega⟩ : Fin (2 * k + 1)) =
        ⟨2 * r.1, by omega⟩ := Fin.ext hd1
    have hsf2 : (⟨((2 * r.1 + 1) * q) / q, by rw [hd2]; omega⟩ : Fin (2 * k + 1)) =
        ⟨2 * r.1 + 1, by omega⟩ := Fin.ext hd2
    rw [hcf1, hcf2, hsf1, hsf2, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
    group
  have hg_turn_even : ∀ r : Fin k,
      consecutiveQuotient g ⟨(2 * r.1 + 2) * q,
        Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ =
      ((y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩).1 := by
    intro r
    have hpos : 0 < (2 * r.1 + 2) * q := Nat.mul_pos (by omega) hq_pos
    rw [consecutiveQuotient_of_pos g
      (i := ⟨(2 * r.1 + 2) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩) hpos]
    have hprev_fin : (⟨(2 * r.1 + 2) * q - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_right (by omega) hq_pos)⟩ :
        Fin nM) = ⟨(2 * r.1 + 1) * q + (q - 1), mul_add_lt_mul (by omega) (by omega)⟩ :=
      Fin.ext (succ_mul_sub_one hq_pos (2 * r.1 + 1))
    rw [hprev_fin]
    obtain ⟨hd1, hm1⟩ := div_mod_mul_add hq_pos (2 * r.1 + 1) (show q - 1 < q by omega)
    obtain ⟨hd2, hm2⟩ := div_mod_mul_add hq_pos (2 * r.1 + 2) hq_pos
    simp only [add_zero] at hd2 hm2
    dsimp only [g]
    have hc1 : snakeCol (q - 1) (((2 * r.1 + 1) * q + (q - 1)) / q)
        (((2 * r.1 + 1) * q + (q - 1)) % q) = 0 := by
      rw [hd1, hm1]; simp [snakeCol]
    have hc2 : snakeCol (q - 1) (((2 * r.1 + 2) * q) / q) (((2 * r.1 + 2) * q) % q) = 0 := by
      rw [hd2, hm2]; simp [snakeCol]
    have hcf1 : (⟨snakeCol (q - 1) (((2 * r.1 + 1) * q + (q - 1)) / q)
        (((2 * r.1 + 1) * q + (q - 1)) % q), by rw [hc1]; exact hq_pos⟩ : Fin q) =
        ⟨0, hq_pos⟩ := Fin.ext hc1
    have hcf2 : (⟨snakeCol (q - 1) (((2 * r.1 + 2) * q) / q) (((2 * r.1 + 2) * q) % q),
        by rw [hc2]; exact hq_pos⟩ : Fin q) = ⟨0, hq_pos⟩ := Fin.ext hc2
    have hsf1 : (⟨((2 * r.1 + 1) * q + (q - 1)) / q, by rw [hd1]; omega⟩ : Fin (2 * k + 1)) =
        ⟨2 * r.1 + 1, by omega⟩ := Fin.ext hd1
    have hsf2 : (⟨((2 * r.1 + 2) * q) / q, by rw [hd2]; omega⟩ : Fin (2 * k + 1)) =
        ⟨2 * r.1 + 2, by omega⟩ := Fin.ext hd2
    rw [hcf1, hcf2, hsf1, hsf2, hrep0, hβ0]
    simp
  let mkIntra (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1) : Fin nM :=
    ⟨s.1 * q + snakeCol q s.1 c.1,
      mul_add_lt_mul s.2 (by dsimp only [snakeCol]; split_ifs <;> omega)⟩
  have hmkIntra_div_mod : ∀ (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1),
      (mkIntra s c hc).1 / q = s.1 ∧ (mkIntra s c hc).1 % q = snakeCol q s.1 c.1 ∧
        (mkIntra s c hc).1 % q ≠ 0 := by
    intro s c hc
    have hj_lt : snakeCol q s.1 c.1 < q := by dsimp only [snakeCol]; split_ifs <;> omega
    have hj_nz : snakeCol q s.1 c.1 ≠ 0 := by dsimp only [snakeCol]; split_ifs <;> omega
    obtain ⟨hd, hm⟩ := div_mod_mul_add hq_pos s.1 hj_lt
    exact ⟨hd, hm, hm.symm ▸ hj_nz⟩
  have hmkIntra_inj : ∀ {s₁ s₂ : Fin (2 * k + 1)} {c₁ c₂ : Fin q}
      {hc₁ : 0 < c₁.1} {hc₂ : 0 < c₂.1},
      mkIntra s₁ c₁ hc₁ = mkIntra s₂ c₂ hc₂ → s₁ = s₂ ∧ c₁ = c₂ := by
    intro s₁ s₂ c₁ c₂ hc₁ hc₂ heq
    obtain ⟨hd1, hm1, _⟩ := hmkIntra_div_mod s₁ c₁ hc₁
    obtain ⟨hd2, hm2, _⟩ := hmkIntra_div_mod s₂ c₂ hc₂
    have hs_val : s₁.1 = s₂.1 := by rw [← hd1, heq, hd2]
    have hm_eq : snakeCol q s₁.1 c₁.1 = snakeCol q s₂.1 c₂.1 := by rw [← hm1, heq, hm2]
    rw [hs_val] at hm_eq
    have hc_val : c₁.1 = c₂.1 := by
      have hinv := congr_arg (snakeCol q s₂.1) hm_eq
      rwa [snakeCol_involutive _ (by omega), snakeCol_involutive _ (by omega)] at hinv
    exact ⟨Fin.ext hs_val, Fin.ext hc_val⟩
  have hmkIntra_surj : ∀ (i : Fin nM), i.1 % q ≠ 0 →
      ∃ (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1), i = mkIntra s c hc := by
    intro i hj_nz
    let s : Fin (2 * k + 1) := ⟨i.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr i.2⟩
    have hj_lt : i.1 % q < q := Nat.mod_lt _ hq_pos
    let c : Fin q := ⟨snakeCol q s.1 (i.1 % q), by dsimp only [snakeCol]; split_ifs <;> omega⟩
    have hc_pos : 0 < c.1 := by dsimp only [c, snakeCol]; split_ifs <;> omega
    refine ⟨s, c, hc_pos, Fin.ext ?_⟩
    dsimp only [mkIntra, s, c]
    rw [snakeCol_involutive _ (by omega), Nat.mul_comm, Nat.div_add_mod]
  have hg_intra : ∀ (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1),
      consecutiveQuotient g (mkIntra s c hc) =
      if s.1 % 2 = 0 then d c * (β c (y s) ^ 2).1 else (d c * (β c (y s) ^ 2).1)⁻¹ := by
    intro s c hc
    let j := snakeCol q s.1 c.1
    have hj1 : 1 ≤ j := by dsimp only [j, snakeCol]; split_ifs <;> omega
    have hj2 : j < q := by dsimp only [j, snakeCol]; split_ifs <;> omega
    have hpos : 0 < s.1 * q + j := by omega
    dsimp only [mkIntra]
    change consecutiveQuotient g ⟨s.1 * q + j, mul_add_lt_mul s.2 hj2⟩ = _
    rw [consecutiveQuotient_of_pos g (i := ⟨s.1 * q + j, mul_add_lt_mul s.2 hj2⟩) hpos]
    have hprev_fin : (⟨s.1 * q + j - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mul_add_lt_mul s.2 hj2)⟩ : Fin nM) =
        ⟨s.1 * q + (j - 1), mul_add_lt_mul s.2 (by omega)⟩ := Fin.ext (by dsimp only; omega)
    rw [hprev_fin]
    obtain ⟨hd1, hm1⟩ := div_mod_mul_add hq_pos s.1 (show j - 1 < q by omega)
    obtain ⟨hd2, hm2⟩ := div_mod_mul_add hq_pos s.1 hj2
    dsimp only [g]
    have hsf1 : (⟨(s.1 * q + (j - 1)) / q, by rw [hd1]; exact s.2⟩ : Fin (2 * k + 1)) = s :=
      Fin.ext hd1
    have hsf2 : (⟨(s.1 * q + j) / q, by rw [hd2]; exact s.2⟩ : Fin (2 * k + 1)) = s :=
      Fin.ext hd2
    have hc_succ : c = ⟨(c.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hstep_c := hβ_step (m := c.1 - 1) (by omega) (y s)
    rw [← hc_succ] at hstep_c
    by_cases hp : s.1 % 2 = 0
    · have hj_eq : j = c.1 := by simp [j, snakeCol, hp]
      have hcl1 : snakeCol (q - 1) ((s.1 * q + (j - 1)) / q) ((s.1 * q + (j - 1)) % q) =
          c.1 - 1 := by rw [hd1, hm1, hj_eq]; simp [snakeCol, hp]
      have hcl2 : snakeCol (q - 1) ((s.1 * q + j) / q) ((s.1 * q + j) % q) = c.1 := by
        rw [hd2, hm2, hj_eq]; dsimp only [snakeCol]; simp only [hp, ↓reduceIte]
      have hc1 : (⟨snakeCol (q - 1) ((s.1 * q + (j - 1)) / q) ((s.1 * q + (j - 1)) % q),
          by rw [hcl1]; omega⟩ : Fin q) = ⟨c.1 - 1, by omega⟩ := Fin.ext hcl1
      have hc2 : (⟨snakeCol (q - 1) ((s.1 * q + j) / q) ((s.1 * q + j) % q),
          by rw [hcl2]; exact c.2⟩ : Fin q) = c := Fin.ext hcl2
      simp only [hp, ↓reduceIte, hc1, hc2, hsf1, hsf2]
      exact hstep_c
    · have hj_eq : j = q - c.1 := by simp [j, snakeCol, hp]
      have hcl1 : snakeCol (q - 1) ((s.1 * q + (j - 1)) / q) ((s.1 * q + (j - 1)) % q) = c.1 := by
        rw [hd1, hm1, hj_eq]; dsimp only [snakeCol]; simp only [hp, ↓reduceIte]; omega
      have hcl2 : snakeCol (q - 1) ((s.1 * q + j) / q) ((s.1 * q + j) % q) = c.1 - 1 := by
        rw [hd2, hm2, hj_eq]; dsimp only [snakeCol]; simp only [hp, ↓reduceIte]; omega
      have hc1 : (⟨snakeCol (q - 1) ((s.1 * q + (j - 1)) / q) ((s.1 * q + (j - 1)) % q),
          by rw [hcl1]; exact c.2⟩ : Fin q) = c := Fin.ext hcl1
      have hc2 : (⟨snakeCol (q - 1) ((s.1 * q + j) / q) ((s.1 * q + j) % q),
          by rw [hcl2]; omega⟩ : Fin q) = ⟨c.1 - 1, by omega⟩ := Fin.ext hcl2
      simp only [hp, ↓reduceIte, hc1, hc2, hsf1, hsf2]
      rw [← hstep_c]
      group
  have hdecomp_turn : ∀ (i : Fin nM), i.1 % q = 0 → i.1 ≠ 0 →
      ∃ r : Fin k,
        i = ⟨(2 * r.1 + 1) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ ∨
          i = ⟨(2 * r.1 + 2) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ := by
    intro i hj0 hi_nz
    let s := i.1 / q
    have hs : s < 2 * k + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr i.2
    have hm_eq : s * q = i.1 := by
      have hd := Nat.div_add_mod i.1 q
      rw [hj0, add_zero, Nat.mul_comm] at hd
      exact hd
    have hs_pos : 1 ≤ s := pos_of_mul_eq_pos (by omega) hm_eq
    by_cases hp : s % 2 = 1
    · refine ⟨⟨(s - 1) / 2, by omega⟩, Or.inl (Fin.ext ?_)⟩
      dsimp only; rw [← hm_eq]; congr 1; omega
    · refine ⟨⟨s / 2 - 1, by omega⟩, Or.inr (Fin.ext ?_)⟩
      dsimp only; rw [← hm_eq]; congr 1; omega
  have hg_mem_N_iff : ∀ i : Fin nM, consecutiveQuotient g i ∈ N ↔ i.1 % q = 0 := by
    intro i
    by_cases hj0 : i.1 % q = 0
    · refine ⟨fun _ ↦ hj0, fun _ ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, hnM_pos⟩ from Fin.ext hi0, consecutiveQuotient_mk_zero]
        exact N.one_mem
      · obtain ⟨r, rfl | rfl⟩ := hdecomp_turn i hj0 hi0
        · rw [hg_turn_odd]; exact Subtype.prop _
        · rw [hg_turn_even]; exact Subtype.prop _
    · refine ⟨fun hmem ↦ False.elim ?_, fun h ↦ absurd h hj0⟩
      obtain ⟨s, c, hc_pos, rfl⟩ := hmkIntra_surj i hj0
      rw [hg_intra s c hc_pos, hπ_ker] at hmem
      split_ifs at hmem
      · rw [map_mul, hπ_elem_N, mul_one, hd_π] at hmem
        exact htbar_ne_one hc_pos hmem
      · rw [map_inv, inv_eq_one, map_mul, hπ_elem_N, mul_one, hd_π] at hmem
        exact htbar_ne_one hc_pos hmem
  have hcol_solve : ∀ (c : Fin q) (t : M), π (d c) = π t →
      ∃! s : Fin (2 * k + 1), d c * (β c (y s) ^ 2).1 = t := by
    intro c t hπt
    have hmem : (d c)⁻¹ * t ∈ N := by rw [hπ_ker, map_mul, map_inv, hπt, inv_mul_cancel]
    obtain ⟨s₀, hs₀, huniq⟩ := (hcol_bij c).existsUnique ⟨(d c)⁻¹ * t, hmem⟩
    have hiff : ∀ s : Fin (2 * k + 1),
        d c * (β c (y s) ^ 2).1 = t ↔ β c (y s) ^ 2 = ⟨(d c)⁻¹ * t, hmem⟩ := fun s ↦
      ⟨fun h ↦ Subtype.ext (eq_inv_mul_of_mul_eq h),
       fun h ↦ by rw [congr_arg Subtype.val h, mul_inv_cancel_left]⟩
    exact ⟨s₀, (hiff s₀).mpr hs₀, fun s hs ↦ huniq s ((hiff s).mp hs)⟩
  refine ⟨nM, g, (isTerrace_iff_card_filter g).mpr ⟨hg_bij, fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · have ha1 : a ≠ 1 := fun h1 ↦ ha (by rw [h1, one_pow])
    have ha_ne_inv : a ≠ a⁻¹ := fun hinv ↦ ha (by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel a)
    by_cases haN : a ∈ N
    · let u : N := ⟨a, haN⟩
      have hu1 : u ≠ 1 := fun h ↦ ha1 (congr_arg Subtype.val h)
      have hβu1 : (β ⟨q - 1, by omega⟩).symm u ≠ 1 :=
        fun h ↦ hu1 (by simpa using congr_arg (β ⟨q - 1, by omega⟩) h)
      obtain ⟨r₁, hr₁, huniq₁⟩ := hy_odd ((β ⟨q - 1, by omega⟩).symm u) hβu1
      obtain ⟨r₂, hr₂, huniq₂⟩ := hy_even u hu1
      let i₁ : Fin nM := ⟨(2 * r₁.1 + 1) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩
      let i₂ : Fin nM := ⟨(2 * r₂.1 + 2) * q, Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩
      have hi_ne : i₁ ≠ i₂ := fun h ↦ by
        have heq := Nat.eq_of_mul_eq_mul_right hq_pos (congr_arg Fin.val h)
        omega
      have hturn1_iff : ∀ r : Fin k,
          (consecutiveQuotient g ⟨(2 * r.1 + 1) * q,
              Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ = a ∨
            consecutiveQuotient g ⟨(2 * r.1 + 1) * q,
              Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ = a⁻¹) ↔
          ((y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ =
              (β ⟨q - 1, by omega⟩).symm u ∨
            (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ =
              ((β ⟨q - 1, by omega⟩).symm u)⁻¹) := fun r ↦ by
        rw [hg_turn_odd, ← map_inv (β ⟨q - 1, by omega⟩).symm]
        have h1 : (β ⟨q - 1, by omega⟩ ((y ⟨2 * r.1, by omega⟩)⁻¹ *
            y ⟨2 * r.1 + 1, by omega⟩)).1 = a ↔
            (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ =
            (β ⟨q - 1, by omega⟩).symm u := by
          change _ = u.1 ↔ _
          exact Subtype.ext_iff.symm.trans (β ⟨q - 1, by omega⟩).eq_symm_apply.symm
        have h2 : (β ⟨q - 1, by omega⟩ ((y ⟨2 * r.1, by omega⟩)⁻¹ *
            y ⟨2 * r.1 + 1, by omega⟩)).1 = a⁻¹ ↔
            (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ =
            (β ⟨q - 1, by omega⟩).symm u⁻¹ := by
          change _ = (u⁻¹ : N).1 ↔ _
          exact Subtype.ext_iff.symm.trans (β ⟨q - 1, by omega⟩).eq_symm_apply.symm
        exact or_congr h1 h2
      have hturn2_iff : ∀ r : Fin k,
          (consecutiveQuotient g ⟨(2 * r.1 + 2) * q,
              Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ = a ∨
            consecutiveQuotient g ⟨(2 * r.1 + 2) * q,
              Nat.mul_lt_mul_of_pos_right (by omega) hq_pos⟩ = a⁻¹) ↔
          ((y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u ∨
            (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u⁻¹) := fun r ↦ by
        rw [hg_turn_even]
        have h1 : ((y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩).1 = a ↔
            (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u := by
          change _ = u.1 ↔ _
          exact Subtype.ext_iff.symm
        have h2 : ((y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩).1 = a⁻¹ ↔
            (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = u⁻¹ := by
          change _ = (u⁻¹ : N).1 ↔ _
          exact Subtype.ext_iff.symm
        exact or_congr h1 h2
      refine Finset.card_eq_two.mpr ⟨i₁, i₂, hi_ne, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have hj0 : i.1 % q = 0 := (hg_mem_N_iff i).mp
          (hi.elim (fun h ↦ h ▸ haN) (fun h ↦ h ▸ N.inv_mem haN))
        have hi_nz : i.1 ≠ 0 := fun h0 ↦ by
          rw [show i = ⟨0, hnM_pos⟩ from Fin.ext h0, consecutiveQuotient_mk_zero] at hi
          exact hi.elim (fun h ↦ ha1 h.symm) (fun h ↦ ha1 (inv_eq_one.mp h.symm))
        obtain ⟨r, rfl | rfl⟩ := hdecomp_turn i hj0 hi_nz
        · exact Or.inl (by simp [i₁, huniq₁ r ((hturn1_iff r).mp hi)])
        · exact Or.inr (by simp [i₂, huniq₂ r ((hturn2_iff r).mp hi)])
      · rcases hi with rfl | rfl
        · exact (hturn1_iff r₁).mpr hr₁
        · exact (hturn2_iff r₂).mpr hr₂
    · have hπa_ne1 : π a ≠ 1 := fun h1 ↦ haN (hπ_ker.mpr h1)
      have hintra_pair : ∀ (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1),
          (consecutiveQuotient g (mkIntra s c hc) = a ∨
            consecutiveQuotient g (mkIntra s c hc) = a⁻¹) ↔
          (d c * (β c (y s) ^ 2).1 = a ∨ d c * (β c (y s) ^ 2).1 = a⁻¹) := by
        intro s c hc
        rw [hg_intra s c hc]
        split_ifs
        · rfl
        · rw [inv_eq_iff_eq_inv, inv_inj, or_comm]
      by_cases hπsq : (π a) ^ 2 = 1
      · have hπ_inv : (π a)⁻¹ = π a :=
          mul_left_cancel (a := π a) (by rw [mul_inv_cancel, ← sq, hπsq])
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
          (((isTerrace_iff_card_filter tbar).mp htbar).2.2 (π a) hπsq)
        have hc₀_eq : consecutiveQuotient tbar c₀ = π a := by
          have hm : c₀ ∈ ({c₀} : Finset (Fin q)) := Finset.mem_singleton_self c₀
          rw [← hc₀, Finset.mem_filter] at hm
          exact hm.2
        have hc₀_pos : 0 < c₀.1 := by
          by_contra h0
          have hc0 : c₀ = ⟨0, hq_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [hc0, consecutiveQuotient_mk_zero] at hc₀_eq
          exact hπa_ne1 hc₀_eq.symm
        obtain ⟨s₁, hs₁, huniq₁⟩ := hcol_solve c₀ a (by rw [hd_π, hc₀_eq])
        obtain ⟨s₂, hs₂, huniq₂⟩ := hcol_solve c₀ a⁻¹ (by rw [hd_π, hc₀_eq, map_inv, hπ_inv])
        have hs_ne : s₁ ≠ s₂ := fun h ↦ ha_ne_inv <|
          hs₁.symm.trans ((congr_arg (fun s ↦ d c₀ * (β c₀ (y s) ^ 2).1) h).trans hs₂)
        let i₁ := mkIntra s₁ c₀ hc₀_pos
        let i₂ := mkIntra s₂ c₀ hc₀_pos
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hs_ne (hmkIntra_inj (hc₁ := hc₀_pos) (hc₂ := hc₀_pos) h).1
        refine Finset.card_eq_two.mpr ⟨i₁, i₂, hi_ne, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
        · have hj_nz : i.1 % q ≠ 0 := fun hj0 ↦ by
            have hmemN := (hg_mem_N_iff i).mpr hj0
            exact hi.elim (fun h ↦ haN (h ▸ hmemN)) (fun h ↦ haN (N.inv_mem_iff.mp (h ▸ hmemN)))
          obtain ⟨s, c, hc_pos, rfl⟩ := hmkIntra_surj i hj_nz
          rw [hintra_pair s c hc_pos] at hi
          have hc_mem : c ∈ Finset.univ.filter (fun x ↦ consecutiveQuotient tbar x = π a) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hd_π]
            rcases hi with h | h
            · have hπ := congr_arg π h; rwa [map_mul, hπ_elem_N, mul_one] at hπ
            · have hπ := congr_arg π h; rwa [map_mul, hπ_elem_N, mul_one, map_inv, hπ_inv] at hπ
          rw [hc₀, Finset.mem_singleton] at hc_mem
          subst hc_mem
          exact hi.imp (fun h ↦ by simp [i₁, huniq₁ s h]) (fun h ↦ by simp [i₂, huniq₂ s h])
        · rcases hi with rfl | rfl
          · exact (hintra_pair s₁ c₀ hc₀_pos).mpr (Or.inl hs₁)
          · exact (hintra_pair s₂ c₀ hc₀_pos).mpr (Or.inr hs₂)
      · have hπ_ne_inv : π a ≠ (π a)⁻¹ := fun hinv ↦ hπsq (by
          rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel (π a))
        obtain ⟨c₁, c₂, hc_ne, hc_set⟩ := Finset.card_eq_two.mp
          (((isTerrace_iff_card_filter tbar).mp htbar).2.1 (π a) hπsq)
        have hc_prop : ∀ c : Fin q, c ∈ ({c₁, c₂} : Finset (Fin q)) ↔
            (consecutiveQuotient tbar c = π a ∨ consecutiveQuotient tbar c = (π a)⁻¹) := fun c ↦ by
          rw [← hc_set, Finset.mem_filter, and_iff_right (Finset.mem_univ c)]
        have hc₁_or := (hc_prop c₁).mp (by simp)
        have hc₂_or := (hc_prop c₂).mp (by simp)
        have hc_pos_of_or : ∀ {c : Fin q},
            consecutiveQuotient tbar c = π a ∨ consecutiveQuotient tbar c = (π a)⁻¹ → 0 < c.1 := by
          intro c hor
          by_contra h0
          have hc0 : c = ⟨0, hq_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [hc0, consecutiveQuotient_mk_zero] at hor
          exact hor.elim (fun h ↦ hπa_ne1 h.symm) (fun h ↦ hπa_ne1 (inv_eq_one.mp h.symm))
        have hc₁_pos : 0 < c₁.1 := hc_pos_of_or hc₁_or
        have hc₂_pos : 0 < c₂.1 := hc_pos_of_or hc₂_or
        have hcol_pair_unique : ∀ (c : Fin q),
            consecutiveQuotient tbar c = π a ∨ consecutiveQuotient tbar c = (π a)⁻¹ →
            ∃! s : Fin (2 * k + 1),
              d c * (β c (y s) ^ 2).1 = a ∨ d c * (β c (y s) ^ 2).1 = a⁻¹ := by
          intro c hor
          rcases hor with hpos_c | hneg_c
          · obtain ⟨s₀, hs₀, huniq⟩ := hcol_solve c a (by rw [hd_π, hpos_c])
            refine ⟨s₀, Or.inl hs₀, fun s hs ↦ huniq s (hs.resolve_right fun h ↦ ?_)⟩
            have hπ := congr_arg π h
            rw [map_mul, hπ_elem_N, mul_one, hd_π, hpos_c, map_inv] at hπ
            exact hπ_ne_inv hπ
          · obtain ⟨s₀, hs₀, huniq⟩ := hcol_solve c a⁻¹ (by rw [hd_π, hneg_c, map_inv])
            refine ⟨s₀, Or.inr hs₀, fun s hs ↦ huniq s (hs.resolve_left fun h ↦ ?_)⟩
            have hπ := congr_arg π h
            rw [map_mul, hπ_elem_N, mul_one, hd_π, hneg_c] at hπ
            exact hπ_ne_inv hπ.symm
        obtain ⟨s₁, hs₁, huniq₁⟩ := hcol_pair_unique c₁ hc₁_or
        obtain ⟨s₂, hs₂, huniq₂⟩ := hcol_pair_unique c₂ hc₂_or
        let i₁ := mkIntra s₁ c₁ hc₁_pos
        let i₂ := mkIntra s₂ c₂ hc₂_pos
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hc_ne (hmkIntra_inj (hc₁ := hc₁_pos) (hc₂ := hc₂_pos) h).2
        refine Finset.card_eq_two.mpr ⟨i₁, i₂, hi_ne, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
        · have hj_nz : i.1 % q ≠ 0 := fun hj0 ↦ by
            have hmemN := (hg_mem_N_iff i).mpr hj0
            exact hi.elim (fun h ↦ haN (h ▸ hmemN)) (fun h ↦ haN (N.inv_mem_iff.mp (h ▸ hmemN)))
          obtain ⟨s, c, hc_pos, rfl⟩ := hmkIntra_surj i hj_nz
          rw [hintra_pair s c hc_pos] at hi
          have hc_or : consecutiveQuotient tbar c = π a ∨
              consecutiveQuotient tbar c = (π a)⁻¹ := by
            rw [← hd_π]
            rcases hi with h | h
            · left; have hπ := congr_arg π h; rwa [map_mul, hπ_elem_N, mul_one] at hπ
            · right; have hπ := congr_arg π h; rwa [map_mul, hπ_elem_N, mul_one, map_inv] at hπ
          have hc_in := (hc_prop c).mpr hc_or
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl
          · exact Or.inl (by simp [i₁, huniq₁ s hi])
          · exact Or.inr (by simp [i₂, huniq₂ s hi])
        · rcases hi with rfl | rfl
          · exact (hintra_pair s₁ c₁ hc₁_pos).mpr hs₁
          · exact (hintra_pair s₂ c₂ hc₂_pos).mpr hs₂
  · by_cases haN : a ∈ N
    · have ha1 : a = 1 := by
        have hsqN : (⟨a, haN⟩ : N) ^ 2 = 1 := Subtype.ext ha
        exact congr_arg Subtype.val ((sq_eq_one_iff_eq_one_of_odd_natCard hodd _).mp hsqN)
      subst ha1
      refine Finset.card_eq_one.mpr ⟨⟨0, hnM_pos⟩, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [hi, consecutiveQuotient_mk_zero]⟩
      have hj0 : i.1 % q = 0 := (hg_mem_N_iff i).mp (hi ▸ N.one_mem)
      by_contra hne0
      obtain ⟨r, rfl | rfl⟩ := hdecomp_turn i hj0 (fun h0 ↦ hne0 (Fin.ext h0))
      · rw [hg_turn_odd] at hi
        have hmul1 : (y ⟨2 * r.1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 1, by omega⟩ = 1 :=
          (β ⟨q - 1, by omega⟩).map_eq_one_iff.mp (Subtype.ext hi)
        have hyeq : 2 * r.1 = 2 * r.1 + 1 := congr_arg Fin.val (hy_bij.1 (inv_mul_eq_one.mp hmul1))
        omega
      · rw [hg_turn_even] at hi
        have hmul1 : (y ⟨2 * r.1 + 1, by omega⟩)⁻¹ * y ⟨2 * r.1 + 2, by omega⟩ = 1 :=
          Subtype.ext hi
        have hyeq : 2 * r.1 + 1 = 2 * r.1 + 2 :=
          congr_arg Fin.val (hy_bij.1 (inv_mul_eq_one.mp hmul1))
        omega
    · have ha_inv : a⁻¹ = a :=
        mul_left_cancel (a := a) (by rw [mul_inv_cancel, ← sq, ha])
      have hπsq : (π a) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
      have hπa_ne1 : π a ≠ 1 := fun h1 ↦ haN (hπ_ker.mpr h1)
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp
        (((isTerrace_iff_card_filter tbar).mp htbar).2.2 (π a) hπsq)
      have hc₀_eq : consecutiveQuotient tbar c₀ = π a := by
        have hm : c₀ ∈ ({c₀} : Finset (Fin q)) := Finset.mem_singleton_self c₀
        rw [← hc₀, Finset.mem_filter] at hm
        exact hm.2
      have hc₀_pos : 0 < c₀.1 := by
        by_contra h0
        have hc0 : c₀ = ⟨0, hq_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [hc0, consecutiveQuotient_mk_zero] at hc₀_eq
        exact hπa_ne1 hc₀_eq.symm
      obtain ⟨s₀, hs₀, huniq⟩ := hcol_solve c₀ a (by rw [hd_π, hc₀_eq])
      let i₀ := mkIntra s₀ c₀ hc₀_pos
      have hintra_eq : ∀ (s : Fin (2 * k + 1)) (c : Fin q) (hc : 0 < c.1),
          consecutiveQuotient g (mkIntra s c hc) = a ↔ d c * (β c (y s) ^ 2).1 = a := by
        intro s c hc
        rw [hg_intra s c hc]
        split_ifs
        · rfl
        · rw [inv_eq_iff_eq_inv, ha_inv]
      refine Finset.card_eq_one.mpr ⟨i₀, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [hi]; exact (hintra_eq s₀ c₀ hc₀_pos).mpr hs₀⟩
      have hj_nz : i.1 % q ≠ 0 := fun hj0 ↦ haN (hi ▸ (hg_mem_N_iff i).mpr hj0)
      obtain ⟨s, c, hc_pos, rfl⟩ := hmkIntra_surj i hj_nz
      rw [hintra_eq s c hc_pos] at hi
      have hc_mem : c ∈ Finset.univ.filter (fun x ↦ consecutiveQuotient tbar x = π a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hd_π]
        have hπ := congr_arg π hi
        rwa [map_mul, hπ_elem_N, mul_one] at hπ
      rw [hc₀, Finset.mem_singleton] at hc_mem
      subst hc_mem
      simp [i₀, huniq s hi]

/-- If `N` is a normal solvable subgroup of odd cardinality in a finite group `M` and the quotient
`M ⧸ N` is terraced, then `M` is terraced. -/
theorem isTerraced_of_odd_isSolvable_normal {M : Type*} [Group M] [Finite M]
    (N : Subgroup M) [N.Normal] [Group.IsSolvable N]
    (hodd : Odd (Nat.card N)) (hq : IsTerraced (M ⧸ N)) :
    IsTerraced M := by
  suffices hmain : ∀ (n : ℕ) (H : Subgroup M) [H.Normal] [Group.IsSolvable H],
      Nat.card H = n → Odd (Nat.card H) → IsTerraced (M ⧸ H) → IsTerraced M from
    hmain (Nat.card N) N rfl hodd hq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hn hoddH hqH
    by_cases hle1 : Nat.card H ≤ 1
    · have hbot : H = ⊥ := (Subgroup.card_le_one_iff_eq_bot H).mp hle1
      subst hbot
      exact (QuotientGroup.quotientBot (G := M)).isTerraced_iff.mp hqH
    · have hne_bot : H ≠ ⊥ := by
        rintro rfl
        exact hle1 (by simp)
      have _ : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hne_bot
      let D' : Subgroup M := ⁅H, H⁆
      have hle : D' ≤ H := Subgroup.commutator_le_right H H
      have hlt : D' < H := by
        change ⁅H, H⁆ < H
        conv_rhs => rw [← H.range_subtype, MonoidHom.range_eq_map]
        rw [← Subgroup.map_subtype_commutator, Subgroup.map_subtype_lt_map_subtype]
        exact Group.IsSolvable.commutator_lt_top_of_nontrivial H
      have hcard_lt : Nat.card D' < n := by
        rw [← hn]
        exact Subgroup.card_lt_of_lt hlt
      have hoddD' : Odd (Nat.card D') := odd_of_dvd hoddH (Subgroup.card_dvd_of_le hle)
      have hmap_eq : (_root_.commutator H).map H.subtype = D' :=
        Subgroup.map_subtype_commutator H
      have _ : Group.IsSolvable D' := by
        rw [← hmap_eq]
        let eComm := (_root_.commutator H).equivMapOfInjective H.subtype H.subtype_injective
        exact Group.isSolvable_of_surjective (f := eComm.toMonoidHom) eComm.surjective
      let πD : M →* M ⧸ D' := QuotientGroup.mk' D'
      let Hbar : Subgroup (M ⧸ D') := H.map πD
      have _ : Hbar.Normal := (inferInstance : H.Normal).map πD (QuotientGroup.mk'_surjective D')
      have _ : IsMulCommutative Hbar := ⟨⟨by
        rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
        apply Subtype.ext
        dsimp only [Subgroup.coe_mul]
        rw [← map_mul, ← map_mul]
        apply eq_of_mul_inv_eq_one
        rw [← map_inv, ← map_mul, mul_inv_rev, ← mul_assoc]
        exact (QuotientGroup.eq_one_iff (x * y * x⁻¹ * y⁻¹)).mpr
          (Subgroup.commutator_mem_commutator hx hy)⟩⟩
      let projH : H →* Hbar :=
        { toFun := fun x ↦ ⟨πD x.1, Subgroup.mem_map_of_mem πD x.2⟩
          map_one' := Subtype.ext (map_one πD)
          map_mul' := fun x y ↦ Subtype.ext (map_mul πD x.1 y.1) }
      have hprojH_surj : Function.Surjective projH := by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hodd_Hbar : Odd (Nat.card Hbar) :=
        odd_of_dvd hoddH (Subgroup.card_dvd_of_surjective hprojH_surj)
      have hq_bar : IsTerraced ((M ⧸ D') ⧸ Hbar) :=
        (QuotientGroup.quotientQuotientEquivQuotient D' H hle).isTerraced_iff.mpr hqH
      have hMD' : IsTerraced (M ⧸ D') :=
        isTerraced_of_odd_isMulCommutative_normal Hbar hodd_Hbar hq_bar
      exact ih (Nat.card D') hcard_lt D' rfl hoddD' hMD'

end PaperLib.AndersonIhrig
