/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.Algebra.Group.SymmetricMultilinear
public import PaperLib.FieldTheory.RatFunc.Derivative

import PaperLib.Algebra.Group.DjokovicPolynomial

/-!
# Higher-Order Derivations in the Sense of Reich–Unger

This module develops the recursive notion of derivations of order `n` between commutative rings
`F` and `K` (`Algebra F K`), following Unger–Reich (1998) and Gselmann–Kiss–Vincze (2018). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Recursive definition and algebraic closure**: `HigherOrderDerivation.IsDerivationOfOrder`,
   additivity, vanishing at `0` and `1`, `K`-module closure, filtration monotonicity
   `IsDerivationOfOrder.mono`, and equivalence with ordinary derivations at order `1`.
2. **Multi-variable Leibniz defect and polarization**: `HigherOrderDerivation.leibnizDefect`,
   the inductive recurrence `leibnizDefect_succ_cons`, equivalence with `IsDerivationOfOrder`,
   symmetric `(n + 1)`-multilinear bundling `leibnizDefectMultilinear`, and the single-variable
   alternating binomial power characterization over `ℚ`-modules
   `isDerivationOfOrder_iff_forall_alternating_pow_eq_zero`.
3. **Shifted-polynomial functional-equation criterion**: `isDerivationOfOrder_of_poly_eq_zero`,
   deducing `IsDerivationOfOrder (m - 1) a` from a homogeneous polynomial functional equation
   `∑ r, c r * ι(x) ^ (N - r) * a (x ^ r) = 0` whose shifted polynomial `P(w + 1)` vanishes at
   degrees `1 ≤ j < m` and has nonzero `w ^ m` coefficient.
4. **Concrete separation witnesses**: `RatFunc.deriv` and its square on `RatFunc ℚ`, separating
   orders `0`, `1`, and `2`.

## Main definitions

* `HigherOrderDerivation.IsDerivationOfOrder`: recursive predicate for derivations of order `n`.
* `HigherOrderDerivation.leibnizDefect`: `(n + 1)`-variable alternating Leibniz defect of a map
  `f : F → K`.
* `HigherOrderDerivation.leibnizDefectMultilinear`: symmetric `ℤ`-multilinear bundling of the
  `(n + 1)`-variable Leibniz defect for additive maps.

## Main results

* `HigherOrderDerivation.IsDerivationOfOrder.map_add`,
  `HigherOrderDerivation.IsDerivationOfOrder.map_zero`,
  `HigherOrderDerivation.IsDerivationOfOrder.map_one`,
  `HigherOrderDerivation.IsDerivationOfOrder.mono`,
  `HigherOrderDerivation.isDerivationOfOrder_one_iff`,
  `HigherOrderDerivation.isDerivationOfOrder_one_of_derivation`: algebraic closure, filtration
  monotonicity, and characterization at order `1`.
* `HigherOrderDerivation.leibnizDefect_succ_cons`,
  `HigherOrderDerivation.isDerivationOfOrder_iff_leibnizDefect_eq_zero`,
  `HigherOrderDerivation.isSymmetric_leibnizDefectMultilinear`,
  `HigherOrderDerivation.leibnizDefect_diag`,
  `HigherOrderDerivation.isDerivationOfOrder_iff_forall_alternating_pow_eq_zero`:
  Leibniz-defect recurrence, symmetry, diagonal formula, and binomial characterization.
* `HigherOrderDerivation.isDerivationOfOrder_of_poly_eq_zero`: shifted-polynomial criterion for
  additive maps satisfying a homogeneous power functional equation.
* `HigherOrderDerivation.isDerivationOfOrder_one_ratFuncDeriv`,
  `HigherOrderDerivation.not_isDerivationOfOrder_zero_ratFuncDeriv`,
  `HigherOrderDerivation.isDerivationOfOrder_two_ratFuncDerivSq`,
  `HigherOrderDerivation.not_isDerivationOfOrder_one_ratFuncDerivSq`: strict filtration witnesses.

## References

* E. Gselmann, G. Kiss, and Cs. Vincze, *On functional equations characterizing derivations: methods
  and examples*, Results Math. **73** (2018), no. 2, Art. 74, `doi:10.1007/s00025-018-0833-6`.
* S. Lang, *Algebra*, Graduate Texts in Mathematics **211**, Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1987, `doi:10.1017/cbo9781139171762`.
* A. Unger and L. Reich, *Derivationen höherer Ordnung als Lösungen von Funktionalgleichungen*,
  Grazer Math. Ber. **336** (1998), 1–84.

## Tags

higher-order derivation, Leibniz defect, functional equation, polarization, algebraic derivation
-/

public section

namespace HigherOrderDerivation

open Finset Polynomial

section Basic

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

/-- A map `f : F → K` is a derivation of order `n` (in the sense of Unger and Reich) if:
for `n = 0`, `f` is identically zero; for `n + 1`, `f` is additive and there exists a
bi-derivation `B : F → F → K` of order `n` (a derivation of order `n` in each variable) such that
`f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y = B x y` for all `x, y : F`. -/
@[expose] def IsDerivationOfOrder : ℕ → (F → K) → Prop
  | 0, f => ∀ x : F, f x = 0
  | n + 1, f =>
      (∀ x y : F, f (x + y) = f x + f y) ∧
      ∃ B : F → F → K,
        (∀ x : F, IsDerivationOfOrder n (B x)) ∧
        (∀ y : F, IsDerivationOfOrder n (fun x ↦ B x y)) ∧
        ∀ x y : F, f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y = B x y

/-- Characterization of derivations of order `0`. -/
@[simp, grind =]
theorem isDerivationOfOrder_zero_iff {f : F → K} :
    IsDerivationOfOrder 0 f ↔ ∀ x : F, f x = 0 := Iff.rfl

/-- Characterization of derivations of order `n + 1`. -/
@[simp, grind =]
theorem isDerivationOfOrder_succ_iff {n : ℕ} {f : F → K} :
    IsDerivationOfOrder (n + 1) f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧
      ∃ B : F → F → K,
        (∀ x : F, IsDerivationOfOrder n (B x)) ∧
        (∀ y : F, IsDerivationOfOrder n (fun x ↦ B x y)) ∧
        ∀ x y : F, f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y = B x y := Iff.rfl

/-- Every derivation of order `n` is additive. -/
theorem IsDerivationOfOrder.map_add {n : ℕ} {f : F → K} (hf : IsDerivationOfOrder n f) (x y : F) :
    f (x + y) = f x + f y := by
  cases n with
  | zero =>
    rw [isDerivationOfOrder_zero_iff] at hf
    simp [hf]
  | succ n => exact hf.1 x y

/-- Every derivation of order `n` sends `0` to `0`. -/
theorem IsDerivationOfOrder.map_zero {n : ℕ} {f : F → K} (hf : IsDerivationOfOrder n f) :
    f 0 = 0 := by
  have h := hf.map_add 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

/-- Every derivation of order `n` sends `1` to `0`. -/
theorem IsDerivationOfOrder.map_one {n : ℕ} {f : F → K} (hf : IsDerivationOfOrder n f) :
    f 1 = 0 := by
  induction n generalizing f with
  | zero => exact hf 1
  | succ n ih =>
    obtain ⟨_, B, hB1, _, hBeq⟩ := hf
    have h1 := hBeq 1 1
    have hB11 : B 1 1 = 0 := ih (hB1 1)
    rw [mul_one, _root_.map_one (algebraMap F K), one_mul, mul_one, hB11] at h1
    have : -f 1 = 0 := by linear_combination h1
    exact neg_eq_zero.mp this

/-- The zero function is a derivation of order `n` for every `n : ℕ`. -/
theorem isDerivationOfOrder_zero_fun (n : ℕ) : IsDerivationOfOrder n (0 : F → K) := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ 0, fun _ ↦ ih, fun _ ↦ ih, fun _ _ ↦ by simp⟩

/-- Derivations of order `n` are closed under addition. -/
theorem IsDerivationOfOrder.add {n : ℕ} {f g : F → K}
    (hf : IsDerivationOfOrder n f) (hg : IsDerivationOfOrder n g) :
    IsDerivationOfOrder n (f + g) := by
  induction n generalizing f g with
  | zero => intro x; simp [hf x, hg x]
  | succ n ih =>
    obtain ⟨hfadd, Bf, hBf1, hBf2, hBfeq⟩ := hf
    obtain ⟨hgadd, Bg, hBg1, hBg2, hBgeq⟩ := hg
    refine ⟨fun x y ↦ by simp only [Pi.add_apply, hfadd, hgadd]; abel,
      fun x y ↦ Bf x y + Bg x y, fun x ↦ ih (hBf1 x) (hBg1 x), fun y ↦ ih (hBf2 y) (hBg2 y),
      fun x y ↦ ?_⟩
    simp only [Pi.add_apply]
    linear_combination hBfeq x y + hBgeq x y

/-- Derivations of order `n` are closed under negation. -/
theorem IsDerivationOfOrder.neg {n : ℕ} {f : F → K} (hf : IsDerivationOfOrder n f) :
    IsDerivationOfOrder n (-f) := by
  induction n generalizing f with
  | zero => intro x; simp [hf x]
  | succ n ih =>
    obtain ⟨hfadd, B, hB1, hB2, hBeq⟩ := hf
    refine ⟨fun x y ↦ by simp only [Pi.neg_apply, hfadd, neg_add],
      fun x y ↦ -B x y, fun x ↦ ih (hB1 x), fun y ↦ ih (hB2 y), fun x y ↦ ?_⟩
    simp only [Pi.neg_apply]
    linear_combination -hBeq x y

/-- Derivations of order `n` are closed under `K`-scalar multiplication. -/
theorem IsDerivationOfOrder.smul {n : ℕ} {f : F → K} (c : K) (hf : IsDerivationOfOrder n f) :
    IsDerivationOfOrder n (c • f) := by
  induction n generalizing f with
  | zero => intro x; simp [hf x]
  | succ n ih =>
    obtain ⟨hfadd, B, hB1, hB2, hBeq⟩ := hf
    refine ⟨fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hfadd, mul_add],
      fun x y ↦ c * B x y, fun x ↦ ih (hB1 x), fun y ↦ ih (hB2 y), fun x y ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hBeq x y

private theorem isDerivationOfOrder_succ_of_order {n : ℕ} {f : F → K}
    (hf : IsDerivationOfOrder n f) : IsDerivationOfOrder (n + 1) f := by
  induction n generalizing f with
  | zero =>
    rw [isDerivationOfOrder_zero_iff] at hf
    refine ⟨fun x y ↦ by simp [hf], fun _ _ ↦ 0, fun _ ↦ isDerivationOfOrder_zero_fun 0,
      fun _ ↦ isDerivationOfOrder_zero_fun 0, fun x y ↦ by simp [hf]⟩
  | succ n ih =>
    obtain ⟨hfadd, B, hB1, hB2, hBeq⟩ := hf
    exact ⟨hfadd, B, fun x ↦ ih (hB1 x), fun y ↦ ih (hB2 y), hBeq⟩

/-- Filtration monotonicity: every derivation of order `m` is a derivation of order `n` whenever
`m ≤ n`. -/
theorem IsDerivationOfOrder.mono {m n : ℕ} (hmn : m ≤ n) {f : F → K}
    (hf : IsDerivationOfOrder m f) : IsDerivationOfOrder n f := by
  induction hmn with
  | refl => exact hf
  | step _ ih => exact isDerivationOfOrder_succ_of_order ih

/-- A map `f : F → K` is a derivation of order `1` iff it is additive and satisfies the Leibniz
rule `f (x * y) = algebraMap F K x * f y + f x * algebraMap F K y`. -/
theorem isDerivationOfOrder_one_iff {f : F → K} :
    IsDerivationOfOrder 1 f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧
      ∀ x y : F, f (x * y) = algebraMap F K x * f y + f x * algebraMap F K y := by
  constructor
  · rintro ⟨hadd, B, hB1, _, hBeq⟩
    refine ⟨hadd, fun x y ↦ ?_⟩
    have h0 := hB1 x y
    have h := hBeq x y
    rw [h0] at h
    linear_combination h
  · rintro ⟨hadd, hmul⟩
    refine ⟨hadd, fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x y ↦ ?_⟩
    rw [hmul x y]; ring

/-- Every `ℤ`-derivation `D : Derivation ℤ F K` is a derivation of order `1`. -/
theorem isDerivationOfOrder_one_of_derivation (D : Derivation ℤ F K) :
    IsDerivationOfOrder 1 (D : F → K) := by
  rw [isDerivationOfOrder_one_iff]
  refine ⟨fun x y ↦ D.map_add x y, fun x y ↦ ?_⟩
  rw [D.leibniz, Algebra.smul_def, Algebra.smul_def]
  ring

end Basic

section LeibnizDefect

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

/-- The `(n + 1)`-variable alternating Leibniz defect of a map `f : F → K`:
`Λ_n(f)(v) = ∑_{∅ ≠ S ⊆ Fin (n + 1)} (-1)^(n + 1 - |S|) (∏_{i ∉ S} ι(v i)) * f (∏_{i ∈ S} v i)`.
-/
@[expose] def leibnizDefect (n : ℕ) (f : F → K) (v : Fin (n + 1) → F) : K :=
  ∑ s ∈ (univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty,
    (-1 : ℤ) ^ (n + 1 - s.card) •
      ((∏ i ∈ sᶜ, algebraMap F K (v i)) * f (∏ i ∈ s, v i))

/-- Definitional expansion of `HigherOrderDerivation.leibnizDefect`. -/
theorem leibnizDefect_def (n : ℕ) (f : F → K) (v : Fin (n + 1) → F) :
    leibnizDefect n f v =
      ∑ s ∈ (univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (n + 1 - s.card) •
          ((∏ i ∈ sᶜ, algebraMap F K (v i)) * f (∏ i ∈ s, v i)) := by
  unfold leibnizDefect
  rfl

private lemma leibnizDefect_zero (f : F → K) (v : Fin 1 → F) :
    leibnizDefect 0 f v = f (v 0) := by
  rw [leibnizDefect_def]
  have hset : (univ : Finset (Fin 1)).powerset.filter Finset.Nonempty = {univ} := by
    ext s
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ eq_univ_of_forall fun j ↦ Subsingleton.elim j i ▸ hi, ?_⟩
    rintro rfl
    exact ⟨0, mem_univ 0⟩
  rw [hset, sum_singleton, compl_univ, prod_empty, one_mul, card_univ, Fintype.card_fin,
    Nat.sub_self, pow_zero, one_zsmul]
  simp

private lemma sum_nonempty_powerset_neg_one_pow (m : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ (univ : Finset (Fin m)).powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (m - s.card)) =
      -((-1 : ℤ) ^ m) := by
  have hfull : ∑ s ∈ (univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ (m - s.card) = 0 := by
    have hbij : ∑ s ∈ (univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ (m - s.card) =
        ∑ t ∈ (univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ t.card := by
      refine sum_bij (fun s _ ↦ sᶜ) (fun _ _ ↦ mem_powerset.mpr (subset_univ _))
        (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
        (fun t _ ↦ ⟨tᶜ, mem_powerset.mpr (subset_univ _), compl_compl t⟩) fun s _ ↦ ?_
      rw [card_compl, Fintype.card_fin]
    have hne : (univ : Finset (Fin m)) ≠ ∅ :=
      Finset.Nonempty.ne_empty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    rw [hbij, sum_powerset_neg_one_pow_card]
    simp [hne]
  have hsplit : ∑ s ∈ (univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ (m - s.card) =
      (-1 : ℤ) ^ m +
        ∑ s ∈ (univ : Finset (Fin m)).powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (m - s.card) := by
    rw [← sum_filter_add_sum_filter_not ((univ : Finset (Fin m)).powerset) Finset.Nonempty,
      add_comm]
    congr 1
    have hemp : (univ : Finset (Fin m)).powerset.filter (fun s ↦ ¬ s.Nonempty) = {∅} := by
      ext s
      simp [not_nonempty_iff_eq_empty]
    rw [hemp, sum_singleton]
    simp
  omega

private lemma compl_map_succ {n : ℕ} (s : Finset (Fin (n + 1))) :
    (s.map ⟨Fin.succ, Fin.succ_injective (n + 1)⟩)ᶜ =
      insert (0 : Fin (n + 2)) (sᶜ.map ⟨Fin.succ, Fin.succ_injective (n + 1)⟩) := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [Fin.succ_ne_zero]

private lemma compl_insert_zero_map_succ {n : ℕ} (s : Finset (Fin (n + 1))) :
    (insert (0 : Fin (n + 2)) (s.map ⟨Fin.succ, Fin.succ_injective (n + 1)⟩))ᶜ =
      sᶜ.map ⟨Fin.succ, Fin.succ_injective (n + 1)⟩ := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [Fin.succ_ne_zero]

private lemma compl_singleton_zero (n : ℕ) :
    ({0} : Finset (Fin (n + 2)))ᶜ = univ.map ⟨Fin.succ, Fin.succ_injective (n + 1)⟩ := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [Fin.succ_ne_zero]

/-- Inductive recurrence relating the `(n + 1)`-variable Leibniz defect of the bilinear defect
`y ↦ f (x * y) - ι(x) f(y) - f(x) ι(y)` to the `(n + 2)`-variable Leibniz defect of `f` on
`Fin.cons x v`. -/
theorem leibnizDefect_succ_cons (n : ℕ) (f : F → K) (x : F) (v : Fin (n + 1) → F) :
    leibnizDefect n (fun y ↦ f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y) v =
      leibnizDefect (n + 1) f (Fin.cons x v) := by
  let S₀ := (univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty
  let S₁ := (univ : Finset (Fin (n + 2))).powerset.filter Finset.Nonempty
  let emb : Fin (n + 1) ↪ Fin (n + 2) := ⟨Fin.succ, Fin.succ_injective (n + 1)⟩
  let w : Fin (n + 2) → F := Fin.cons x v
  let term (t : Finset (Fin (n + 2))) : K :=
    (-1 : ℤ) ^ (n + 2 - t.card) •
      ((∏ i ∈ tᶜ, algebraMap F K (w i)) * f (∏ i ∈ t, w i))
  have hlhs : leibnizDefect n
      (fun y ↦ f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y) v =
      (∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * f (x * ∏ i ∈ s, v i))) -
      (∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * (algebraMap F K x * f (∏ i ∈ s, v i)))) -
      (∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * (f x * algebraMap F K (∏ i ∈ s, v i)))) := by
    rw [leibnizDefect_def]
    simp_rw [mul_sub, smul_sub, sum_sub_distrib]
    rfl
  -- Step 1: Partition `S₁` into `{0}`, `{T | 0 ∈ T, T ≠ {0}}`, and `{T | 0 ∉ T}`.
  have hpart1 : ∑ t ∈ S₁, term t =
      (∑ t ∈ S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t), term t) +
      (∑ t ∈ S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∉ t), term t) :=
    (sum_filter_add_sum_filter_not S₁ (fun t ↦ (0 : Fin (n + 2)) ∈ t) term).symm
  have hpart2 : ∑ t ∈ S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t), term t =
      term {0} +
      ∑ t ∈ (S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t)).filter (fun t ↦ t ≠ {0}), term t := by
    have hmem0 : ({0} : Finset (Fin (n + 2))) ∈ S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t) := by
      simp [S₁]
    rw [← sum_filter_add_sum_filter_not (S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t))
      (fun t ↦ t ≠ {0}) term, add_comm]
    congr 1
    have hsing : (S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t)).filter (fun t ↦ ¬ t ≠ {0}) =
        {{0}} := by
      ext t
      simp only [mem_filter, not_not, mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨mem_filter.mp hmem0, rfl⟩⟩
    rw [hsing, sum_singleton]
  -- Step 2: Reindex `T = insert 0 (s.map emb)` for `s ∈ S₀`.
  have hpiece1 :
      ∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * f (x * ∏ i ∈ s, v i)) =
      ∑ t ∈ (S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∈ t)).filter (fun t ↦ t ≠ {0}), term t := by
    refine sum_bij (fun s _ ↦ insert 0 (s.map emb)) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
      (fun t ht ↦ ?_) (fun s _ ↦ ?_)
    · simp only [mem_filter, mem_powerset, subset_univ, true_and, S₁]
      refine ⟨⟨⟨0, mem_insert_self _ _⟩, mem_insert_self _ _⟩, ?_⟩
      obtain ⟨j, hj⟩ := (mem_filter.mp hs).2
      intro heq
      have hmem : emb j ∈ ({0} : Finset (Fin (n + 2))) := by
        rw [← heq]
        exact mem_insert_of_mem (mem_map.mpr ⟨j, hj, rfl⟩)
      exact Fin.succ_ne_zero j (mem_singleton.mp hmem)
    · ext j
      have hmem := Finset.ext_iff.mp h (emb j)
      simpa [emb, Fin.succ_ne_zero] using hmem
    · simp only [mem_filter, mem_powerset, subset_univ, true_and, S₁] at ht
      let s : Finset (Fin (n + 1)) := univ.filter fun j ↦ emb j ∈ t
      have hsne : s.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply ht.2
        ext k
        refine Fin.cases (by simp [ht.1.2]) (fun j ↦ ?_) k
        have hj : j ∉ s := by rw [hemp]; exact notMem_empty j
        simp only [s, mem_filter, mem_univ, true_and] at hj
        have hnot : j.succ ∉ t := hj
        simp [hnot, Fin.succ_ne_zero]
      refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hsne⟩, ?_⟩
      ext k
      refine Fin.cases (by simp [ht.1.2]) (fun j ↦ ?_) k
      simp [s, emb, Fin.succ_ne_zero]
    · have h0not : (0 : Fin (n + 2)) ∉ s.map emb := by simp [emb, Fin.succ_ne_zero]
      have hcard : (insert 0 (s.map emb)).card = s.card + 1 := by
        rw [card_insert_of_notMem h0not, card_map]
      have hprod_in : ∏ i ∈ insert 0 (s.map emb), w i = x * ∏ i ∈ s, v i := by
        rw [prod_insert h0not, prod_map]
        simp [w, emb]
      have hprod_out : ∏ i ∈ (insert 0 (s.map emb))ᶜ, algebraMap F K (w i) =
          ∏ i ∈ sᶜ, algebraMap F K (v i) := by
        rw [compl_insert_zero_map_succ s, prod_map]
        simp [w]
      dsimp only [term]
      rw [hcard, hprod_in, hprod_out]
      have hexp : n + 2 - (s.card + 1) = n + 1 - s.card := by omega
      rw [hexp]
  -- Step 3: Reindex `T = s.map emb` for `s ∈ S₀`.
  have hpiece2 :
      -(∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * (algebraMap F K x * f (∏ i ∈ s, v i)))) =
      ∑ t ∈ S₁.filter (fun t ↦ (0 : Fin (n + 2)) ∉ t), term t := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun s _ ↦ s.map emb) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
      (fun t ht ↦ ?_) (fun s _hs ↦ ?_)
    · simp only [mem_filter, mem_powerset, subset_univ, true_and, S₁]
      obtain ⟨j, hj⟩ := (mem_filter.mp hs).2
      exact ⟨⟨emb j, mem_map.mpr ⟨j, hj, rfl⟩⟩, by simp [emb, Fin.succ_ne_zero]⟩
    · ext j
      have hmem := Finset.ext_iff.mp h (emb j)
      simpa [emb] using hmem
    · simp only [mem_filter, mem_powerset, subset_univ, true_and, S₁] at ht
      let s : Finset (Fin (n + 1)) := univ.filter fun j ↦ emb j ∈ t
      have hsne : s.Nonempty := by
        obtain ⟨k, hk⟩ := ht.1
        refine Fin.cases (fun h0 ↦ absurd h0 ht.2) (fun j hj ↦ ?_) k hk
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hsne⟩, ?_⟩
      ext k
      refine Fin.cases (by simp [emb, ht.2, Fin.succ_ne_zero]) (fun j ↦ ?_) k
      simp [s, emb]
    · have hcard : (s.map emb).card = s.card := card_map emb
      have hle : s.card ≤ n + 1 := by simpa [Fintype.card_fin] using s.card_le_univ
      have hexp : n + 2 - s.card = (n + 1 - s.card) + 1 := by omega
      have hprod_in : ∏ i ∈ s.map emb, w i = ∏ i ∈ s, v i := by
        rw [prod_map]
        simp [w, emb]
      have h0not : (0 : Fin (n + 2)) ∉ sᶜ.map emb := by simp [emb, Fin.succ_ne_zero]
      have hprod_out : ∏ i ∈ (s.map emb)ᶜ, algebraMap F K (w i) =
          algebraMap F K x * ∏ i ∈ sᶜ, algebraMap F K (v i) := by
        rw [compl_map_succ s, prod_insert h0not, prod_map]
        simp [w, emb]
      dsimp only [term]
      rw [hcard, hexp, pow_succ, mul_neg_one, neg_zsmul, hprod_in, hprod_out]
      congr 1
      ring
  -- Step 4: Collapse the `T = {0}` signed sum via `sum_nonempty_powerset_neg_one_pow`.
  have hpiece3 :
      -(∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
        ((∏ i ∈ sᶜ, algebraMap F K (v i)) * (f x * algebraMap F K (∏ i ∈ s, v i)))) =
      term {0} := by
    have hconst : ∀ s ∈ S₀,
        (∏ i ∈ sᶜ, algebraMap F K (v i)) * (f x * algebraMap F K (∏ i ∈ s, v i)) =
          (∏ i : Fin (n + 1), algebraMap F K (v i)) * f x := by
      intro s _
      rw [map_prod]
      have hmul : (∏ i ∈ sᶜ, algebraMap F K (v i)) * (f x * ∏ i ∈ s, algebraMap F K (v i)) =
          ((∏ i ∈ sᶜ, algebraMap F K (v i)) * ∏ i ∈ s, algebraMap F K (v i)) * f x := by ring
      rw [hmul, prod_compl_mul_prod]
    calc
      -(∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
          ((∏ i ∈ sᶜ, algebraMap F K (v i)) * (f x * algebraMap F K (∏ i ∈ s, v i))))
        = -(∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card) •
            ((∏ i : Fin (n + 1), algebraMap F K (v i)) * f x)) := by
            congr 1
            exact sum_congr rfl fun s hs ↦ by rw [hconst s hs]
      _ = -((∑ s ∈ S₀, (-1 : ℤ) ^ (n + 1 - s.card)) •
            ((∏ i : Fin (n + 1), algebraMap F K (v i)) * f x)) := by
            rw [← sum_smul]
      _ = (-1 : ℤ) ^ (n + 1) • ((∏ i : Fin (n + 1), algebraMap F K (v i)) * f x) := by
            rw [sum_nonempty_powerset_neg_one_pow (n + 1) (Nat.succ_pos n), neg_zsmul, neg_neg]
      _ = term {0} := by
            dsimp only [term]
            have hcard : ({0} : Finset (Fin (n + 2))).card = 1 := card_singleton 0
            have hprod_out : ∏ i ∈ ({0} : Finset (Fin (n + 2)))ᶜ,
                algebraMap F K (w i) =
                ∏ i : Fin (n + 1), algebraMap F K (v i) := by
              rw [compl_singleton_zero n, prod_map]
              simp [w]
            rw [hcard, hprod_out, prod_singleton]
            simp [w]
  rw [hlhs, leibnizDefect_def]
  change _ = ∑ t ∈ S₁, term t
  rw [hpart1, hpart2, ← hpiece1, ← hpiece2, ← hpiece3]
  abel

/-- An additive map `f : F → K` is a derivation of order `n` iff its `(n + 1)`-variable Leibniz
defect vanishes identically. -/
theorem isDerivationOfOrder_iff_leibnizDefect_eq_zero {n : ℕ} {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) :
    IsDerivationOfOrder n f ↔ ∀ v : Fin (n + 1) → F, leibnizDefect n f v = 0 := by
  induction n generalizing f with
  | zero =>
    rw [isDerivationOfOrder_zero_iff]
    constructor
    · intro h v; rw [leibnizDefect_zero]; exact h (v 0)
    · intro h x; simpa [leibnizDefect_zero] using h (fun _ ↦ x)
  | succ n ih =>
    let B : F → F → K := fun x y ↦ f (x * y) - algebraMap F K x * f y - f x * algebraMap F K y
    have hB_add : ∀ x y z : F, B x (y + z) = B x y + B x z := by
      intro x y z; dsimp only [B]
      rw [mul_add, hf, hf, map_add]; ring
    have hB_symm : ∀ x y : F, B x y = B y x := by
      intro x y; dsimp only [B]; rw [mul_comm x y]; ring
    rw [isDerivationOfOrder_succ_iff]
    constructor
    · rintro ⟨_, B', hB'1, _, hB'eq⟩ w
      have hB'B : ∀ x y, B' x y = B x y := fun x y ↦ (hB'eq x y).symm
      have hcons : w = Fin.cons (w 0) (fun i ↦ w i.succ) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcons, ← leibnizDefect_succ_cons]
      have hBx : IsDerivationOfOrder n (B (w 0)) := by
        have hfun : B (w 0) = B' (w 0) := funext fun y ↦ (hB'B (w 0) y).symm
        rw [hfun]; exact hB'1 (w 0)
      exact (ih (hB_add (w 0))).mp hBx (fun i ↦ w i.succ)
    · intro hvan
      refine ⟨hf, B, fun x ↦ ?_, fun y ↦ ?_, fun _ _ ↦ rfl⟩
      · rw [ih (hB_add x)]
        intro v
        rw [leibnizDefect_succ_cons]
        exact hvan (Fin.cons x v)
      · have hfun : (fun x ↦ B x y) = B y := funext fun x ↦ hB_symm x y
        rw [hfun, ih (hB_add y)]
        intro v
        rw [leibnizDefect_succ_cons]
        exact hvan (Fin.cons y v)

private lemma prod_update_split {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (s : Finset ι) (v : ι → M) (i : ι) (hi : i ∈ s) (z : M) :
    ∏ j ∈ s, Function.update v i z j = z * ∏ j ∈ s.erase i, v j := by
  rw [Finset.prod_update_of_mem hi v z, Finset.sdiff_singleton_eq_erase]

private lemma isMultiadditive_leibnizDefect (n : ℕ) {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) :
    GroupPolynomial.IsMultiadditive (leibnizDefect n f) := by
  intro v i x y
  rw [leibnizDefect_def, leibnizDefect_def, leibnizDefect_def, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← smul_add]
  congr 1
  by_cases hi : i ∈ s
  · have hic : i ∉ sᶜ := Finset.notMem_compl.mpr hi
    have hprod_out : ∀ z : F,
        ∏ j ∈ sᶜ, algebraMap F K (Function.update v i z j) = ∏ j ∈ sᶜ, algebraMap F K (v j) := by
      intro z
      refine prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := fun hji ↦ hic (hji ▸ hj)
      rw [Function.update_of_ne hne]
    have hprod_in : ∀ z : F,
        ∏ j ∈ s, Function.update v i z j = z * ∏ j ∈ s.erase i, v j :=
      prod_update_split s v i hi
    rw [hprod_out (x + y), hprod_out x, hprod_out y,
      hprod_in (x + y), hprod_in x, hprod_in y, add_mul, hf, mul_add]
  · have hic : i ∈ sᶜ := mem_compl.mpr hi
    have hprod_in : ∀ z : F, ∏ j ∈ s, Function.update v i z j = ∏ j ∈ s, v j :=
      fun z ↦ Finset.prod_update_of_notMem hi v z
    have hprod_out : ∀ z : F,
        ∏ j ∈ sᶜ, algebraMap F K (Function.update v i z j) =
          algebraMap F K z * ∏ j ∈ sᶜ.erase i, algebraMap F K (v j) := by
      intro z
      have hupd : (fun j ↦ algebraMap F K (Function.update v i z j)) =
          Function.update (fun j ↦ algebraMap F K (v j)) i (algebraMap F K z) := by
        ext j
        exact Function.apply_update (fun _ ↦ algebraMap F K) v i z j
      simp_rw [hupd]
      exact prod_update_split sᶜ (fun j ↦ algebraMap F K (v j)) i hic (algebraMap F K z)
    rw [hprod_in (x + y), hprod_in x, hprod_in y,
      hprod_out (x + y), hprod_out x, hprod_out y, map_add, add_mul, add_mul]

/-- The `(n + 1)`-variable Leibniz defect of an additive map `f : F → K`, bundled as a
`ℤ`-multilinear map `F^(n + 1) → K`. -/
def leibnizDefectMultilinear (n : ℕ) {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin (n + 1) ↦ F) K :=
  (isMultiadditive_leibnizDefect n hf).toMultilinearMap

/-- Pointwise evaluation of `HigherOrderDerivation.leibnizDefectMultilinear`. -/
@[simp, grind =]
theorem leibnizDefectMultilinear_apply (n : ℕ) {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) (v : Fin (n + 1) → F) :
    leibnizDefectMultilinear n hf v = leibnizDefect n f v := by
  unfold leibnizDefectMultilinear
  exact GroupPolynomial.IsMultiadditive.toMultilinearMap_apply _ v

/-- The `(n + 1)`-variable Leibniz defect of an additive map is symmetric. -/
theorem isSymmetric_leibnizDefectMultilinear (n : ℕ) {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) :
    (leibnizDefectMultilinear n hf).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ v
  simp only [leibnizDefectMultilinear_apply, leibnizDefect_def]
  refine sum_bij (fun s _ ↦ s.map σ.toEmbedding) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun s _ ↦ ?_)
  · simp only [mem_filter, mem_powerset, subset_univ, true_and] at hs ⊢
    obtain ⟨i, hi⟩ := hs
    exact ⟨σ i, mem_map.mpr ⟨i, hi, rfl⟩⟩
  · ext i
    have hmem := Finset.ext_iff.mp h (σ i)
    simpa using hmem
  · simp only [mem_filter, mem_powerset, subset_univ, true_and] at ht
    obtain ⟨j, hj⟩ := ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_powerset, subset_univ, true_and]
      exact ⟨σ.symm j, mem_map.mpr ⟨j, hj, rfl⟩⟩
    · ext k
      simp
  · have hcard : (s.map σ.toEmbedding).card = s.card := card_map _
    have hcompl : (s.map σ.toEmbedding)ᶜ = sᶜ.map σ.toEmbedding := by
      ext k
      simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hk
        refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
        intro hmem
        exact hk ⟨σ.symm k, hmem, σ.apply_symm_apply k⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact ha (σ.injective hba ▸ hb)
    have hprod_in : ∏ i ∈ s.map σ.toEmbedding, v i = ∏ i ∈ s, (v ∘ σ) i := by
      rw [prod_map]
      rfl
    have hprod_out : ∏ i ∈ (s.map σ.toEmbedding)ᶜ, algebraMap F K (v i) =
        ∏ i ∈ sᶜ, algebraMap F K ((v ∘ σ) i) := by
      rw [hcompl, prod_map]
      rfl
    rw [hcard, hprod_in, hprod_out]

/-- Diagonal formula for the `(n + 1)`-variable Leibniz defect:
`Λ_n(f)(x, …, x) = ∑ k ∈ Icc 1 (n + 1), (-1)^(n + 1 - k) * C(n + 1, k) * ι(x)^(n + 1 - k) * f(x^k)`.
-/
theorem leibnizDefect_diag (n : ℕ) (f : F → K) (x : F) :
    leibnizDefect n f (fun _ ↦ x) =
      ∑ k ∈ Icc 1 (n + 1),
        ((-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ)) •
          (algebraMap F K x ^ (n + 1 - k) * f (x ^ k)) := by
  rw [leibnizDefect_def]
  have hfiber :
      ∑ s ∈ (univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (n + 1 - s.card) •
          ((∏ _i ∈ sᶜ, algebraMap F K x) * f (∏ _i ∈ s, x)) =
      ∑ k ∈ Icc 1 (n + 1),
        ∑ s ∈ ((univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty).filter
          (fun s ↦ s.card = k),
          (-1 : ℤ) ^ (n + 1 - s.card) •
            ((∏ _i ∈ sᶜ, algebraMap F K x) * f (∏ _i ∈ s, x)) := by
    symm
    refine sum_fiberwise_of_maps_to (g := Finset.card) (fun s hs ↦ ?_) _
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hs
    rw [mem_Icc]
    exact ⟨Finset.card_pos.mpr hs, by simpa [Fintype.card_fin] using s.card_le_univ⟩
  rw [hfiber]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkpos : 1 ≤ k := (mem_Icc.mp hk).1
  have hfilter : ((univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty).filter
      (fun s ↦ s.card = k) = powersetCard k (univ : Finset (Fin (n + 1))) := by
    ext s
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_powersetCard]
    exact ⟨fun h ↦ h.2, fun hcard ↦ ⟨Finset.card_pos.mp (hcard ▸ hkpos), hcard⟩⟩
  rw [hfilter]
  have hterm : ∀ s ∈ powersetCard k (univ : Finset (Fin (n + 1))),
      (-1 : ℤ) ^ (n + 1 - s.card) • ((∏ _i ∈ sᶜ, algebraMap F K x) * f (∏ _i ∈ s, x)) =
        (-1 : ℤ) ^ (n + 1 - k) • (algebraMap F K x ^ (n + 1 - k) * f (x ^ k)) := by
    intro s hs
    have hscard : s.card = k := (mem_powersetCard.mp hs).2
    rw [prod_const, prod_const, card_compl, Fintype.card_fin, hscard]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    ← natCast_zsmul, smul_smul, mul_comm]

/-- **Single-variable binomial characterization of derivations of order `n`**:
over a `ℚ`-module `K`, an additive map `f : F → K` is a derivation of order `n` iff
`∑ k ∈ Icc 1 (n + 1), (-1)^(n + 1 - k) * C(n + 1, k) * ι(x)^(n + 1 - k) * f(x^k) = 0` for all
`x : F`. -/
theorem isDerivationOfOrder_iff_forall_alternating_pow_eq_zero [Module ℚ K] {n : ℕ} {f : F → K}
    (hf : ∀ x y : F, f (x + y) = f x + f y) :
    IsDerivationOfOrder n f ↔
      ∀ x : F,
        ∑ k ∈ Icc 1 (n + 1),
          ((-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ)) •
            (algebraMap F K x ^ (n + 1 - k) * f (x ^ k)) = 0 := by
  rw [isDerivationOfOrder_iff_leibnizDefect_eq_zero hf]
  constructor
  · intro h x
    rw [← leibnizDefect_diag n f x]
    exact h (fun _ ↦ x)
  · intro hdiag
    have h0 : leibnizDefectMultilinear n hf = 0 := by
      refine (isSymmetric_leibnizDefectMultilinear n hf).eq_of_evalDiag_eq
        MultilinearMap.IsSymmetric.zero ?_
      ext x
      simp only [MultilinearMap.evalDiag_apply, leibnizDefectMultilinear_apply,
        leibnizDefect_diag]
      exact hdiag x
    intro v
    simpa [leibnizDefectMultilinear_apply] using DFunLike.congr_fun h0 v

end LeibnizDefect

section PolynomialCriterion

variable {F K : Type*} [CommRing F] [Field K] [CharZero K] [Algebra F K]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R m) f s

private lemma coeff_one_add_C_mul_X_pow {R : Type*} [CommSemiring R] (a k : ℕ) (t : R) :
    ((1 + C t * X : R[X]) ^ a).coeff k = (a.choose k : R) * t ^ k := by
  rw [add_comm, add_pow, coeff_finset_sum]
  have hterm : ∀ b : ℕ, ((C t * X) ^ b * 1 ^ (a - b) * (a.choose b : R[X])).coeff k =
      if b = k then (a.choose k : R) * t ^ k else 0 := by
    intro b
    rw [one_pow, mul_one, mul_pow, ← map_pow, mul_right_comm, ← map_natCast C, ← map_mul,
      coeff_C_mul_X_pow]
    by_cases h : b = k
    · subst h
      simp [mul_comm]
    · simp [h, Ne.symm h]
  simp_rw [hterm, sum_ite_eq', mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦ hk (Nat.lt_succ_of_le h)),
      Nat.cast_zero, zero_mul]

omit [CharZero K] in
private lemma coeff_X_sub_one_pow (j s : ℕ) :
    ((X - 1 : K[X]) ^ j).coeff s = (j.choose s : K) * (-1 : K) ^ (j - s) := by
  rw [sub_eq_add_neg, ← map_one C, ← map_neg C, coeff_X_add_C_pow, mul_comm]

private lemma choose_mul_choose_eq_sum_taylor {N m r s : ℕ} (hr : r ≤ N) (hs : s ≤ m) :
    (((N - r).choose (m - s) * r.choose s : ℕ) : K) =
      ∑ j ∈ Icc s m,
        ((r.choose j * (N - j).choose (m - j) * j.choose s : ℕ) : K) * (-1 : K) ^ (j - s) := by
  -- Compare `[u^m] ((1 + u)^(N - r) * (1 + t * u)^r)` in `(K[X])[X]`.
  let t : K[X] := X
  let P₁ : (K[X])[X] := (1 + X) ^ (N - r) * (1 + C t * X) ^ r
  have h1 : P₁ = ∑ j ∈ range (r + 1),
      (C ((r.choose j : K[X]) * (t - 1) ^ j) * X ^ j) * (1 + X) ^ (N - j) := by
    have hsplit : (1 + C t * X : (K[X])[X]) = C (t - 1) * X + (1 + X) := by
      rw [map_sub, map_one]
      ring
    dsimp only [P₁]
    rw [hsplit, add_pow (C (t - 1) * X) (1 + X) r, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hexp : N - r + (r - j) = N - j := by omega
    rw [mul_pow, ← map_pow]
    calc
      (1 + X) ^ (N - r) * (C ((t - 1) ^ j) * X ^ j * (1 + X) ^ (r - j) * (r.choose j : (K[X])[X]))
        = (C ((r.choose j : K[X]) * (t - 1) ^ j) * X ^ j) *
            ((1 + X) ^ (N - r) * (1 + X) ^ (r - j)) := by
            rw [map_mul, map_natCast]
            ring
      _ = (C ((r.choose j : K[X]) * (t - 1) ^ j) * X ^ j) * (1 + X) ^ (N - j) := by
            rw [← pow_add, hexp]
  have hlhs_m : (P₁.coeff m).coeff s = (((N - r).choose (m - s) * r.choose s : ℕ) : K) := by
    dsimp only [P₁]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      ((1 + X : (K[X])[X]) ^ (N - r)).coeff i * ((1 + C t * X : (K[X])[X]) ^ r).coeff j)]
    simp_rw [coeff_one_add_X_pow, coeff_one_add_C_mul_X_pow]
    rw [coeff_finset_sum, sum_eq_single (m - s)]
    · have hsub : m - (m - s) = s := by omega
      rw [hsub, ← mul_assoc, ← Nat.cast_mul, show t = X from rfl, coeff_natCast_mul, coeff_X_pow]
      simp
    · intro b hb hne
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have hne' : m - b ≠ s := by omega
      rw [← mul_assoc, ← Nat.cast_mul, show t = X from rfl, coeff_natCast_mul, coeff_X_pow]
      simp [hne'.symm]
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  have hrhs_m : (P₁.coeff m).coeff s =
      ∑ j ∈ Icc s m,
        ((r.choose j * (N - j).choose (m - j) * j.choose s : ℕ) : K) * (-1 : K) ^ (j - s) := by
    rw [h1, coeff_finset_sum, coeff_finset_sum]
    have hcoeff_j : ∀ j ∈ range (r + 1),
        (((C ((r.choose j : K[X]) * (t - 1) ^ j) * X ^ j) * (1 + X) ^ (N - j)).coeff m).coeff s =
        if s ≤ j ∧ j ≤ m then
          ((r.choose j * (N - j).choose (m - j) * j.choose s : ℕ) : K) * (-1 : K) ^ (j - s)
        else 0 := by
      intro j _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases hjm : j ≤ m
      · simp only [hjm, and_true, ite_true, coeff_one_add_X_pow]
        dsimp only [t]
        have hmul : ((r.choose j : K[X]) * (X - 1) ^ j * ((N - j).choose (m - j) : K[X])) =
            C (((r.choose j * (N - j).choose (m - j) : ℕ) : K)) * (X - 1) ^ j := by
          rw [Nat.cast_mul, map_mul, map_natCast, map_natCast]
          ring
        rw [hmul, coeff_C_mul, coeff_X_sub_one_pow]
        by_cases hsj : s ≤ j
        · simp only [hsj, ite_true]
          push_cast
          ring
        · have hjs : j < s := not_le.mp hsj
          simp only [hsj, ite_false, Nat.choose_eq_zero_of_lt hjs, Nat.cast_zero, zero_mul,
            mul_zero]
      · simp only [hjm, and_false, ite_false, mul_zero, coeff_zero]
    rw [sum_congr rfl hcoeff_j, ← sum_filter]
    refine sum_subset (fun j hj ↦ mem_Icc.mpr (mem_filter.mp hj).2) (fun j hj hnot ↦ ?_)
    have hgt : r < j := by
      simp only [mem_filter, mem_range, not_and] at hnot
      have hjm := mem_Icc.mp hj
      by_contra hle
      exact absurd hjm.2 (hnot (by omega) hjm.1)
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp
  rw [← hlhs_m, hrhs_m]

omit [CharZero K] in
private lemma shifted_poly_coeff_eq_sum_choose (N : ℕ) (c : ℕ → K) (j : ℕ) :
    ((∑ r ∈ range (N + 1), C (c r) * (X + 1 : K[X]) ^ r).coeff j) =
      ∑ r ∈ range (N + 1), c r * (r.choose j : K) := by
  rw [coeff_finset_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [coeff_C_mul, coeff_X_add_one_pow]

omit [CharZero K] in
private lemma monomial_power_add_multilinear (p q : ℕ) {a : F → K}
    (ha : ∀ x y : F, a (x + y) = a x + a y) :
    ∃ M : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (p + q) ↦ F) K,
      ∀ x : F, M.evalDiag x = algebraMap F K x ^ p * a (x ^ q) := by
  let raw : (Fin (p + q) → F) → K := fun v ↦
    (∏ i : Fin p, algebraMap F K (v (Fin.castAdd q i))) *
      a (∏ j : Fin q, v (Fin.natAdd p j))
  have hmulti : GroupPolynomial.IsMultiadditive raw := by
    intro v k x y
    dsimp only [raw]
    by_cases hk : k.1 < p
    · let k₀ : Fin p := ⟨k.1, hk⟩
      have hk_eq : Fin.castAdd q k₀ = k := Fin.ext rfl
      have hq : ∀ z : F, ∏ j : Fin q, Function.update v k z (Fin.natAdd p j) =
          ∏ j : Fin q, v (Fin.natAdd p j) := fun z ↦ prod_congr rfl fun j _ ↦
        Function.update_of_ne (fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega) z v
      have hp : ∀ z : F,
          ∏ i : Fin p, algebraMap F K (Function.update v k z (Fin.castAdd q i)) =
            algebraMap F K z *
              ∏ i ∈ univ.erase k₀, algebraMap F K (v (Fin.castAdd q i)) := by
        intro z
        rw [← mul_prod_erase univ _ (mem_univ k₀), hk_eq, Function.update_self]
        congr 1
        refine prod_congr rfl fun i hi ↦ ?_
        have hne : Fin.castAdd q i ≠ k := fun heq ↦
          (ne_of_mem_erase hi) (Fin.ext (by simpa [k₀] using congrArg Fin.val heq))
        rw [Function.update_of_ne hne]
      rw [hq (x + y), hq x, hq y, hp (x + y), hp x, hp y, map_add, add_mul, add_mul]
    · let k₁ : Fin q := ⟨k.1 - p, by omega⟩
      have hk_eq : Fin.natAdd p k₁ = k := Fin.ext (by dsimp [k₁]; omega)
      have hp : ∀ z : F, ∏ i : Fin p, algebraMap F K (Function.update v k z (Fin.castAdd q i)) =
          ∏ i : Fin p, algebraMap F K (v (Fin.castAdd q i)) := fun z ↦ prod_congr rfl fun i _ ↦
        by rw [Function.update_of_ne (fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega)]
      have hq : ∀ z : F, ∏ j : Fin q, Function.update v k z (Fin.natAdd p j) =
          z * ∏ j ∈ univ.erase k₁, v (Fin.natAdd p j) := by
        intro z
        rw [← mul_prod_erase univ _ (mem_univ k₁), hk_eq, Function.update_self]
        congr 1
        refine prod_congr rfl fun j hj ↦ ?_
        have hne : Fin.natAdd p j ≠ k := fun heq ↦
          (ne_of_mem_erase hj) (Fin.ext (by
            have := congrArg Fin.val heq; dsimp [k₁] at this ⊢; omega))
        rw [Function.update_of_ne hne]
      rw [hp (x + y), hp x, hp y, hq (x + y), hq x, hq y, add_mul, ha, mul_add]
  refine ⟨hmulti.toMultilinearMap, fun x ↦ ?_⟩
  simp [raw, MultilinearMap.evalDiag_apply]

/-- **Shifted-polynomial criterion for higher-order derivations**:
if `a : F → K` is additive with `a 1 = 0` and satisfies the homogeneous equation
`∑ r ∈ range (N + 1), c r * ι(x) ^ (N - r) * a (x ^ r) = 0`, and the shifted polynomial
`Q(w) = ∑ r ∈ range (N + 1), c r * (w + 1)^r ∈ K[w]` has vanishing `w^j` coefficients for
`1 ≤ j < m` and nonzero `w^m` coefficient (`1 ≤ m ≤ N`), then `a` is a derivation of order `m - 1`.
-/
theorem isDerivationOfOrder_of_poly_eq_zero {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (c : ℕ → K) {a : F → K}
    (ha : ∀ x y : F, a (x + y) = a x + a y) (ha1 : a 1 = 0)
    (heq : ∀ x : F,
      ∑ r ∈ range (N + 1), c r * algebraMap F K x ^ (N - r) * a (x ^ r) = 0)
    (hvan : ∀ j : ℕ, 1 ≤ j → j < m →
      (∑ r ∈ range (N + 1), C (c r) * (X + 1 : K[X]) ^ r).coeff j = 0)
    (hne : (∑ r ∈ range (N + 1), C (c r) * (X + 1 : K[X]) ^ r).coeff m ≠ 0) :
    IsDerivationOfOrder (m - 1) a := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  -- Step 1: Expand `heq (x + 1)` into homogeneous components of degrees `k = 0, …, N`.
  let coeff_ks (k s : ℕ) : K :=
    ∑ r ∈ range (N + 1), c r * (((N - r).choose (k - s) * r.choose s : ℕ) : K)
  have hexpand : ∀ x : F,
      ∑ k ∈ range (N + 1),
        ∑ s ∈ range (k + 1), coeff_ks k s * algebraMap F K x ^ (k - s) * a (x ^ s) = 0 := by
    intro x
    have hshift := heq (x + 1)
    have hterm : ∀ r ∈ range (N + 1),
        c r * algebraMap F K (x + 1) ^ (N - r) * a ((x + 1) ^ r) =
        ∑ k ∈ range (N + 1), ∑ s ∈ range (k + 1),
          c r * (((N - r).choose (k - s) * r.choose s : ℕ) : K) *
            algebraMap F K x ^ (k - s) * a (x ^ s) := by
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
      let ha_addHom : F →+ K := AddMonoidHom.mk' a ha
      have ha_pow : a ((x + 1) ^ r) = ∑ s ∈ range (r + 1), (r.choose s : K) * a (x ^ s) := by
        rw [add_pow]
        change ha_addHom (∑ s ∈ range (r + 1), x ^ s * 1 ^ (r - s) * r.choose s) = _
        rw [map_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [one_pow, mul_one, mul_comm (x ^ s), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
        rfl
      have halg_pow : algebraMap F K (x + 1) ^ (N - r) =
          ∑ i ∈ range (N - r + 1), ((N - r).choose i : K) * algebraMap F K x ^ i := by
        rw [map_add, map_one, add_pow]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      rw [halg_pow, ha_pow]
      -- Reindex `(i, s) ∈ range (N - r + 1) × range (r + 1)` by `k = i + s`, `s`.
      let term_is (i s : ℕ) : K :=
        c r * (((N - r).choose i * r.choose s : ℕ) : K) * algebraMap F K x ^ i * a (x ^ s)
      have h1 :
          c r * (∑ i ∈ range (N - r + 1), ((N - r).choose i : K) * algebraMap F K x ^ i) *
            (∑ s ∈ range (r + 1), (r.choose s : K) * a (x ^ s)) =
          ∑ p ∈ range (N - r + 1) ×ˢ range (r + 1), term_is p.1 p.2 := by
        rw [mul_sum (range (N - r + 1)), sum_mul]
        simp_rw [mul_sum]
        rw [sum_product]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ ?_
        dsimp only [term_is]
        push_cast
        ring
      have h2 : ∑ k ∈ range (N + 1), ∑ s ∈ range (k + 1), term_is (k - s) s =
          ∑ p ∈ (range (N + 1)).sigma (fun k ↦ range (k + 1)), term_is (p.1 - p.2) p.2 := by
        rw [sum_sigma]
      rw [h1, h2]
      refine sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2, p.2⟩) (fun p hp _ ↦ ?_)
        (fun p₁ _ _ p₂ _ _ h ↦ ?_) (fun q hq hqne ↦ ?_) (fun p _ _ ↦ ?_)
      · rw [mem_product, mem_range, mem_range] at hp
        rw [mem_sigma, mem_range, mem_range]
        dsimp only
        exact ⟨by omega, by omega⟩
      · cases p₁
        cases p₂
        have h2' : _ = _ := congrArg Sigma.snd h
        have h1' : _ = _ := congrArg Sigma.fst h
        dsimp at h1' h2'
        exact Prod.ext (by omega) h2'
      · rw [mem_sigma, mem_range, mem_range] at hq
        have hks_le : q.1 - q.2 ≤ N - r := by
          by_contra hlt
          apply hqne
          dsimp only [term_is]
          rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
          simp
        have hs_le : q.2 ≤ r := by
          by_contra hlt
          apply hqne
          dsimp only [term_is]
          rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
          simp
        refine ⟨(q.1 - q.2, q.2), mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_range.mpr (by omega)⟩, hqne, ?_⟩
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · dsimp
        rw [Nat.add_sub_cancel]
    rw [← hshift, sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    dsimp only [coeff_ks]
    rw [sum_mul, sum_mul]
  -- Step 2: Package each degree-`k` component (`1 ≤ k ≤ N`) as a `ℤ`-multilinear map.
  have hcomp : ∀ k : Fin N, ∃ M : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k.1 + 1) ↦ F) K,
      ∀ x : F, M.evalDiag x =
        ∑ s ∈ range (k.1 + 2),
          coeff_ks (k.1 + 1) s * algebraMap F K x ^ (k.1 + 1 - s) * a (x ^ s) := by
    intro k
    have hstep : ∀ s ∈ range (k.1 + 2),
        ∃ M : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k.1 + 1) ↦ F) K,
          ∀ x : F, M.evalDiag x =
            coeff_ks (k.1 + 1) s * algebraMap F K x ^ (k.1 + 1 - s) * a (x ^ s) := by
      intro s hs
      have hsk : s ≤ k.1 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hs)
      obtain ⟨M₀, hM₀⟩ := monomial_power_add_multilinear (k.1 + 1 - s) s ha
      have hlen : (k.1 + 1 - s) + s = k.1 + 1 := by omega
      refine ⟨coeff_ks (k.1 + 1) s • M₀.domDomCongr (finCongr hlen), fun x ↦ ?_⟩
      rw [MultilinearMap.evalDiag_smul, Pi.smul_apply, MultilinearMap.evalDiag_domDomCongr, hM₀,
        smul_eq_mul, mul_assoc]
    choose Mf hMf using hstep
    refine ⟨∑ s ∈ (range (k.1 + 2)).attach, Mf s.1 s.2, fun x ↦ ?_⟩
    rw [MultilinearMap.evalDiag_sum, Finset.sum_apply]
    trans ∑ s ∈ (range (k.1 + 2)).attach,
        coeff_ks (k.1 + 1) s.1 * algebraMap F K x ^ (k.1 + 1 - s.1) * a (x ^ s.1)
    · exact sum_congr rfl fun s _ ↦ hMf s.1 s.2 x
    · exact sum_attach (range (k.1 + 2)) (fun s ↦
        coeff_ks (k.1 + 1) s * algebraMap F K x ^ (k.1 + 1 - s) * a (x ^ s))
  choose M hM using hcomp
  have hsum_zero : ∀ x : F, (0 : K) + ∑ k : Fin N, (M k).evalDiag x =
      (0 : K) + ∑ k : Fin N,
        (0 : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k.1 + 1) ↦ F) K).evalDiag x := by
    intro x
    simp only [zero_add, MultilinearMap.evalDiag_zero_map, Pi.zero_apply, sum_const_zero]
    have hx := hexpand x
    rw [sum_range_succ'] at hx
    have h0 : ∑ s ∈ range 1, coeff_ks 0 s * algebraMap F K x ^ (0 - s) * a (x ^ s) = 0 := by
      simp [ha1]
    rw [h0, add_zero, ← Fin.sum_univ_eq_sum_range] at hx
    have hsum_eq : ∑ k : Fin N, (M k).evalDiag x =
        ∑ k : Fin N,
          ∑ s ∈ range (k.1 + 2),
            coeff_ks (k.1 + 1) s * algebraMap F K x ^ (k.1 + 1 - s) * a (x ^ s) :=
      sum_congr rfl fun k _ ↦ hM k x
    rw [hsum_eq]
    exact hx
  -- Step 3: Extract degree `m` (`j₀ = ⟨m - 1, _⟩ : Fin N`) and compute its coefficients.
  let j₀ : Fin N := ⟨m - 1, by omega⟩
  have hdeg_m : ∀ x : F,
      ∑ s ∈ range (m + 1), coeff_ks m s * algebraMap F K x ^ (m - s) * a (x ^ s) = 0 := by
    intro x
    have hval := congr_fun (PaperLib.GroupPolynomial.evalDiag_eq_of_sum_evalDiag_eq hsum_zero j₀) x
    rw [hM j₀ x, MultilinearMap.evalDiag_zero_map, Pi.zero_apply] at hval
    have hm2 : j₀.1 + 2 = m + 1 := by dsimp [j₀]; omega
    have hm1' : j₀.1 + 1 = m := by dsimp [j₀]; omega
    simpa only [hm2, hm1'] using hval
  let Q : K[X] := ∑ r ∈ range (N + 1), C (c r) * (X + 1 : K[X]) ^ r
  have hcoeff_formula : ∀ s ∈ Icc 1 m,
      coeff_ks m s = Q.coeff m * ((-1 : K) ^ (m - s) * (m.choose s : K)) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsm : s ≤ m := (mem_Icc.mp hs).2
    dsimp only [coeff_ks]
    have hstep1 : ∑ r ∈ range (N + 1), c r * (((N - r).choose (m - s) * r.choose s : ℕ) : K) =
        ∑ r ∈ range (N + 1), c r * ∑ j ∈ Icc s m,
          ((r.choose j * (N - j).choose (m - j) * j.choose s : ℕ) : K) * (-1 : K) ^ (j - s) := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [choose_mul_choose_eq_sum_taylor (Nat.lt_succ_iff.mp (mem_range.mp hr)) hsm]
    rw [hstep1]
    simp_rw [mul_sum]
    rw [sum_comm]
    have hinner : ∀ j ∈ Icc s m,
        ∑ r ∈ range (N + 1), c r *
          (((r.choose j * (N - j).choose (m - j) * j.choose s : ℕ) : K) * (-1 : K) ^ (j - s)) =
        Q.coeff j * (((N - j).choose (m - j) : K) * ((j.choose s : K) * (-1 : K) ^ (j - s))) := by
      intro j _
      rw [shifted_poly_coeff_eq_sum_choose N c j, sum_mul]
      refine sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring
    rw [sum_congr rfl hinner, sum_eq_single m]
    · simp only [tsub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
      ring
    · intro j hj hjm
      have hj1 : 1 ≤ j := le_trans hs1 (mem_Icc.mp hj).1
      have hjlt : j < m := lt_of_le_of_ne (mem_Icc.mp hj).2 hjm
      rw [hvan j hj1 hjlt, zero_mul]
    · intro hnot
      exact absurd (mem_Icc.mpr ⟨hsm, le_rfl⟩) hnot
  -- Step 4: Conclude via the single-variable binomial characterization.
  rw [isDerivationOfOrder_iff_forall_alternating_pow_eq_zero ha]
  intro x
  have hxm := hdeg_m x
  rw [sum_range_succ'] at hxm
  have hs0 : coeff_ks m 0 * algebraMap F K x ^ (m - 0) * a (x ^ 0) = 0 := by simp [ha1]
  rw [hs0, add_zero] at hxm
  have hshift_idx :
      ∑ s ∈ range m, coeff_ks m (s + 1) * algebraMap F K x ^ (m - (s + 1)) * a (x ^ (s + 1)) =
      ∑ k ∈ Icc 1 m, coeff_ks m k * algebraMap F K x ^ (m - k) * a (x ^ k) := by
    refine sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ mem_Icc.mpr ⟨Nat.succ_pos s, by
      have := mem_range.mp hs; omega⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun k hk ↦ ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega), by
        have := mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
  rw [hshift_idx] at hxm
  have hfact : Q.coeff m *
      ∑ k ∈ Icc 1 (m - 1 + 1),
        ((-1 : ℤ) ^ (m - 1 + 1 - k) * ((m - 1 + 1).choose k : ℤ)) •
          (algebraMap F K x ^ (m - 1 + 1 - k) * a (x ^ k)) = 0 := by
    rw [hm_eq, mul_sum, ← hxm]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff_formula k hk, zsmul_eq_mul]
    push_cast
    ring
  exact (mul_eq_zero.mp hfact).resolve_left hne

end PolynomialCriterion

section Witnesses

/-- The formal derivative `RatFunc.deriv` on `RatFunc ℚ` is a derivation of order `1`. -/
theorem isDerivationOfOrder_one_ratFuncDeriv :
    IsDerivationOfOrder 1 (RatFunc.deriv : RatFunc ℚ → RatFunc ℚ) := by
  rw [isDerivationOfOrder_one_iff]
  refine ⟨fun x y ↦ RatFunc.deriv_add x y, fun x y ↦ ?_⟩
  rw [RatFunc.deriv_mul, Algebra.algebraMap_self]
  simp only [RingHom.id_apply]
  ring

/-- The formal derivative `RatFunc.deriv` on `RatFunc ℚ` is not a derivation of order `0`. -/
theorem not_isDerivationOfOrder_zero_ratFuncDeriv :
    ¬ IsDerivationOfOrder 0 (RatFunc.deriv : RatFunc ℚ → RatFunc ℚ) := by
  intro h
  have hX := h (RatFunc.X : RatFunc ℚ)
  rw [RatFunc.deriv_X] at hX
  exact one_ne_zero hX

/-- The second formal derivative `f ↦ RatFunc.deriv (RatFunc.deriv f)` on `RatFunc ℚ` is a
derivation of order `2`. -/
theorem isDerivationOfOrder_two_ratFuncDerivSq :
    IsDerivationOfOrder 2 (fun f : RatFunc ℚ ↦ RatFunc.deriv (RatFunc.deriv f)) := by
  rw [isDerivationOfOrder_succ_iff]
  refine ⟨fun x y ↦ by rw [RatFunc.deriv_add, RatFunc.deriv_add],
    fun x y ↦ (2 : RatFunc ℚ) * RatFunc.deriv x * RatFunc.deriv y, fun x ↦ ?_, fun y ↦ ?_,
    fun x y ↦ ?_⟩
  · have h1 : IsDerivationOfOrder 1
        ((2 * RatFunc.deriv x) • (RatFunc.deriv : RatFunc ℚ → RatFunc ℚ)) :=
      isDerivationOfOrder_one_ratFuncDeriv.smul _
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using h1
  · have h1 : IsDerivationOfOrder 1
        ((2 * RatFunc.deriv y) • (RatFunc.deriv : RatFunc ℚ → RatFunc ℚ)) :=
      isDerivationOfOrder_one_ratFuncDeriv.smul _
    convert h1 using 1
    ext x
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [RatFunc.deriv_mul, RatFunc.deriv_add, RatFunc.deriv_mul, RatFunc.deriv_mul,
      Algebra.algebraMap_self]
    simp only [RingHom.id_apply]
    ring

/-- The second formal derivative on `RatFunc ℚ` is not a derivation of order `1`. -/
theorem not_isDerivationOfOrder_one_ratFuncDerivSq :
    ¬ IsDerivationOfOrder 1 (fun f : RatFunc ℚ ↦ RatFunc.deriv (RatFunc.deriv f)) := by
  rw [isDerivationOfOrder_one_iff]
  rintro ⟨_, hmul⟩
  have hX := hmul (RatFunc.X : RatFunc ℚ) (RatFunc.X : RatFunc ℚ)
  have hdX : RatFunc.deriv (RatFunc.X : RatFunc ℚ) = 1 := RatFunc.deriv_X
  have hd2X : RatFunc.deriv (RatFunc.deriv (RatFunc.X : RatFunc ℚ)) = 0 := by
    rw [hdX, RatFunc.deriv_one]
  have hd2X2 : RatFunc.deriv (RatFunc.deriv ((RatFunc.X : RatFunc ℚ) * RatFunc.X)) = 2 := by
    rw [RatFunc.deriv_mul, hdX, one_mul, mul_one, RatFunc.deriv_add, hdX]
    ring
  rw [hd2X2, hd2X, mul_zero, zero_mul, add_zero] at hX
  exact two_ne_zero hX

end Witnesses

end HigherOrderDerivation
