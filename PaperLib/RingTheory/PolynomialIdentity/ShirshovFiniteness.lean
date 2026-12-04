/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import PaperLib.Algebra.PolynomialIdentity.Multilinearization
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Shirshov's Finiteness Theorem for PI Algebras

This module proves **Shirshov's Finiteness Theorem** (1957), solving the Kurosh problem for
finitely generated associative polynomial identity (`PI`) algebras over arbitrary commutative rings.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The combinatorial core—finiteness of Shirshov `(d, m)`-irreducible words over a finite alphabet—is
proved via compactness and Birkhoff's minimal subshift theorem using the lexicographic minimum of a
minimal subshift. Algebraic finiteness then follows by well-founded length-lexicographic induction.

## Main definitions

- `IsShirshovReducible`, `HasBoundedPower`, `IsShirshovIrreducible`: Shirshov `d`-reducible words,
  bounded-length `m`-th powers, and Shirshov `(d, m)`-irreducible words over `Fin l`.

## Main results

- `exists_length_bound_shirshovIrreducible`, `finite_shirshovIrreducible`: combinatorial Shirshov
  word finiteness theorem.
- `moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words`,
  `moduleFinite_of_satisfiesPoly_int_multilinear_of_isIntegral_words`: Shirshov's finiteness
  theorem over an arbitrary commutative ring for monic multilinear `C`- and `ℤ`-identities.
- `moduleFinite_of_finiteType_of_satisfiesPoly_multilinear_of_isIntegral`,
  `moduleFinite_of_finiteType_of_satisfiesPoly_int_multilinear_of_isIntegral`,
  `moduleFinite_of_finiteType_of_isPI_of_isIntegral`: finite-type integral PI algebra corollaries,
  including the classical Kurosh problem for algebraic PI algebras over a field.

## References

- A. I. Shirshov, *On rings with identity relations*, Mat. Sb. (N.S.) 43(85) (1957), 277–283.
- L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics, vol. 84,
  Academic Press, New York, 1980, Chapter 4. DOI: `10.1016/s0079-8169(08)x6032-5`.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §13.8. DOI: `10.1090/gsm/030`.
- V. Drensky, *Free Algebras and PI-Algebras*, Springer-Verlag, Singapore, 2000, Chapter 9.
- A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs, vol. 122, Amer. Math. Soc., Providence, RI, 2005. DOI: `10.1090/surv/122`.
-/

public section

namespace PaperLib.RingTheory.PolynomialIdentity

universe u v

/-! ### 1. Shirshov Words: Definitions and Basic Closure Properties -/

section WordDefs

/-- A word `w : List (Fin l)` is **Shirshov `d`-reducible** if it factors as
`p ++ (List.ofFn u).flatten ++ q` for a tuple `u : Fin d → List (Fin l)` such that every nontrivial
permutation of the blocks `u` produces a strictly lexicographically smaller concatenation. -/
def IsShirshovReducible {l : ℕ} (d : ℕ) (w : List (Fin l)) : Prop :=
  ∃ (p q : List (Fin l)) (u : Fin d → List (Fin l)),
    w = p ++ (List.ofFn u).flatten ++ q ∧
      ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
        (List.ofFn (u ∘ σ)).flatten < (List.ofFn u).flatten

/-- A word `w : List (Fin l)` **contains a bounded-length `m`-th power** (with length bound `d`) if
it contains the `m`-fold concatenation of some nonempty word `v` of length `< d` as a contiguous
subword. -/
def HasBoundedPower {l : ℕ} (d m : ℕ) (w : List (Fin l)) : Prop :=
  ∃ p v q : List (Fin l), 1 ≤ v.length ∧ v.length < d ∧
    w = p ++ (List.replicate m v).flatten ++ q

/-- A word `w : List (Fin l)` is **Shirshov `(d, m)`-irreducible** if it is neither Shirshov
`d`-reducible nor contains a bounded-length `m`-th power with length bound `d`. -/
def IsShirshovIrreducible {l : ℕ} (d m : ℕ) (w : List (Fin l)) : Prop :=
  ¬ IsShirshovReducible d w ∧ ¬ HasBoundedPower d m w

/-- Definitional characterization of `IsShirshovReducible`. -/
theorem isShirshovReducible_iff {l : ℕ} (d : ℕ) (w : List (Fin l)) :
    IsShirshovReducible d w ↔
      ∃ (p q : List (Fin l)) (u : Fin d → List (Fin l)),
        w = p ++ (List.ofFn u).flatten ++ q ∧
          ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
            (List.ofFn (u ∘ σ)).flatten < (List.ofFn u).flatten :=
  Iff.rfl

/-- Definitional characterization of `HasBoundedPower`. -/
theorem hasBoundedPower_iff {l : ℕ} (d m : ℕ) (w : List (Fin l)) :
    HasBoundedPower d m w ↔
      ∃ p v q : List (Fin l), 1 ≤ v.length ∧ v.length < d ∧
        w = p ++ (List.replicate m v).flatten ++ q :=
  Iff.rfl

/-- Definitional characterization of `IsShirshovIrreducible`. -/
theorem isShirshovIrreducible_iff {l : ℕ} (d m : ℕ) (w : List (Fin l)) :
    IsShirshovIrreducible d m w ↔ ¬ IsShirshovReducible d w ∧ ¬ HasBoundedPower d m w :=
  Iff.rfl

/-- Every word is vacuously Shirshov `1`-reducible, since `Equiv.Perm (Fin 1)` is trivial. -/
@[simp]
theorem isShirshovReducible_one {l : ℕ} (w : List (Fin l)) : IsShirshovReducible 1 w :=
  ⟨[], [], fun _ ↦ w, by simp, fun σ hσ ↦ absurd (Subsingleton.elim σ 1) hσ⟩

/-- No word contains a bounded-length power when the length bound `d` is at most `1`. -/
@[simp]
theorem not_hasBoundedPower_of_le_one {l d m : ℕ} (hd : d ≤ 1) (w : List (Fin l)) :
    ¬ HasBoundedPower d m w := by rintro ⟨_, v, _, hv1, hvd, _⟩; omega

/-- Shirshov `d`-reducibility is preserved under prepending and appending words. -/
theorem IsShirshovReducible.infix {l d : ℕ} {w : List (Fin l)}
    (h : IsShirshovReducible d w) (a b : List (Fin l)) : IsShirshovReducible d (a ++ w ++ b) :=
  let ⟨p, q, u, hw, hperm⟩ := h; ⟨a ++ p, q ++ b, u, by simp [hw, List.append_assoc], hperm⟩

/-- Containing a bounded-length `m`-th power is preserved under prepending and appending words. -/
theorem HasBoundedPower.infix {l d m : ℕ} {w : List (Fin l)}
    (h : HasBoundedPower d m w) (a b : List (Fin l)) : HasBoundedPower d m (a ++ w ++ b) :=
  let ⟨p, v, q, hv1, hvd, hw⟩ := h; ⟨a ++ p, v, q ++ b, hv1, hvd, by simp [hw, List.append_assoc]⟩

/-- Shirshov `(d, m)`-irreducibility is inherited by contiguous subwords. -/
theorem IsShirshovIrreducible.of_infix {l d m : ℕ} {a w b : List (Fin l)}
    (h : IsShirshovIrreducible d m (a ++ w ++ b)) : IsShirshovIrreducible d m w :=
  ⟨fun hr ↦ h.1 (hr.infix a b), fun hp ↦ h.2 (hp.infix a b)⟩

end WordDefs

/-! ### 2. Combinatorial Core: Lexicographic Helpers, Primitive Rotations, and Subshifts -/

section CombinatorialCore

private lemma list_lt_of_first_diff {α : Type*} [LinearOrder α] :
    ∀ {L : ℕ} {a b : List α} (ha : L < a.length) (hb : L < b.length),
      (∀ j (hj : j < L), a[j]'(by omega) = b[j]'(by omega)) → a[L] < b[L] → a < b
  | 0, _ :: _, _ :: _, _, _, _, hlt => List.Lex.rel hlt
  | L + 1, x :: _, y :: _, ha, hb, heq, hlt => by
      have hxy : x = y := heq 0 (Nat.zero_lt_succ L); subst hxy
      exact List.Lex.cons (list_lt_of_first_diff (L := L) (by simpa using ha) (by simpa using hb)
        (fun j hj ↦ by simpa using heq (j + 1) (by omega)) (by simpa using hlt))

private lemma exists_first_diff_of_lt_of_length_eq {α : Type*} [LinearOrder α] :
    ∀ {a b : List α}, a.length = b.length → a < b →
      ∃ (L : ℕ) (ha : L < a.length) (hb : L < b.length),
        (∀ j (hj : j < L), a[j]'(by omega) = b[j]'(by omega)) ∧ a[L] < b[L]
  | [], [], _, hlt => by cases hlt
  | _ :: _, _ :: _, hlen, hlt => by
      cases hlt with
      | rel hxy => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, fun _ hj ↦ by omega, hxy⟩
      | cons htail =>
          rcases exists_first_diff_of_lt_of_length_eq (by simpa using hlen) htail with
            ⟨L, ha, hb, heq, hL⟩
          refine ⟨L + 1, by simpa using Nat.succ_lt_succ ha, by simpa using Nat.succ_lt_succ hb,
            fun j hj ↦ ?_, by simpa using hL⟩
          cases j with | zero => rfl | succ j' => simpa using heq j' (by omega)

private lemma list_append_lt_append_left {α : Type*} [LinearOrder α] (P : List α)
    {a b : List α} (h : a < b) : P ++ a < P ++ b := by
  induction P with | nil => exact h | cons _ _ ih => exact List.Lex.cons ih

private lemma list_append_lt_of_first_diff {α : Type*} [LinearOrder α]
    (P s₁ s₂ : List α) {a b : List α} {L : ℕ} (ha : L < a.length) (hb : L < b.length)
    (heq : ∀ j (hj : j < L), a[j]'(by omega) = b[j]'(by omega)) (hlt : a[L] < b[L]) :
    P ++ a ++ s₁ < P ++ b ++ s₂ := by
  rw [List.append_assoc, List.append_assoc]
  refine list_append_lt_append_left P (list_lt_of_first_diff (L := L)
    (by simp; omega) (by simp; omega) (fun j hj ↦ ?_) ?_)
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact heq j hj
  · rw [List.getElem_append_left ha, List.getElem_append_left hb]; exact hlt

private lemma list_append_lt_append_of_length_eq {α : Type*} [LinearOrder α]
    (p q : List α) {a b : List α} (hlen : a.length = b.length) (hlt : a < b) :
    p ++ a ++ q < p ++ b ++ q :=
  let ⟨_, ha, hb, heq, hL⟩ := exists_first_diff_of_lt_of_length_eq hlen hlt
  list_append_lt_of_first_diff p q q ha hb heq hL

private lemma length_flatten_ofFn_comp_perm {α : Type*} {d : ℕ}
    (u : Fin d → List α) (σ : Equiv.Perm (Fin d)) :
    (List.ofFn (u ∘ σ)).flatten.length = (List.ofFn u).flatten.length := by
  simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  exact Equiv.sum_comp σ (fun i ↦ (u i).length)

/-- Unified prefix-dominance criterion for Shirshov `d`-reducibility. -/
private lemma ofFn_flatten_lt_of_prefix_dom {l d : ℕ} {v : Fin d → List (Fin l)}
    (hdom : ∀ a b : Fin d, a < b →
      ∃ (L : ℕ) (ha : L < (v a).length) (hb : L < (v b).length),
        (∀ j (hj : j < L), (v b)[j]'(by omega) = (v a)[j]'(by omega)) ∧ (v b)[L] < (v a)[L])
    (σ : Equiv.Perm (Fin d)) (hσ : σ ≠ 1) :
    (List.ofFn (v ∘ σ)).flatten < (List.ofFn v).flatten := by
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ σ i ≠ i
  have hSne : S.Nonempty := by_contra fun hempty ↦ hσ (Equiv.ext fun i ↦ by_contra fun hi ↦
    hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  let k : Fin d := S.min' hSne
  have hk_ne : σ k ≠ k := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hk_fix : ∀ j : Fin d, j < k → σ j = j := fun j hj ↦ by_contra fun hne ↦
    not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hj
  have hk_lt : k < σ k := by
    rcases lt_trichotomy k (σ k) with h | h | h
    · exact h
    · exact absurd h.symm hk_ne
    · exact absurd (σ.injective (hk_fix (σ k) h)) hk_ne
  rcases hdom k (σ k) hk_lt with ⟨L, hka, hkb, heq, hlt⟩
  have hsplit : ∀ f : Fin d → List (Fin l),
      (List.ofFn f).flatten = ((List.ofFn f).take k.1).flatten ++ f k ++
        ((List.ofFn f).drop (k.1 + 1)).flatten := fun f ↦ by
    have h1 : List.ofFn f = (List.ofFn f).take k.1 ++ f k :: (List.ofFn f).drop (k.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop k.1 (List.ofFn f)]
      congr 1; rw [List.drop_eq_getElem_cons (by simp)]; simp
    conv_lhs => rw [h1]
    simp [List.flatten_append, List.append_assoc]
  have hpref : (List.ofFn (v ∘ σ)).take k.1 = (List.ofFn v).take k.1 := by
    apply List.ext_getElem (by simp)
    intro i hi₁ _; have hik : i < k.1 := by simpa [Nat.min_eq_left (le_of_lt k.2)] using hi₁
    simp only [List.getElem_take, List.getElem_ofFn, Function.comp_def]
    rw [hk_fix ⟨i, by omega⟩ (Fin.mk_lt_mk.mpr hik)]
  rw [hsplit (v ∘ σ), hsplit v, hpref]
  exact list_append_lt_of_first_diff _ _ _ hkb hka heq hlt

private def wordAt {l : ℕ} (x : ℕ → Fin l) (i j : ℕ) : List (Fin l) :=
  List.ofFn fun k : Fin j ↦ x (i + k.1)

private lemma wordAt_append {l : ℕ} (x : ℕ → Fin l) (i a b : ℕ) :
    wordAt x i a ++ wordAt x (i + a) b = wordAt x i (a + b) := by
  apply List.ext_getElem (by simp [wordAt])
  intro k _ _; simp only [wordAt, List.getElem_ofFn]
  by_cases hka : k < a
  · rw [List.getElem_append_left (by simp [hka])]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega

private lemma ofFn_wordAt_flatten {l : ℕ} (x : ℕ → Fin l) {s : ℕ → ℕ} (hs : Monotone s) :
    ∀ m : ℕ, (List.ofFn fun k : Fin m ↦ wordAt x (s k.1) (s (k.1 + 1) - s k.1)).flatten =
      wordAt x (s 0) (s m - s 0)
  | 0 => by simp [wordAt]
  | m + 1 => by
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ofFn_wordAt_flatten x hs m]
      have h1 : s 0 ≤ s m := hs (Nat.zero_le m)
      have h2 : s m ≤ s (m + 1) := hs (Nat.le_succ m)
      have := wordAt_append x (s 0) (s m - s 0) (s (m + 1) - s m)
      rw [Nat.add_sub_of_le h1] at this
      rw [this]; congr 1; omega

private lemma getElem_flatten_replicate {α : Type*} :
    ∀ (r : ℕ) (v : List α) (hv : 0 < v.length) (i : ℕ)
      (hi : i < (List.replicate r v).flatten.length),
      (List.replicate r v).flatten[i] = v[i % v.length]'(Nat.mod_lt i hv)
  | 0, _, _, _, hi => by simp at hi
  | r + 1, v, hv, i, hi => by
      simp only [List.replicate_succ, List.flatten_cons]
      by_cases hiv : i < v.length
      · rw [List.getElem_append_left hiv]; congr 1; exact (Nat.mod_eq_of_lt hiv).symm
      · have hle : v.length ≤ i := Nat.le_of_not_lt hiv
        have hi' : i - v.length < (List.replicate r v).flatten.length := by
          simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
            smul_eq_mul] at hi ⊢
          rw [Nat.succ_mul] at hi; omega
        rw [List.getElem_append_right hle, getElem_flatten_replicate r v hv (i - v.length) hi']
        congr 1; conv_rhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right]

private lemma flatten_replicate_mul {α : Type*} (r s : ℕ) (v : List α) :
    (List.replicate r (List.replicate s v).flatten).flatten =
      (List.replicate (r * s) v).flatten := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (r * s) s,
        List.replicate_add, List.flatten_append]

private lemma periodic_eq_mod {α : Type*} {x : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, x (n + p) = x n) : ∀ n, x n = x (n % p) := fun n ↦ by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hnp : n < p
      · rw [Nat.mod_eq_of_lt hnp]
      · have hle : p ≤ n := Nat.le_of_not_lt hnp
        calc x n = x ((n - p) + p) := by rw [Nat.sub_add_cancel hle]
          _ = x ((n - p) % p) := by rw [hper, ih (n - p) (Nat.sub_lt (by omega) hp)]
          _ = x (n % p) := by congr 1; conv_rhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right]

private def IsPrimitive {α : Type*} (u : List α) : Prop :=
  1 ≤ u.length ∧ ∀ r : ℕ, 2 ≤ r → ∀ v : List α, u ≠ (List.replicate r v).flatten

private lemma rotate_mul_eq_self {α : Type*} {u : List α} {k : ℕ}
    (hk : u.rotate k = u) : ∀ x : ℕ, u.rotate (x * k) = u
  | 0 => by simp
  | x + 1 => by rw [Nat.succ_mul, ← List.rotate_rotate, rotate_mul_eq_self hk x, hk]

/-- Step A1: All cyclic rotations of a primitive word are pairwise distinct. -/
private lemma rotate_inj_of_isPrimitive {l : ℕ} {u : List (Fin l)} (hu : IsPrimitive u) :
    Function.Injective (fun k : Fin u.length ↦ u.rotate k.1) := by
  intro a b hab; by_contra hne
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h ↦ hne (Fin.ext h.symm)))
  let p := u.length; let k := b.1 - a.1; have hk_pos : 0 < k := by omega
  have hrot_k : u.rotate k = u := by
    have h1 := congrArg (fun w ↦ w.rotate (p - a.1)) hab
    simp only [List.rotate_rotate] at h1
    rw [show a.1 + (p - a.1) = u.length by omega, show b.1 + (p - a.1) = k + u.length by omega,
      List.rotate_length, ← List.rotate_mod, Nat.add_mod_right, List.rotate_mod] at h1
    exact h1.symm
  let g := Nat.gcd k p
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p hk_pos
  have hg_lt : g < p := lt_of_le_of_lt (Nat.gcd_le_left p hk_pos) (by omega)
  have hbez := Nat.gcd_eq_gcd_ab k p
  let t : ℕ := (Nat.gcdA k p).natAbs + (Nat.gcdB k p).natAbs + 1
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hu.1
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
  have hx_nn : 0 ≤ Nat.gcdA k p + (t : ℤ) * (p : ℤ) := by
    have : ((Nat.gcdA k p).natAbs : ℤ) ≤ t := by dsimp [t]; omega
    rcases Int.natAbs_eq (Nat.gcdA k p) with h | h <;> nlinarith
  have hy_nn : 0 ≤ -Nat.gcdB k p + (t : ℤ) * (k : ℤ) := by
    have : ((Nat.gcdB k p).natAbs : ℤ) ≤ t := by dsimp [t]; omega
    rcases Int.natAbs_eq (Nat.gcdB k p) with h | h <;> nlinarith
  have hxy : g + (-Nat.gcdB k p + (t : ℤ) * (k : ℤ)).toNat * p =
      (Nat.gcdA k p + (t : ℤ) * (p : ℤ)).toNat * k := by
    zify; rw [Int.toNat_of_nonneg hx_nn, Int.toNat_of_nonneg hy_nn]; linarith
  have hrot_g : u.rotate g = u := by
    rw [← List.rotate_mod, ← Nat.add_mul_mod_self_right g _ u.length, List.rotate_mod,
      show g + (-Nat.gcdB k p + (t : ℤ) * (k : ℤ)).toNat * u.length = _ from hxy,
      rotate_mul_eq_self hrot_k]
  have hrg : (p / g) * g = p := Nat.div_mul_cancel (Nat.gcd_dvd_right k p)
  have hr2 : 2 ≤ p / g := by by_contra h; nlinarith
  let xu : ℕ → Fin l := fun n ↦ u[n % p]'(Nat.mod_lt n (by omega))
  have hxu_per : ∀ n, xu (n + g) = xu n := fun n ↦ by
    have h1 : (u.rotate g)[n % p]'(by rw [List.length_rotate]; exact Nat.mod_lt n (by omega)) =
        xu n := by simp [xu, hrot_g]
    rw [← h1, List.getElem_rotate]; simp only [xu]; congr 1; rw [Nat.mod_add_mod]
  have hv_len : (u.take g).length = g := List.length_take_of_le (le_of_lt hg_lt)
  refine hu.2 (p / g) hr2 (u.take g)
    (List.ext_getElem (by simp [hv_len, hrg, p]) fun i hi₁ hi₂ ↦ ?_)
  rw [getElem_flatten_replicate (p / g) (u.take g) (by omega) i hi₂]; simp only [List.getElem_take]
  have hmod := periodic_eq_mod hg_pos hxu_per i
  have hlt_p : i < p := hi₁; have hlt_g : i % g < p := lt_trans (Nat.mod_lt i hg_pos) hg_lt
  simp only [xu, Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_g] at hmod
  rw [hmod]; congr 1; rw [hv_len]

/-- Step A2: For a primitive word `u` of length `p ≥ d ≥ 2`, `u^{2d}` is Shirshov `d`-reducible. -/
private lemma isShirshovReducible_replicate_two_mul_of_isPrimitive {l d : ℕ}
    (hd : 2 ≤ d) {u : List (Fin l)} (hu : IsPrimitive u) (hdu : d ≤ u.length) :
    IsShirshovReducible d (List.replicate (2 * d) u).flatten := by
  let p := u.length; have hp_pos : 0 < p := by omega
  let S : Finset (List (Fin l)) := Finset.univ.image (fun k : Fin p ↦ u.rotate k.1)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (rotate_inj_of_isPrimitive hu), Finset.card_fin]
  let emb : Fin p ↪o List (Fin l) := S.orderEmbOfFin hScard
  choose t ht using fun i : Fin d ↦
    Finset.mem_image.mp (S.orderEmbOfFin_mem hScard ⟨p - 1 - i.1, by omega⟩)
  have ht_dec : ∀ a b : Fin d, a < b → u.rotate (t b).1 < u.rotate (t a).1 := fun a b hab ↦ by
    rw [(ht a).2, (ht b).2]; exact emb.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
  let x : ℕ → Fin l := fun n ↦ u[n % p]'(Nat.mod_lt n hp_pos)
  let s : ℕ → ℕ := fun k ↦ if hk : k < d then 2 * k * p + (t ⟨k, hk⟩).1 else 2 * k * p
  have hs_step : ∀ k, k < d → s k + p < s (k + 1) := fun k hk ↦ by
    simp only [s, hk, dite_true]; split_ifs <;> nlinarith [(t ⟨k, hk⟩).2]
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun k ↦ by
    by_cases hk : k < d
    · have := hs_step k hk; omega
    · simp only [s, hk, show ¬ k + 1 < d by omega, dite_false]; nlinarith
  have hW_word : (List.replicate (2 * d) u).flatten = wordAt x 0 (2 * d * p) :=
    List.ext_getElem (by simp [wordAt, p]) fun i hi₁ _ ↦ by
      rw [getElem_flatten_replicate (2 * d) u hp_pos i hi₁]; simp [wordAt, x, p]
  let v : Fin d → List (Fin l) := fun k ↦ wordAt x (s k.1) (s (k.1 + 1) - s k.1)
  have hW_eq : (List.replicate (2 * d) u).flatten =
      wordAt x 0 (s 0) ++ (List.ofFn v).flatten ++ [] := by
    rw [List.append_nil, hW_word, ofFn_wordAt_flatten x hs_mono d]
    have hsum : s 0 + (s d - s 0) = 2 * d * p := by
      rw [Nat.add_sub_of_le (hs_mono (Nat.zero_le d))]; simp [s]
    rw [← hsum]; simpa using (wordAt_append x 0 (s 0) (s d - s 0)).symm
  refine ⟨wordAt x 0 (s 0), [], v, hW_eq, ofFn_flatten_lt_of_prefix_dom fun a b hab ↦ ?_⟩
  rcases exists_first_diff_of_lt_of_length_eq (by simp) (ht_dec a b hab) with
    ⟨L, hLb, _, hLeq, hLlt⟩
  have hLp : L < p := by simpa using hLb
  have hv_get : ∀ (k : Fin d) (j : ℕ) (hj : j < p),
      (v k)[j]'(by simp only [v, wordAt, List.length_ofFn]; have := hs_step k.1 k.2; omega) =
        (u.rotate (t k).1)[j]'(by simpa using hj) := fun k j hj ↦ by
    have hsk : s k.1 = 2 * k.1 * p + (t k).1 := by simp [s, k.2]
    simp only [v, wordAt, List.getElem_ofFn, x, List.getElem_rotate]; congr 1
    rw [hsk, Nat.add_assoc, show 2 * k.1 * p = p * (2 * k.1) by ring, Nat.mul_add_mod, Nat.add_comm]
  exact ⟨L, by simp only [v, wordAt, List.length_ofFn]; have := hs_step a.1 a.2; omega,
    by simp only [v, wordAt, List.length_ofFn]; have := hs_step b.1 b.2; omega,
    fun j hj ↦ by rw [hv_get b j (by omega), hv_get a j (by omega)]; exact hLeq j hj,
    by rw [hv_get b L hLp, hv_get a L hLp]; exact hLlt⟩

/-- Step B: Every periodic infinite word has a non-irreducible finite factor. -/
private lemma not_all_irreducible_of_periodic {l d m : ℕ} (hd : 2 ≤ d)
    {x : ℕ → Fin l} {p : ℕ} (hp : 1 ≤ p) (hper : ∀ n, x (n + p) = x n) :
    ∃ j : ℕ, ¬ IsShirshovIrreducible d m (wordAt x 0 j) := by
  classical
  let w : List (Fin l) := wordAt x 0 p
  have hw_len : w.length = p := by simp [w, wordAt]
  have hex : ∃ q : ℕ, 1 ≤ q ∧ ∃ r : ℕ, ∃ u : List (Fin l),
      u.length = q ∧ w = (List.replicate r u).flatten := ⟨p, hp, 1, w, hw_len, by simp⟩
  rcases Nat.find_spec hex with ⟨hq1, r, u, hu_len, hw_eq⟩
  set q : ℕ := Nat.find hex
  have hu_prim : IsPrimitive u := ⟨by omega, fun s hs v hv ↦ by
    have hlen : q = s * v.length := by rw [← hu_len, hv]; simp
    exact Nat.find_min hex (by nlinarith : v.length < q)
      ⟨by nlinarith, r * s, v, rfl, by rw [hw_eq, hv, flatten_replicate_mul]⟩⟩
  have hqp : q ∣ p := ⟨r, by rw [← hw_len, hw_eq]; simp [hu_len, mul_comm]⟩
  have hx_mod : ∀ n : ℕ,
      x n = u[n % q]'(by rw [hu_len]; exact Nat.mod_lt n (by omega)) := fun n ↦ by
    have hlt_p : n % p < p := Nat.mod_lt n (by omega)
    rw [periodic_eq_mod (by omega : 0 < p) hper n,
      show x (n % p) = w[n % p]'(by rw [hw_len]; exact hlt_p) by simp [w, wordAt],
      show w[n % p]'(by rw [hw_len]; exact hlt_p) =
        (List.replicate r u).flatten[n % p]'(by rw [← hw_eq, hw_len]; exact hlt_p) by simp [hw_eq],
      getElem_flatten_replicate r u (by omega)]; congr 1; rw [hu_len, Nat.mod_mod_of_dvd n hqp]
  have hword_rep : ∀ c : ℕ, wordAt x 0 (c * q) = (List.replicate c u).flatten := fun c ↦
    List.ext_getElem (by simp [wordAt, hu_len]) fun i _ hi₂ ↦ by
      simp only [wordAt, List.getElem_ofFn, zero_add]
      rw [getElem_flatten_replicate c u (by omega) i hi₂, hx_mod i]; congr 1; rw [hu_len]
  by_cases hqd : q < d
  · exact ⟨m * q, fun hirr ↦ hirr.2 ⟨[], u, [], by omega, by omega, by simpa using hword_rep m⟩⟩
  · exact ⟨2 * d * q, fun hirr ↦ hirr.1 (hword_rep (2 * d) ▸
      isShirshovReducible_replicate_two_mul_of_isPrimitive hd hu_prim (by omega))⟩

/-- **Shirshov's Word Finiteness Theorem (length-bound form)**: for every finite alphabet `Fin l`,
degree `d ≥ 1`, and exponent `m : ℕ`, there exists `N` such that every word of length `≥ N` is
either Shirshov `d`-reducible or contains a bounded-length `m`-th power. -/
theorem exists_length_bound_shirshovIrreducible {l d m : ℕ} (hd : 1 ≤ d) :
    ∃ N : ℕ, ∀ w : List (Fin l), N ≤ w.length →
      IsShirshovReducible d w ∨ HasBoundedPower d m w := by
  by_cases hl : l = 0
  · subst hl
    exact ⟨1, fun w hw ↦ by cases w with | nil => simp at hw | cons a _ => exact Fin.elim0 a⟩
  by_cases hd1 : d = 1
  · subst hd1; exact ⟨0, fun w _ ↦ Or.inl (isShirshovReducible_one w)⟩
  have hd2 : 2 ≤ d := by omega
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, fun w _ ↦ Or.inr ⟨[], [⟨0, by omega⟩], w, by simp, by simpa, by simp⟩⟩
  by_contra hno; push Not at hno
  let _ : TopologicalSpace (Fin l) := ⊥; have _ : DiscreteTopology (Fin l) := ⟨rfl⟩
  let a₀ : Fin l := ⟨0, by omega⟩
  let shift : (ℕ → Fin l) → (ℕ → Fin l) := fun x n ↦ x (n + 1)
  have hshift_cont : Continuous shift := continuous_pi fun n ↦ continuous_apply (n + 1)
  have hshift_iter : ∀ (s : ℕ) (x : ℕ → Fin l) (n : ℕ), shift^[s] x n = x (s + n) := fun s ↦ by
    induction s with
    | zero => intro _ _; simp
    | succ s ih =>
        intro x n; rw [Function.iterate_succ_apply']
        change shift^[s] x (n + 1) = _; rw [ih]; congr 1; omega
  -- Step C1: Compactness produces a nonempty closed shift-invariant subshift `X`.
  let Y : ℕ → Set (ℕ → Fin l) := fun N ↦ {x | IsShirshovIrreducible d m (wordAt x 0 N)}
  have hY_closed : ∀ N, IsClosed (Y N) := fun N ↦ by
    have hpre : Y N = (fun x : ℕ → Fin l ↦ (fun k : Fin N ↦ x k.1)) ⁻¹'
        {f : Fin N → Fin l | IsShirshovIrreducible d m (List.ofFn f)} := by ext x; simp [Y, wordAt]
    rw [hpre]; exact (isClosed_discrete _).preimage (continuous_pi fun k ↦ continuous_apply k.1)
  have hY_ne : ∀ N, (Y N).Nonempty := fun N ↦ by
    rcases hno N with ⟨w, hwlen, hnr, hnp⟩
    refine ⟨fun n ↦ if h : n < w.length then w[n] else a₀, ?_⟩
    have htake : wordAt (fun n ↦ if h : n < w.length then w[n] else a₀) 0 N = w.take N :=
      List.ext_getElem (by simp [wordAt, hwlen]) fun i hi₁ _ ↦ by
        have hiN : i < N := by simpa [wordAt] using hi₁
        simp [wordAt, show i < w.length by omega]
    change IsShirshovIrreducible d m (wordAt _ 0 N); rw [htake]
    have hdecomp : [] ++ w.take N ++ w.drop N = w := by simp
    exact IsShirshovIrreducible.of_infix (hdecomp.symm ▸ (⟨hnr, hnp⟩ : IsShirshovIrreducible d m w))
  have hY_anti : Antitone Y := fun M N hMN x (hx : IsShirshovIrreducible d m (wordAt x 0 N)) ↦ by
    have hsplit : [] ++ wordAt x 0 M ++ wordAt x M (N - M) = wordAt x 0 N := by
      simpa [Nat.add_sub_of_le hMN] using wordAt_append x 0 M (N - M)
    exact IsShirshovIrreducible.of_infix (hsplit.symm ▸ hx)
  let X : Set (ℕ → Fin l) := ⋂ N, Y N
  have hX_closed : IsClosed X := isClosed_iInter hY_closed
  have hX_ne : X.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Y
    (fun N ↦ hY_anti (Nat.le_succ N)) hY_ne (hY_closed 0).isCompact hY_closed
  have hX_factor : ∀ x ∈ X, ∀ i j : ℕ, IsShirshovIrreducible d m (wordAt x i j) := fun x hx i j ↦ by
    have hmem : IsShirshovIrreducible d m (wordAt x 0 (i + j)) := Set.mem_iInter.mp hx (i + j)
    have hsplit : wordAt x 0 i ++ wordAt x i j ++ [] = wordAt x 0 (i + j) := by
      simpa using wordAt_append x 0 i j
    exact IsShirshovIrreducible.of_infix (hsplit.symm ▸ hmem)
  have hX_shift : ∀ x ∈ X, shift x ∈ X := fun x hx ↦ Set.mem_iInter.mpr fun N ↦ by
    have heq : wordAt (shift x) 0 N = wordAt x 1 N :=
      List.ext_getElem (by simp [wordAt]) fun _ _ _ ↦ by simp [wordAt, shift, Nat.add_comm]
    simpa [Y, heq] using hX_factor x hx 1 N
  -- Step C2: Zorn's Lemma produces a minimal nonempty closed shift-invariant subset `K ⊆ X`.
  let ℱ : Set (Set (ℕ → Fin l)) := {K | K ⊆ X ∧ K.Nonempty ∧ IsClosed K ∧ ∀ x ∈ K, shift x ∈ K}
  have hzorn : ∃ K ∈ ℱ, ∀ K' ∈ ℱ, K' ⊆ K → K' = K := by
    have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ s ∈ c, lb ⊆ s := by
      intro c hc hch hcne
      refine ⟨⋂₀ c, ⟨?_, ?_, isClosed_sInter fun s hs ↦ (hc hs).2.2.1,
        fun x hx s hs ↦ (hc hs).2.2.2 x (hx s hs)⟩, fun s hs ↦ Set.sInter_subset_of_mem hs⟩
      · rcases hcne with ⟨s₀, hs₀⟩; exact (Set.sInter_subset_of_mem hs₀).trans (hc hs₀).1
      · have _ : Nonempty c := hcne.to_subtype
        have hdir : Directed (· ⊇ ·) (fun s : c ↦ s.1) := fun s₁ s₂ ↦
          (hch.total s₁.2 s₂.2).elim (fun h ↦ ⟨s₁, Set.Subset.rfl, h⟩)
            (fun h ↦ ⟨s₂, h, Set.Subset.rfl⟩)
        simpa [Set.sInter_eq_iInter] using
          IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun s : c ↦ s.1) hdir
            (fun s ↦ (hc s.2).2.1) (fun s ↦ (hc s.2).2.2.1.isCompact) (fun s ↦ (hc s.2).2.2.1)
    rcases zorn_superset_nonempty ℱ hchain X ⟨Set.Subset.rfl, hX_ne, hX_closed, hX_shift⟩ with
      ⟨K, _, hKmin⟩
    exact ⟨K, hKmin.prop, fun K' hK' hsub ↦ hKmin.eq_of_le hK' hsub⟩
  rcases hzorn with ⟨K, ⟨hKX, hKne, hKcl, hKsh⟩, hKmin⟩
  have hKiter : ∀ (s : ℕ) {y : ℕ → Fin l}, y ∈ K → shift^[s] y ∈ K := fun s ↦ by
    induction s with
    | zero => intro _ hy; simpa using hy
    | succ s ih => intro _ hy; rw [Function.iterate_succ_apply']; exact hKsh _ (ih hy)
  have hKdense : ∀ y ∈ K, ∀ z ∈ K, ∀ M : ℕ, ∃ n : ℕ, ∀ t ≤ M, y (n + t) = z t := by
    intro y hy z hz M
    let O := closure (Set.range fun n : ℕ ↦ shift^[n] y)
    have hO_sub : O ⊆ K := closure_minimal (Set.range_subset_iff.mpr fun n ↦ hKiter n hy) hKcl
    have hO_eq : O = K := hKmin O ⟨hO_sub.trans hKX, ⟨y, subset_closure ⟨0, rfl⟩⟩, isClosed_closure,
      fun x hx ↦ closure_mono (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n + 1,
        Function.iterate_succ_apply' ..⟩) (image_closure_subset_closure_image hshift_cont
        ⟨x, hx, rfl⟩)⟩ hO_sub
    rcases mem_closure_iff.mp (hO_eq.symm ▸ hz)
      (⋂ t : Fin (M + 1), (fun w : ℕ → Fin l ↦ w t.1) ⁻¹' {z t.1})
      (isOpen_iInter_of_finite fun t ↦ (isOpen_discrete {z t.1}).preimage (continuous_apply t.1))
      (Set.mem_iInter.mpr fun _ ↦ rfl) with ⟨_, hwU, ⟨n, rfl⟩⟩
    exact ⟨n, fun t ht ↦ by
      simpa [hshift_iter] using Set.mem_iInter.mp hwU ⟨t, Nat.lt_succ_of_le ht⟩⟩
  -- Step D1: Construct the lexicographic minimum `x₀ ∈ K`.
  classical
  let step : {S : Set (ℕ → Fin l) // S.Nonempty ∧ IsClosed S} → ℕ →
      {S : Set (ℕ → Fin l) // S.Nonempty ∧ IsClosed S} := fun S n ↦
    let vals := Finset.univ.filter fun a : Fin l ↦ ∃ x ∈ S.1, x n = a
    have hne : vals.Nonempty :=
      let ⟨x, hx⟩ := S.2.1; ⟨x n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩⟩
    ⟨S.1 ∩ (fun x : ℕ → Fin l ↦ x n) ⁻¹' {vals.min' hne},
      (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2,
      S.2.2.inter ((isClosed_discrete _).preimage (continuous_apply n))⟩
  let seq := Nat.rec (motive := fun _ ↦ {S : Set (ℕ → Fin l) // S.Nonempty ∧ IsClosed S})
    ⟨K, hKne, hKcl⟩ (fun n prev ↦ step prev n)
  let Kseq : ℕ → Set (ℕ → Fin l) := fun n ↦ (seq n).1
  let x₀ : ℕ → Fin l := fun n ↦
    (Finset.univ.filter fun a : Fin l ↦ ∃ x ∈ Kseq n, x n = a).min'
      (let ⟨x, hx⟩ := (seq n).2.1; ⟨x n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩⟩)
  have hx₀_K : x₀ ∈ K := by
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kseq
        (fun _ _ hx ↦ hx.1) (fun n ↦ (seq n).2.1) (seq 0).2.2.isCompact
        (fun n ↦ (seq n).2.2) with ⟨z, hz⟩
    exact (funext fun n ↦ (Set.mem_iInter.mp hz (n + 1)).2 : z = x₀) ▸ Set.mem_iInter.mp hz 0
  have hx₀_lex : ∀ y ∈ K, ∀ t : ℕ, (∀ j < t, y j = x₀ j) → y t ≠ x₀ t → x₀ t < y t := by
    intro y hy t hpre hne
    have hyK : ∀ k ≤ t, y ∈ Kseq k := fun k ↦ by
      induction k with
      | zero => intro _; exact hy
      | succ k ih => intro hkt; exact ⟨ih (by omega), hpre k (by omega)⟩
    exact lt_of_le_of_ne (Finset.min'_le _ (y t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyK t le_rfl, rfl⟩)) hne.symm
  -- Step D2–D4: Aperiodicity of `x₀` yields `r_0 < ... < r_d` and a `d`-reducible factor of `x₀`.
  have hdiff_ex : ∀ s : ℕ, 1 ≤ s → ∃ t : ℕ, x₀ (s + t) ≠ x₀ t := fun s hs ↦ by
    by_contra hper; push Not at hper
    rcases not_all_irreducible_of_periodic (m := m) hd2 hs
      (fun n ↦ by rw [Nat.add_comm]; exact hper n) with ⟨j, hj⟩
    exact hj (hX_factor x₀ (hKX hx₀_K) 0 j)
  let firstDiff : (s : ℕ) → 1 ≤ s → ℕ := fun s hs ↦ Nat.find (hdiff_ex s hs)
  have hfd_eq : ∀ s (hs : 1 ≤ s) t, t < firstDiff s hs → x₀ (s + t) = x₀ t :=
    fun s hs t ht ↦ by_contra fun hne ↦ Nat.find_min (hdiff_ex s hs) ht hne
  have hfd_lt : ∀ s (hs : 1 ≤ s), x₀ (firstDiff s hs) < x₀ (s + firstDiff s hs) := fun s hs ↦ by
    simpa [hshift_iter] using hx₀_lex (shift^[s] x₀) (hKiter s hx₀_K) (firstDiff s hs)
      (fun j hj ↦ by rw [hshift_iter]; exact hfd_eq s hs j hj)
      (by rw [hshift_iter]; exact Nat.find_spec (hdiff_ex s hs))
  let nextR : {r : ℕ // 1 ≤ r} → {r : ℕ // 1 ≤ r} := fun p ↦
    let Lk := firstDiff p.1 p.2
    let n := Classical.choose (hKdense _ (hKiter (p.1 + Lk + 1) hx₀_K) x₀ hx₀_K Lk)
    ⟨p.1 + Lk + 1 + n, by omega⟩
  let rPair := Nat.rec (motive := fun _ ↦ {r : ℕ // 1 ≤ r}) ⟨1, le_rfl⟩ (fun _ prev ↦ nextR prev)
  let r : ℕ → ℕ := fun k ↦ (rPair k).1
  let L : ℕ → ℕ := fun k ↦ firstDiff (r k) (rPair k).2
  have hr_step : ∀ k, r k + L k < r (k + 1) := fun k ↦ by
    change (rPair k).1 + firstDiff (rPair k).1 (rPair k).2 < (nextR (rPair k)).1
    simp only [nextR]; omega
  have hr_match : ∀ k, ∀ t ≤ L k, x₀ (r (k + 1) + t) = x₀ t := fun k t ht ↦ by
    have h1 := Classical.choose_spec
      (hKdense _ (hKiter ((rPair k).1 + firstDiff (rPair k).1 (rPair k).2 + 1) hx₀_K)
        x₀ hx₀_K (firstDiff (rPair k).1 (rPair k).2)) t ht
    rw [hshift_iter] at h1; simpa [r, rPair, nextR, L, Nat.add_assoc] using h1
  have hL_strict : StrictMono L := strictMono_nat_of_lt_succ fun k ↦ by_contra fun hle ↦
    ne_of_lt (hfd_lt (r (k + 1)) (rPair (k + 1)).2)
      (hr_match k (L (k + 1)) (Nat.le_of_not_lt hle)).symm
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun k ↦ by have := hr_step k; omega
  let v : Fin d → List (Fin l) := fun k ↦ wordAt x₀ (r k.1) (r (k.1 + 1) - r k.1)
  refine (hX_factor x₀ (hKX hx₀_K) (r 0) (r d - r 0)).1
    ⟨[], [], v, by simpa using (ofFn_wordAt_flatten x₀ hr_mono d).symm,
      ofFn_flatten_lt_of_prefix_dom fun a b hab ↦ ?_⟩
  have hLab : L a.1 < L b.1 := hL_strict hab
  refine ⟨L a.1, by simp only [v, wordAt, List.length_ofFn]; have := hr_step a.1; omega,
    by simp only [v, wordAt, List.length_ofFn]; have := hr_step b.1; omega, fun j hj ↦ ?_, ?_⟩
  · simp only [v, wordAt, List.getElem_ofFn]
    rw [hfd_eq (r b.1) (rPair b.1).2 j (show j < L b.1 by omega),
      hfd_eq (r a.1) (rPair a.1).2 j hj]
  · simp only [v, wordAt, List.getElem_ofFn]
    rw [hfd_eq (r b.1) (rPair b.1).2 (L a.1) hLab]; exact hfd_lt (r a.1) (rPair a.1).2

private lemma finite_lists_length_lt (l N : ℕ) : {w : List (Fin l) | w.length < N}.Finite :=
  (Set.finite_iUnion fun k : Fin N ↦
    Set.finite_range (List.ofFn : (Fin k.1 → Fin l) → List (Fin l))).subset fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w.length, hw⟩, fun i ↦ w[i.1]'i.2, List.ext_getElem (by simp) (by simp)⟩

/-- **Shirshov's Word Finiteness Theorem (finiteness form)**: for every finite alphabet `Fin l`,
degree `d ≥ 1`, and exponent `m : ℕ`, the set of Shirshov `(d, m)`-irreducible words is finite. -/
theorem finite_shirshovIrreducible {l d m : ℕ} (hd : 1 ≤ d) :
    {w : List (Fin l) | IsShirshovIrreducible d m w}.Finite := by
  rcases exists_length_bound_shirshovIrreducible (l := l) (m := m) hd with ⟨N, hN⟩
  exact (finite_lists_length_lt l N).subset fun w hw ↦ by_contra fun hge ↦
    (hN w (Nat.le_of_not_lt hge)).elim hw.1 hw.2

end CombinatorialCore

/-! ### 3. Shirshov's Finiteness Theorem for Associative PI Algebras -/

section AlgebraicFiniteness

private lemma list_prod_map_flatten_ofFn {B : Type*} [Monoid B] {l d : ℕ}
    (g : Fin l → B) (u : Fin d → List (Fin l)) :
    ((List.ofFn u).flatten.map g).prod = (List.ofFn fun i : Fin d ↦ ((u i).map g).prod).prod := by
  rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn]; rfl

private lemma list_prod_map_flatten_replicate {B : Type*} [Monoid B] {l : ℕ}
    (g : Fin l → B) (t : ℕ) (v : List (Fin l)) :
    ((List.replicate t v).flatten.map g).prod = ((v.map g).prod) ^ t := by
  rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
    List.prod_replicate]

private lemma pow_eq_neg_sum_of_monic_aeval {C : Type u} {B : Type v}
    [CommRing C] [Ring B] [Algebra C B] {x : B} {p : Polynomial C}
    (hmon : p.Monic) (hzero : Polynomial.aeval x p = 0) {m : ℕ} (hdeg : p.natDegree ≤ m) :
    x ^ m = - ∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ (m - p.natDegree + i) := by
  set k := p.natDegree
  have haeval : ∑ i ∈ Finset.range (k + 1), p.coeff i • x ^ i = 0 := by
    rw [← hzero, Polynomial.aeval_eq_sum_range]
  rw [Finset.sum_range_succ, show p.coeff k = 1 from hmon.leadingCoeff, one_smul] at haeval
  calc x ^ m = x ^ (m - k) * (- ∑ i ∈ Finset.range k, p.coeff i • x ^ i) := by
        rw [← eq_neg_of_add_eq_zero_right haeval, ← pow_add, Nat.sub_add_cancel hdeg]
    _ = - ∑ i ∈ Finset.range k, p.coeff i • x ^ (m - k + i) := by
        rw [mul_neg, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, ← pow_add]

private lemma multilinear_eval_head_eq {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B]
    {l d : ℕ} (g : Fin l → B) {c : Equiv.Perm (Fin d) → C} (hc1 : c 1 = 1)
    (hpi : Algebra.SatisfiesPoly C B (FreeAlgebra.multilinearPoly C c))
    (u : Fin d → List (Fin l)) :
    ((List.ofFn u).flatten.map g).prod =
      - ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
        c σ • ((List.ofFn (u ∘ σ)).flatten.map g).prod := by
  have heval : ∑ σ : Equiv.Perm (Fin d),
      c σ • (List.ofFn fun i : Fin d ↦ ((u (σ i)).map g).prod).prod = 0 := by
    simpa [FreeAlgebra.lift_multilinearPoly] using hpi (fun i : Fin d ↦ ((u i).map g).prod)
  have hsum := Finset.add_sum_erase Finset.univ
    (fun σ : Equiv.Perm (Fin d) ↦ c σ • (List.ofFn fun i : Fin d ↦ ((u (σ i)).map g).prod).prod)
    (Finset.mem_univ (1 : Equiv.Perm (Fin d)))
  rw [heval, hc1, one_smul] at hsum; simp only [Equiv.Perm.one_apply] at hsum
  rw [← list_prod_map_flatten_ofFn g u] at hsum; rw [eq_neg_of_add_eq_zero_left hsum]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by
    congr 1; exact (list_prod_map_flatten_ofFn g (u ∘ σ)).symm

private lemma span_words_eq_top {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B]
    {l : ℕ} (g : Fin l → B) (hg : Algebra.adjoin C (Set.range g) = ⊤) :
    Submodule.span C (Set.range fun w : List (Fin l) ↦ (w.map g).prod) = ⊤ := by
  let W : Submodule C B := Submodule.span C (Set.range fun w : List (Fin l) ↦ (w.map g).prod)
  let Wsub : Subalgebra C B :=
    { carrier := (W : Set B), one_mem' := Submodule.subset_span ⟨[], by simp⟩
      add_mem' := W.add_mem
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction ?_ (by rw [zero_mul]; exact W.zero_mem)
          (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact W.add_mem hx hy)
          (fun r _ _ hx ↦ by rw [smul_mul_assoc]; exact W.smul_mem r hx) ha
        rintro _ ⟨w₁, rfl⟩
        refine Submodule.span_induction ?_ (by rw [mul_zero]; exact W.zero_mem)
          (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact W.add_mem hx hy)
          (fun r _ _ hx ↦ by rw [mul_smul_comm]; exact W.smul_mem r hx) hb
        rintro _ ⟨w₂, rfl⟩; exact Submodule.subset_span ⟨w₁ ++ w₂, by simp⟩
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem r (Submodule.subset_span ⟨[], by simp⟩) }
  have htop : Wsub = ⊤ := eq_top_iff.mpr (hg ▸ Algebra.adjoin_le
    (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨[i], by simp⟩))
  exact eq_top_iff.mpr fun b _ ↦ show b ∈ Wsub by rw [htop]; trivial

/-- **Shirshov's Finiteness Theorem (monic multilinear identity over a commutative ring)**:
if a `C`-algebra `B` is generated by a finite family `g : Fin l → B`, satisfies a monic homogeneous
multilinear `C`-identity of degree `d ≥ 1` (`c 1 = 1`), and every generator word of length
`1 ≤ w.length < d` is integral over `C`, then `B` is finitely generated as a `C`-module. -/
theorem moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words
    {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B]
    {l d : ℕ} (g : Fin l → B) (hg : Algebra.adjoin C (Set.range g) = ⊤)
    (hd : 1 ≤ d) (c : Equiv.Perm (Fin d) → C) (hc1 : c 1 = 1)
    (hpi : Algebra.SatisfiesPoly C B (FreeAlgebra.multilinearPoly C c))
    (hint : ∀ w : List (Fin l), 1 ≤ w.length → w.length < d → IsIntegral C (w.map g).prod) :
    Module.Finite C B := by
  classical
  let Sshort : Set (List (Fin l)) := {w : List (Fin l) | 1 ≤ w.length ∧ w.length < d}
  have hSshort_fin : Sshort.Finite := (finite_lists_length_lt l d).subset fun _ hw ↦ hw.2
  have hpoly_ex : ∀ w : List (Fin l), ∃ p : Polynomial C,
      (1 ≤ w.length ∧ w.length < d) → p.Monic ∧ Polynomial.aeval (w.map g).prod p = 0 := fun w ↦ by
    by_cases hw : 1 ≤ w.length ∧ w.length < d
    · rcases hint w hw.1 hw.2 with ⟨p, hp1, hp2⟩; exact ⟨p, fun _ ↦ ⟨hp1, hp2⟩⟩
    · exact ⟨1, fun h ↦ absurd h hw⟩
  choose poly hpoly using hpoly_ex
  let m : ℕ := hSshort_fin.toFinset.sup (fun w ↦ (poly w).natDegree) + 1
  have hdeg_le : ∀ w : List (Fin l), 1 ≤ w.length → w.length < d → (poly w).natDegree ≤ m :=
    fun w hw1 hwd ↦ le_trans (Finset.le_sup (f := fun v ↦ (poly v).natDegree)
      (hSshort_fin.mem_toFinset.mpr ⟨hw1, hwd⟩)) (Nat.le_succ _)
  let Iset : Set (List (Fin l)) := {v : List (Fin l) | IsShirshovIrreducible d m v}
  let M : Submodule C B := Submodule.span C ((fun v : List (Fin l) ↦ (v.map g).prod) '' Iset)
  have hwords : ∀ n : ℕ, ∀ w : List (Fin l), w.length = n → (w.map g).prod ∈ M := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih_len =>
        have _ : Finite {w : List (Fin l) // w.length = n} :=
          ((finite_lists_length_lt l (n + 1)).subset (t := {w : List (Fin l) | w.length = n})
            fun _ (hw : _ = n) ↦ hw ▸ Nat.lt_succ_self n).to_subtype
        intro w hw
        refine (wellFounded_lt (α := {w : List (Fin l) // w.length = n})).induction
          (C := fun w ↦ (w.1.map g).prod ∈ M) ⟨w, hw⟩ fun w ih_lex ↦ ?_
        by_cases hirr : IsShirshovIrreducible d m w.1
        · exact Submodule.subset_span ⟨w.1, hirr, rfl⟩
        · by_cases hred : IsShirshovReducible d w.1
          · rcases hred with ⟨p, q, u, hw_eq, hperm⟩
            rw [hw_eq]; simp only [List.map_append, List.prod_append,
              multilinear_eval_head_eq g hc1 hpi u, mul_neg, neg_mul,
              Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
            refine M.neg_mem (M.sum_mem fun σ hσ ↦ M.smul_mem (c σ) ?_)
            have hlen_eq := length_flatten_ofFn_comp_perm u σ
            let wσ : {w : List (Fin l) // w.length = n} :=
              ⟨p ++ (List.ofFn (u ∘ σ)).flatten ++ q, by rw [← w.2, hw_eq]; simp [hlen_eq]⟩
            simpa [wσ, List.map_append, List.prod_append, mul_assoc] using ih_lex wσ
              (Subtype.mk_lt_mk.mpr (hw_eq ▸ list_append_lt_append_of_length_eq p q hlen_eq
                (hperm σ (Finset.mem_erase.mp hσ).1)))
          · rcases (by_contra fun hnp ↦ hirr ⟨hred, hnp⟩ : HasBoundedPower d m w.1) with
              ⟨p, v, q, hv1, hvd, hw_eq⟩
            have hvp := hpoly v ⟨hv1, hvd⟩; have hdegv := hdeg_le v hv1 hvd
            rw [hw_eq]; simp only [List.map_append, List.prod_append,
              list_prod_map_flatten_replicate, pow_eq_neg_sum_of_monic_aeval hvp.1 hvp.2 hdegv,
              mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
            refine M.neg_mem (M.sum_mem fun i hi ↦ M.smul_mem ((poly v).coeff i) ?_)
            have hi_lt : i < (poly v).natDegree := Finset.mem_range.mp hi
            set wi := p ++ (List.replicate (m - (poly v).natDegree + i) v).flatten ++ q
            have hwi_lt : wi.length < n := by
              rw [← w.2, hw_eq]; simp only [wi, List.length_append, List.length_flatten,
                List.map_replicate, List.sum_replicate, smul_eq_mul]
              have := Nat.mul_lt_mul_of_pos_right
                (show m - (poly v).natDegree + i < m by omega) (by omega : 0 < v.length)
              omega
            simpa [wi, List.map_append, List.prod_append, list_prod_map_flatten_replicate,
              mul_assoc] using ih_len wi.length hwi_lt wi rfl
  have hM_top : M = ⊤ := eq_top_iff.mpr <| (span_words_eq_top g hg) ▸
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun w ↦ hwords w.length w rfl)
  rw [Module.finite_def, ← hM_top]
  exact Submodule.fg_span ((finite_shirshovIrreducible (l := l) (m := m) hd).image _)

private lemma satisfiesPoly_cast_of_int {C : Type u} {B : Type v}
    [CommRing C] [Ring B] [Algebra C B] {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hpi : Algebra.SatisfiesPoly ℤ B (FreeAlgebra.multilinearPoly ℤ c)) :
    Algebra.SatisfiesPoly C B (FreeAlgebra.multilinearPoly C fun σ ↦ (c σ : C)) := fun v ↦ by
  have h0 := hpi v
  simp only [FreeAlgebra.lift_multilinearPoly] at h0 ⊢
  simpa [Int.cast_smul_eq_zsmul] using h0

/-- **Shirshov's Finiteness Theorem (monic multilinear `ℤ`-identity form)**:
if a `C`-algebra `B` over an arbitrary commutative ring `C` is generated by `g : Fin l → B`,
satisfies a monic homogeneous multilinear integer identity of degree `d ≥ 1` (`c 1 = 1`), and
every generator word of length `1 ≤ w.length < d` is integral over `C`, then `B` is finitely
generated as a `C`-module. -/
theorem moduleFinite_of_satisfiesPoly_int_multilinear_of_isIntegral_words
    {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B]
    {l d : ℕ} (g : Fin l → B) (hg : Algebra.adjoin C (Set.range g) = ⊤)
    (hd : 1 ≤ d) (c : Equiv.Perm (Fin d) → ℤ) (hc1 : c 1 = 1)
    (hpi : Algebra.SatisfiesPoly ℤ B (FreeAlgebra.multilinearPoly ℤ c))
    (hint : ∀ w : List (Fin l), 1 ≤ w.length → w.length < d →
      IsIntegral C (w.map g).prod) :
    Module.Finite C B :=
  moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words g hg hd
    (fun σ ↦ (c σ : C)) (by simp [hc1]) (satisfiesPoly_cast_of_int hpi) hint

/-- **Shirshov's Finiteness Theorem (finite-type integral algebra with a monic `C`-identity)**:
a finite-type integral `C`-algebra satisfying a monic homogeneous multilinear `C`-identity of
degree `d ≥ 1` is a finite `C`-module. -/
theorem moduleFinite_of_finiteType_of_satisfiesPoly_multilinear_of_isIntegral
    {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B] [Algebra.FiniteType C B]
    {d : ℕ} (hd : 1 ≤ d) (c : Equiv.Perm (Fin d) → C) (hc1 : c 1 = 1)
    (hpi : Algebra.SatisfiesPoly C B (FreeAlgebra.multilinearPoly C c))
    (hint : ∀ b : B, IsIntegral C b) :
    Module.Finite C B := by
  classical
  rcases Algebra.FiniteType.out (R := C) (A := B) with ⟨s, hs⟩
  let g : Fin s.card → B := fun i ↦ (s.equivFin.symm i).1
  have hrange : Set.range g = (s : Set B) := by
    ext b; simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s.equivFin.symm i).2, fun hb ↦ ⟨s.equivFin ⟨b, hb⟩, by simp⟩⟩
  exact moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words g
    (by rw [hrange, hs]) hd c hc1 hpi (fun _ _ _ ↦ hint _)

/-- **Shirshov's Finiteness Theorem (finite-type integral algebra with a monic `ℤ`-identity)**:
a finite-type integral `C`-algebra satisfying a monic homogeneous multilinear `ℤ`-identity of
degree `d ≥ 1` is a finite `C`-module. -/
theorem moduleFinite_of_finiteType_of_satisfiesPoly_int_multilinear_of_isIntegral
    {C : Type u} {B : Type v} [CommRing C] [Ring B] [Algebra C B] [Algebra.FiniteType C B]
    {d : ℕ} (hd : 1 ≤ d) (c : Equiv.Perm (Fin d) → ℤ) (hc1 : c 1 = 1)
    (hpi : Algebra.SatisfiesPoly ℤ B (FreeAlgebra.multilinearPoly ℤ c))
    (hint : ∀ b : B, IsIntegral C b) :
    Module.Finite C B :=
  moduleFinite_of_finiteType_of_satisfiesPoly_multilinear_of_isIntegral hd
    (fun σ ↦ (c σ : C)) (by simp [hc1]) (satisfiesPoly_cast_of_int hpi) hint

/-- **Kurosh Problem for Algebraic PI Algebras over a Field**:
every finitely generated algebraic PI algebra over a field `K` is finite-dimensional over `K`. -/
theorem moduleFinite_of_finiteType_of_isPI_of_isIntegral
    {K : Type u} {B : Type v} [Field K] [Ring B] [Algebra K B]
    [Algebra.FiniteType K B] [Algebra.IsPI K B]
    (hint : ∀ b : B, IsIntegral K b) :
    Module.Finite K B := by
  by_cases hsub : Subsingleton B
  · exact Module.finite_def.mpr ⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩
  · have _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
    rcases (Algebra.isPI_iff_exists_ne_zero (K := K) (A := B)).mp inferInstance with ⟨f, hf0, hsat⟩
    rcases Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf0 le_rfl hsat with
      ⟨⟨c, hc1, hpi⟩, _, hdeg⟩
    exact moduleFinite_of_finiteType_of_satisfiesPoly_multilinear_of_isIntegral
      (hdeg inferInstance).1 c hc1 hpi hint

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate combinatorial witness: `[0, 0, 0]` over `Fin 2` has a bounded `3`-rd power with
length bound `2` and is not Shirshov `2`-reducible. -/
example : ¬ IsShirshovReducible 2 ([0, 0, 0] : List (Fin 2)) ∧
    HasBoundedPower 2 3 ([0, 0, 0] : List (Fin 2)) := by
  refine ⟨?_, ⟨[], [0], [], by simp, by decide, by simp⟩⟩
  rintro ⟨p, q, u, hw, hperm⟩
  have hzero : ∀ x ∈ (List.ofFn u).flatten, x = (0 : Fin 2) := fun x hx ↦ by
    have : x ∈ ([0, 0, 0] : List (Fin 2)) :=
      hw ▸ List.mem_append_left q (List.mem_append_right p hx)
    simpa using this
  have hswap := hperm (Equiv.swap 0 1) (by decide)
  have heq : (List.ofFn (u ∘ Equiv.swap 0 1)).flatten = (List.ofFn u).flatten :=
    List.ext_getElem (length_flatten_ofFn_comp_perm u (Equiv.swap 0 1)) fun i hi₁ hi₂ ↦ by
      have h1 : (List.ofFn (u ∘ Equiv.swap 0 1)).flatten[i] = 0 := by
        rcases List.mem_flatten.mp (List.getElem_mem hi₁) with ⟨w, hw', hxw⟩
        rcases List.mem_ofFn.mp hw' with ⟨j, rfl⟩
        exact hzero _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨_, rfl⟩, hxw⟩)
      rw [h1, hzero _ (List.getElem_mem hi₂)]
  exact lt_irrefl _ (heq ▸ hswap)

/-- Non-degenerate algebraic witness over the non-field base ring `ℤ`: `DualNumber ℤ` satisfies the
hypotheses of `moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words` with generator `ε`
and the commutator identity of degree `2`. -/
example : Module.Finite ℤ (DualNumber ℤ) := by
  let g : Fin 1 → DualNumber ℤ := fun _ ↦ DualNumber.eps
  have hg : Algebra.adjoin ℤ (Set.range g) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = algebraMap ℤ (DualNumber ℤ) x.fst +
        algebraMap ℤ (DualNumber ℤ) x.snd * DualNumber.eps := by
      apply TrivSqZeroExt.ext <;> simp
    rw [hx]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨0, rfl⟩))
  let c : Equiv.Perm (Fin 2) → ℤ := fun σ ↦ if σ = 1 then 1 else -1
  have hpi : Algebra.SatisfiesPoly ℤ (DualNumber ℤ) (FreeAlgebra.multilinearPoly ℤ c) := by
    intro v; rw [FreeAlgebra.lift_multilinearPoly]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [c, List.ofFn_succ, mul_comm]
  refine moduleFinite_of_satisfiesPoly_multilinear_of_isIntegral_words g hg (by omega) c rfl hpi ?_
  intro w hw1 hw2
  rcases List.length_eq_one_iff.mp (by omega : w.length = 1) with ⟨a, rfl⟩
  exact ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, by simp [g, sq]⟩

end AlgebraicFiniteness

end PaperLib.RingTheory.PolynomialIdentity
