module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.SignVariations
public import TauCeti.Data.List.SignVariations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Budan–Fourier Theorem

This module formalizes the generalized Budan–Fourier theorem of Coste, Lajous-Loaeza, Lombardi,
and Roy (2005) together with its classical derivative specialization and generalized-polynomial
(Descartes-type) application under standard Lean axioms.

Given an open interval `I ⊆ ℝ` and a sequence `f : ℕ → ℝ → ℝ` of strictly positive `C^∞` functions
on `I`, define the generalized differential operators `D_i(g) = (g / f_i)'` (`fDerivOp f i g`) and
iterated generalized derivatives `iterFDeriv f d k g` (`k ≤ d` yields `g_{d - k}`, and
`k = d + 1` yields `D_0(g_0)`). When `g` has `f`-degree `d` on `I` (`HasFDegree f I g d`), the
number of roots of `g` in `(a, b] ⊆ I` counted with `f`-multiplicity (`fRootCount`) satisfies

  `fRootCount f g d (Set.Ioc a b) + fDerivSignVar f g d b ≤ fDerivSignVar f g d a`

and `fDerivSignVar f g d a - fDerivSignVar f g d b - fRootCount f g d (Set.Ioc a b)` is even.

## Main declarations

* `BudanFourier.signVariations_append_singleton_of_ne_zero`,
  `BudanFourier.signVariations_parity_of_ne_zero`, `BudanFourier.signVariations_drop_le`,
  `BudanFourier.signVariations_eq_of_nonzero_same_sign`,
  `BudanFourier.signVariations_cons_sign_diff`, `BudanFourier.signVariations_parity_append`:
  reusable `List.signVariations` lemmas.
* `BudanFourier.fDerivOp`, `BudanFourier.iterFDeriv`, `BudanFourier.IsPositiveSmoothSeq`,
  `BudanFourier.HasFDegree`: generalized differential operators and `f`-degree.
* `BudanFourier.fDerivSeq`, `BudanFourier.fDerivSignVar`, `BudanFourier.fDerivDrop`,
  `BudanFourier.fMultiplicity`, `BudanFourier.fRootCount`: sign-variation sequence,
  `f`-multiplicity, and weighted root count.
* `BudanFourier.generalized_budan_fourier`: the generalized Budan–Fourier theorem.
* `BudanFourier.fDerivSeq_const_one`: specialization `f _ _ = 1` to classical iterated derivatives.
* `BudanFourier.generalized_polynomial_hasFDegree`,
  `BudanFourier.generalized_polynomial_fDerivSignVar_small`,
  `BudanFourier.generalized_polynomial_fDerivSignVar_large`: generalized polynomials on `(0, ∞)`.
-/

public section

namespace BudanFourier

open Filter Set
open scoped Topology ContDiff

/-! ### Reusable `List.signVariations` lemmas -/

section SignVariations

variable {α : Type*} [Zero α] [LinearOrder α]

/-- Appending a nonzero entry `a` to a list `l` adds `1` sign variation exactly when
`List.lastSign l` and `SignType.sign a` are opposite. -/
theorem signVariations_append_singleton_of_ne_zero (l : List α) {a : α} (_ha : a ≠ 0) :
    (l ++ [a]).signVariations =
      l.signVariations + if List.lastSign l * SignType.sign a = -1 then 1 else 0 := by
  simp [List.signVariations_append]

/-- Parity of `List.signVariations` in terms of `List.firstSign` and `List.lastSign` whenever
the list contains at least one nonzero entry. -/
theorem signVariations_mod_two_eq {l : List α} (hl : List.firstSign l ≠ 0) :
    l.signVariations % 2 = if List.firstSign l = List.lastSign l then 0 else 1 := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    by_cases ha : a = 0
    · subst a
      have hne_t : List.firstSign t ≠ 0 := by simpa using hl
      have hlast_t := (List.lastSign_eq_zero_iff_firstSign_eq_zero.not).mpr hne_t
      have hlast_0 : (0 :: t).lastSign = t.lastSign := by
        rw [List.lastSign_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_t)]
      rw [List.signVariations_zero_cons, List.firstSign_zero_cons, hlast_0]
      exact ih hne_t
    · by_cases ht : List.firstSign t = 0
      · have htv := List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp ht)
        have hlast_t := List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr ht
        have hvar : (a :: t).signVariations = 0 := by
          rw [List.signVariations_cons, ht, mul_zero, htv]; simp
        simp [hvar, List.firstSign_cons_of_ne_zero t ha, List.lastSign_cons, hlast_t]
      · have hih := ih ht
        have ha' : SignType.sign a ≠ 0 := by simpa using ha
        have hlast_t := (List.lastSign_eq_zero_iff_firstSign_eq_zero.not).mpr ht
        rw [List.signVariations_cons, List.firstSign_cons_of_ne_zero t ha,
          List.lastSign_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_t), Nat.add_mod, hih]
        revert ha' ht hlast_t
        cases SignType.sign a <;> cases List.firstSign t <;> cases List.lastSign t <;> decide

/-- For a list whose head and last entries are nonzero, the parity of `signVariations` is `0`
if the head and last have the same sign, and `1` otherwise. -/
theorem signVariations_parity_of_ne_zero {a b : α} {l : List α} (ha : a ≠ 0) (hb : b ≠ 0)
    (hhead : l.head? = some a) (hlast : l.getLast? = some b) :
    l.signVariations % 2 = if SignType.sign a = SignType.sign b then 0 else 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, l = a :: t := by
    cases l with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨xs, by rw [hhead]⟩
  have hfirst := List.firstSign_cons_of_ne_zero t ha
  have hfirst_ne : List.firstSign (a :: t) ≠ 0 := by rw [hfirst]; simpa using ha
  have hlast_eq : List.lastSign (a :: t) = SignType.sign b := by
    have hne : a :: t ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    have hm : a :: t = (a :: t).dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
    rw [hm, List.lastSign_append, List.lastSign_singleton]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by simpa using hb))
  rw [signVariations_mod_two_eq hfirst_ne, hfirst, hlast_eq]

private theorem signVariations_sublist_aux {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    l₁.firstSign ≠ 0 →
      l₁.signVariations + (if l₁.firstSign = l₂.firstSign then 0 else 1) ≤ l₂.signVariations := by
  induction h with
  | slnil => intro hl; simp at hl
  | @cons l₁ l₂ a h ih =>
    intro hl₁
    have hih := ih hl₁
    by_cases ha : a = 0
    · subst a; simpa using hih
    · rw [List.signVariations_cons, List.firstSign_cons_of_ne_zero _ ha]
      have hl₂ : List.firstSign l₂ ≠ 0 := fun h0 ↦ hl₁ (List.firstSign_eq_zero_iff.mpr
        (fun x hx ↦ List.firstSign_eq_zero_iff.mp h0 x (h.subset hx)))
      have ha' : SignType.sign a ≠ 0 := by simpa using ha
      by_cases ha2 : SignType.sign a = l₂.firstSign
      · have hmul : SignType.sign a * l₂.firstSign ≠ -1 := by
          rw [← ha2]; cases SignType.sign a <;> decide
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmul), zero_add]
        by_cases h12 : l₁.firstSign = l₂.firstSign
        · simp only [h12, ha2] at hih ⊢; exact hih
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h12)] at hih
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hp.trans ha2) h12)]; exact hih
      · have hmul : SignType.sign a * l₂.firstSign = -1 := by
          revert ha' hl₂ ha2; cases SignType.sign a <;> cases l₂.firstSign <;> decide
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmul hn)]
        by_cases h12 : l₁.firstSign = l₂.firstSign
        · simp only [h12, ↓reduceIte, add_zero] at hih
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hp.symm.trans h12) ha2)]; omega
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h12)] at hih; split_ifs <;> omega
  | @cons_cons l₁ l₂ a h ih =>
    intro hhead
    by_cases ha : a = 0
    · subst a; simpa using ih (by simpa using hhead)
    · rw [List.firstSign_cons_of_ne_zero _ ha, List.firstSign_cons_of_ne_zero _ ha]
      simp only [↓reduceIte, add_zero, List.signVariations_cons]
      by_cases hl₁ : l₁.firstSign = 0
      · rw [hl₁, mul_zero, List.signVariations_eq_zero_of_forall_eq_zero
          (List.firstSign_eq_zero_iff.mp hl₁)]; simp
      · have hih := ih hl₁
        by_cases h12 : l₁.firstSign = l₂.firstSign
        · simp only [h12, ↓reduceIte, add_zero] at hih ⊢; omega
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h12)] at hih; split_ifs <;> omega

/-- Removing entries from a list (passing to a sublist) cannot increase `List.signVariations`. -/
theorem signVariations_drop_le {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    l₁.signVariations ≤ l₂.signVariations := by
  by_cases hl₁ : l₁.firstSign = 0
  · rw [List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp hl₁)]
    exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) (signVariations_sublist_aux h hl₁)

/-- Replacing zero entries by zeros and perturbing nonzero entries while preserving their signs
leaves `List.signVariations` unchanged. -/
theorem signVariations_eq_of_nonzero_same_sign {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length)
    (hs : ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
      SignType.sign l₁[i] = SignType.sign l₂[i]) :
    l₁.signVariations = l₂.signVariations := by
  apply List.signVariations_congr
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2; simp only [List.getElem_map]; exact hs i (by simpa using h1) (by simpa using h2)

/-- Prepending an element adds `1` variation iff its sign is opposite to `List.firstSign` of the
tail. -/
theorem signVariations_cons_sign_diff (a : α) (l : List α) :
    (a :: l).signVariations =
      l.signVariations + if SignType.sign a * List.firstSign l = -1 then 1 else 0 := by
  rw [List.signVariations_cons, Nat.add_comm]

/-- Parity of `List.signVariations` for an appended list `l₁ ++ l₂`. -/
theorem signVariations_parity_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).signVariations % 2 =
      (l₁.signVariations + l₂.signVariations +
        if List.lastSign l₁ * List.firstSign l₂ = -1 then 1 else 0) % 2 := by
  rw [List.signVariations_append]; congr 1; omega

/-- The number of sign variations of a nonempty list is at most `l.length - 1`. -/
theorem signVariations_le_length_sub_one (l : List α) :
    l.signVariations ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.signVariations_cons]
    cases t with
    | nil => simp
    | cons b t' => simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢; split_ifs <;> omega

private def fillZerosRight : List SignType → List SignType
  | [] => []
  | 0 :: t => let t' := fillZerosRight t; t'.headD 0 :: t'
  | s :: t => s :: fillZerosRight t

private theorem fillZerosRight_length (l : List SignType) :
    (fillZerosRight l).length = l.length := by
  induction l with | nil => rfl | cons s t ih => cases s <;> simp [fillZerosRight, ih]

private theorem fillZerosRight_firstSign (l : List SignType) :
    (fillZerosRight l).firstSign = l.firstSign := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | zero =>
      simp only [fillZerosRight]
      cases h : fillZerosRight t with
      | nil =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero
          (by have := fillZerosRight_length t; rw [h, List.length_nil] at this; exact this.symm)
        subst ht; simp
      | cons u us =>
        rw [List.headD_cons]
        have hz : (SignType.zero :: t).firstSign = t.firstSign := List.firstSign_zero_cons t
        rw [hz, ← ih, h]
        by_cases hu : u = 0
        · subst hu; simp
        · have hf : (u :: us).firstSign = u := by
            rw [List.firstSign_cons_of_ne_zero us hu]; cases u <;> simp at hu ⊢
          rw [List.firstSign_cons_of_ne_zero _ hu, hf]; cases u <;> rfl
    | pos => simp [fillZerosRight]
    | neg => simp [fillZerosRight]

private theorem signVariations_fillZerosRight (l : List SignType) :
    (fillZerosRight l).signVariations = l.signVariations := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | zero =>
      simp only [fillZerosRight]
      cases h : fillZerosRight t with
      | nil =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero
          (by have := fillZerosRight_length t; rw [h, List.length_nil] at this; exact this.symm)
        subst ht; simp
      | cons u us =>
        simp only [List.headD_cons]
        have hz : (SignType.zero :: t).signVariations = t.signVariations :=
          List.signVariations_zero_cons t
        rw [List.signVariations_cons, hz, ← ih, h]
        by_cases hu : u = 0
        · subst hu; simp
        · have hf : (u :: us).firstSign = u := by
            rw [List.firstSign_cons_of_ne_zero us hu]; cases u <;> simp at hu ⊢
          have hmul : SignType.sign u * (u :: us).firstSign ≠ -1 := by
            rw [hf]; cases u <;> decide
          simp [hmul]
    | pos =>
      simp only [fillZerosRight]
      rw [List.signVariations_cons, List.signVariations_cons, fillZerosRight_firstSign, ih]
    | neg =>
      simp only [fillZerosRight]
      rw [List.signVariations_cons, List.signVariations_cons, fillZerosRight_firstSign, ih]

end SignVariations

/-! ### Generalized differential operators and `f`-degree -/

section Operators

/-- The `i`-th generalized differential operator `D_i(g) = (g / f_i)'`. -/
noncomputable def fDerivOp (f : ℕ → ℝ → ℝ) (i : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  deriv (fun y ↦ g y / f i y)

theorem fDerivOp_def (f : ℕ → ℝ → ℝ) (i : ℕ) (g : ℝ → ℝ) :
    fDerivOp f i g = deriv (fun y ↦ g y / f i y) := by rw [fDerivOp]

@[simp]
theorem fDerivOp_apply (f : ℕ → ℝ → ℝ) (i : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    fDerivOp f i g x = deriv (fun y ↦ g y / f i y) x := by rw [fDerivOp]

/-- Iterated generalized derivative of degree `d`: `iterFDeriv f d k g` equals `g_{d - k}` for
`k ≤ d`, and `D_0(g_0)` for `k = d + 1`. -/
noncomputable def iterFDeriv (f : ℕ → ℝ → ℝ) (d : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | k + 1, g => fDerivOp f (d - k) (iterFDeriv f d k g)

@[simp]
theorem iterFDeriv_zero (f : ℕ → ℝ → ℝ) (d : ℕ) (g : ℝ → ℝ) :
    iterFDeriv f d 0 g = g := by rw [iterFDeriv]

@[simp]
theorem iterFDeriv_succ (f : ℕ → ℝ → ℝ) (d k : ℕ) (g : ℝ → ℝ) :
    iterFDeriv f d (k + 1) g = fDerivOp f (d - k) (iterFDeriv f d k g) := by rw [iterFDeriv]

theorem iterFDeriv_succ_apply (f : ℕ → ℝ → ℝ) (d k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iterFDeriv f d (k + 1) g x = fDerivOp f (d - k) (iterFDeriv f d k g) x := by rw [iterFDeriv]

/-- A sequence `f : ℕ → ℝ → ℝ` is positive and smooth on an open interval `I ⊆ ℝ` if `I` is open,
nonempty, and preconnected, and every `f i` is `C^∞` and strictly positive on `I`. -/
structure IsPositiveSmoothSeq (f : ℕ → ℝ → ℝ) (I : Set ℝ) : Prop where
  open_I : IsOpen I
  nonempty_I : I.Nonempty
  preconnected_I : IsPreconnected I
  smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) I
  pos : ∀ i, ∀ x ∈ I, 0 < f i x

theorem IsPositiveSmoothSeq.convex_I {f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hf : IsPositiveSmoothSeq f I) : Convex ℝ I := hf.preconnected_I.convex

theorem IsPositiveSmoothSeq.ne_zero {f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hf : IsPositiveSmoothSeq f I) (i : ℕ) {x : ℝ} (hx : x ∈ I) : f i x ≠ 0 :=
  (hf.pos i x hx).ne'

/-- A function `g : ℝ → ℝ` has `f`-degree `d` on `I` if `g` is `C^∞` on `I`, `D_0(g_0) = 0` on `I`,
and `g_0` does not vanish identically on `I`. -/
def HasFDegree (f : ℕ → ℝ → ℝ) (I : Set ℝ) (g : ℝ → ℝ) (d : ℕ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) g I ∧ (∀ x ∈ I, iterFDeriv f d (d + 1) g x = 0) ∧
    (∃ x ∈ I, iterFDeriv f d d g x ≠ 0)

theorem hasFDegree_def (f : ℕ → ℝ → ℝ) (I : Set ℝ) (g : ℝ → ℝ) (d : ℕ) :
    HasFDegree f I g d = (ContDiffOn ℝ (⊤ : ℕ∞) g I ∧
      (∀ x ∈ I, iterFDeriv f d (d + 1) g x = 0) ∧ (∃ x ∈ I, iterFDeriv f d d g x ≠ 0)) := by
  rw [HasFDegree]

@[simp]
theorem hasFDegree_iff (f : ℕ → ℝ → ℝ) (I : Set ℝ) (g : ℝ → ℝ) (d : ℕ) :
    HasFDegree f I g d ↔ ContDiffOn ℝ (⊤ : ℕ∞) g I ∧
      (∀ x ∈ I, iterFDeriv f d (d + 1) g x = 0) ∧ (∃ x ∈ I, iterFDeriv f d d g x ≠ 0) := by
  rw [HasFDegree]

theorem HasFDegree.contDiffOn {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hg : HasFDegree f I g d) : ContDiffOn ℝ (⊤ : ℕ∞) g I := hg.1

theorem fDerivOp_contDiffOn {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (hf : IsPositiveSmoothSeq f I) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g I) (i : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fDerivOp f i g) I :=
  (hg.div (hf.smooth i) (fun _ hy ↦ hf.ne_zero i hy)).deriv_of_isOpen hf.open_I (by simp)

/-- Every iterated generalized derivative of a smooth function on `I` is smooth on `I`. -/
theorem iterFDeriv_contDiffOn {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (hf : IsPositiveSmoothSeq f I) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g I) (d k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterFDeriv f d k g) I := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [iterFDeriv_succ]; exact fDerivOp_contDiffOn hf ih (d - k)

/-- Shifting `iterFDeriv` by one step when `1 ≤ d` and `k ≤ d`. -/
theorem iterFDeriv_succ_eq {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d k : ℕ}
    (_h1 : 1 ≤ d) (hk : k ≤ d) :
    iterFDeriv f d (k + 1) g = iterFDeriv f (d - 1) k (fDerivOp f d g) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterFDeriv_succ, ih (Nat.le_of_succ_le hk), iterFDeriv_succ]; congr 1; omega

theorem fDerivOp_congrOn {f₁ f₂ : ℕ → ℝ → ℝ} {I : Set ℝ} {g₁ g₂ : ℝ → ℝ}
    (hI : IsOpen I) (i : ℕ) (hf : Set.EqOn (f₁ i) (f₂ i) I) (hg : Set.EqOn g₁ g₂ I) :
    Set.EqOn (fDerivOp f₁ i g₁) (fDerivOp f₂ i g₂) I := by
  intro x hx; simp only [fDerivOp_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hI.mem_nhds hx] with y hy; rw [hg hy, hf hy]

theorem iterFDeriv_congrOn {f₁ f₂ : ℕ → ℝ → ℝ} {I : Set ℝ} {g₁ g₂ : ℝ → ℝ}
    (hI : IsOpen I) (hf : ∀ i, Set.EqOn (f₁ i) (f₂ i) I) (hg : Set.EqOn g₁ g₂ I) (d k : ℕ) :
    Set.EqOn (iterFDeriv f₁ d k g₁) (iterFDeriv f₂ d k g₂) I := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    intro x hx; simp only [iterFDeriv_succ]
    exact fDerivOp_congrOn hI (d - k) (hf (d - k)) ih hx

private theorem HasFDegree.g0_div_f0_const {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    iterFDeriv f d d g x / f 0 x = iterFDeriv f d d g y / f 0 y := by
  let φ : ℝ → ℝ := fun z ↦ iterFDeriv f d d g z / f 0 z
  have hφ_diff : DifferentiableOn ℝ φ I :=
    ((iterFDeriv_contDiffOn hf hg.1 d d).div (hf.smooth 0)
      (fun _ hz ↦ hf.ne_zero 0 hz)).differentiableOn (by simp)
  have hderiv : I.EqOn (deriv φ) 0 := fun z hz ↦ by
    have hstep := hg.2.1 z hz
    rw [iterFDeriv_succ, Nat.sub_self, fDerivOp_apply] at hstep; exact hstep
  exact hf.open_I.is_const_of_deriv_eq_zero hf.preconnected_I hφ_diff hderiv hx hy

/-- If `g` has `f`-degree `d` on `I`, then `g_0 = iterFDeriv f d d g` is nowhere zero on `I`. -/
theorem HasFDegree.g0_ne_zero_on {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) :
    ∀ x ∈ I, iterFDeriv f d d g x ≠ 0 := by
  obtain ⟨x₀, hx₀, hne₀⟩ := hg.2.2
  intro x hx hzero
  have hconst := hg.g0_div_f0_const hf hx hx₀
  rw [hzero, zero_div] at hconst
  exact hne₀ ((div_eq_zero_iff.mp hconst.symm).resolve_right (hf.ne_zero 0 hx₀))

private theorem HasFDegree.g0_sign_eq {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    SignType.sign (iterFDeriv f d d g x) = SignType.sign (iterFDeriv f d d g y) := by
  have hconst := hg.g0_div_f0_const hf hx hy
  have hfx := hf.pos 0 x hx; have hfy := hf.pos 0 y hy
  have hmul : iterFDeriv f d d g x * f 0 y = iterFDeriv f d d g y * f 0 x := by
    field_simp [hfx.ne', hfy.ne'] at hconst ⊢; exact hconst
  simpa [sign_mul, sign_pos hfx, sign_pos hfy] using congrArg SignType.sign hmul

/-- Differentiating once via `fDerivOp f d` lowers the `f`-degree from `d` to `d - 1` whenever
`1 ≤ d`. -/
theorem HasFDegree.deriv_step {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) (h1 : 1 ≤ d) :
    HasFDegree f I (fDerivOp f d g) (d - 1) := by
  refine ⟨fDerivOp_contDiffOn hf hg.1 d, fun x hx ↦ ?_, ?_⟩
  · rw [show d - 1 + 1 = d from Nat.sub_add_cancel h1, ← iterFDeriv_succ_eq h1 le_rfl]
    exact hg.2.1 x hx
  · obtain ⟨x₀, hx₀, hne₀⟩ := hg.2.2
    refine ⟨x₀, hx₀, ?_⟩
    rw [← iterFDeriv_succ_eq h1 (Nat.sub_le d 1), Nat.sub_add_cancel h1]; exact hne₀

end Operators

/-! ### Sign-variation sequence, `f`-multiplicity, and weighted root count -/

section RootCount

/-- The generalized derivative sequence `[g_0(x), g_1(x), ..., g_d(x)]` at `x`. -/
noncomputable def fDerivSeq (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) : List ℝ :=
  (List.range (d + 1)).map (fun i ↦ iterFDeriv f d (d - i) g x)

theorem fDerivSeq_def (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    fDerivSeq f g d x = (List.range (d + 1)).map (fun i ↦ iterFDeriv f d (d - i) g x) := by
  rw [fDerivSeq]

@[simp]
theorem fDerivSeq_zero (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : fDerivSeq f g 0 x = [g x] := by
  simp [fDerivSeq_def]

theorem fDerivSeq_succ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) {d : ℕ} (h1 : 1 ≤ d) (x : ℝ) :
    fDerivSeq f g d x = fDerivSeq f (fDerivOp f d g) (d - 1) x ++ [g x] := by
  rw [fDerivSeq_def, fDerivSeq_def, List.range_succ, List.map_append, List.map_singleton,
    Nat.sub_self, iterFDeriv_zero]
  congr 1
  rw [Nat.sub_add_cancel h1]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have heq := congrFun (iterFDeriv_succ_eq (f := f) (g := g) h1 (by omega : d - 1 - i ≤ d)) x
  rw [show d - 1 - i + 1 = d - i by omega] at heq; exact heq

@[simp]
theorem fDerivSeq_length (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    (fDerivSeq f g d x).length = d + 1 := by simp [fDerivSeq_def]

theorem fDerivSeq_getElem (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) (i : ℕ) (hi : i < d + 1) :
    (fDerivSeq f g d x)[i]'(by simpa [fDerivSeq_length] using hi) =
      iterFDeriv f d (d - i) g x := by simp [fDerivSeq_def]

theorem fDerivSeq_head? (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    (fDerivSeq f g d x).head? = some (iterFDeriv f d d g x) := by
  rw [fDerivSeq_def, List.range_succ_eq_map, List.map_cons, List.head?_cons]; simp

theorem fDerivSeq_getLast? (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    (fDerivSeq f g d x).getLast? = some (g x) := by
  rw [fDerivSeq_def, List.range_succ, List.map_append, List.map_singleton,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp

/-- Number of sign variations of the generalized derivative sequence at `x`. -/
noncomputable def fDerivSignVar (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℕ :=
  (fDerivSeq f g d x).signVariations

theorem fDerivSignVar_def (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    fDerivSignVar f g d x = (fDerivSeq f g d x).signVariations := by rw [fDerivSignVar]

@[simp]
theorem fDerivSignVar_zero (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fDerivSignVar f g 0 x = 0 := by simp [fDerivSignVar_def]

theorem fDerivSignVar_le (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    fDerivSignVar f g d x ≤ d := by
  rw [fDerivSignVar_def]
  simpa [fDerivSeq_length] using signVariations_le_length_sub_one (fDerivSeq f g d x)

/-- Drop in sign variations from `a` to `b`. -/
noncomputable def fDerivDrop (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (a b : ℝ) : ℕ :=
  fDerivSignVar f g d a - fDerivSignVar f g d b

theorem fDerivDrop_def (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (a b : ℝ) :
    fDerivDrop f g d a b = fDerivSignVar f g d a - fDerivSignVar f g d b := by rw [fDerivDrop]

/-- The `f`-multiplicity of `g` at `a`: the least `m ≤ d` with `iterFDeriv f d m g a ≠ 0`, or
`d + 1` if all `m ≤ d` vanish at `a`. -/
noncomputable def fMultiplicity (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (a : ℝ) : ℕ := by
  classical
  exact if h : ∃ m ≤ d, iterFDeriv f d m g a ≠ 0 then Nat.find h else d + 1

theorem fMultiplicity_le (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (a : ℝ) :
    fMultiplicity f g d a ≤ d + 1 := by
  classical
  rw [fMultiplicity]; split_ifs with h
  · exact Nat.le_succ_of_le (Nat.find_spec h).1
  · exact le_rfl

theorem fMultiplicity_le_of_hasFDegree {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {a : ℝ} (ha : a ∈ I) :
    fMultiplicity f g d a ≤ d := by
  classical
  have hne : ∃ m ≤ d, iterFDeriv f d m g a ≠ 0 := ⟨d, le_rfl, hg.g0_ne_zero_on hf a ha⟩
  simp only [fMultiplicity, hne, ↓reduceDIte]
  exact Nat.find_min' hne ⟨le_rfl, hg.g0_ne_zero_on hf a ha⟩

theorem iterFDeriv_lt_fMultiplicity_eq_zero {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ} {a : ℝ}
    {k : ℕ} (hk : k < fMultiplicity f g d a) : iterFDeriv f d k g a = 0 := by
  classical
  rw [fMultiplicity] at hk; split_ifs at hk with h
  · by_contra hne
    exact Nat.find_min h hk ⟨le_trans (Nat.le_of_lt hk) (Nat.find_spec h).1, hne⟩
  · push Not at h; exact h k (Nat.lt_succ_iff.mp hk)

theorem iterFDeriv_fMultiplicity_ne_zero {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ} {a : ℝ}
    (hm : fMultiplicity f g d a ≤ d) : iterFDeriv f d (fMultiplicity f g d a) g a ≠ 0 := by
  classical
  by_cases h : ∃ m ≤ d, iterFDeriv f d m g a ≠ 0
  · simp only [fMultiplicity, h, ↓reduceDIte]; exact (Nat.find_spec h).2
  · simp only [fMultiplicity, h, ↓reduceDIte] at hm; omega

@[simp]
theorem fMultiplicity_eq_zero_iff (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (a : ℝ) :
    fMultiplicity f g d a = 0 ↔ g a ≠ 0 := by
  classical
  by_cases h : ∃ m ≤ d, iterFDeriv f d m g a ≠ 0 <;> simp only [fMultiplicity, h, ↓reduceDIte]
  · constructor
    · intro h0; have hs := (Nat.find_spec h).2; rwa [h0, iterFDeriv_zero] at hs
    · exact fun hne ↦ Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨Nat.zero_le d, hne⟩)
  · push Not at h
    exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d),
      fun hne ↦ absurd (by simpa using h 0 (Nat.zero_le d)) hne⟩

theorem fMultiplicity_pos_of_eq_zero {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ} {a : ℝ}
    (ha : g a = 0) : 1 ≤ fMultiplicity f g d a := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, fMultiplicity_eq_zero_iff]; exact not_not.mpr ha

theorem fMultiplicity_deriv_step {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ} {a : ℝ}
    (ha : g a = 0) (h1 : 1 ≤ d) :
    fMultiplicity f g d a = fMultiplicity f (fDerivOp f d g) (d - 1) a + 1 := by
  classical
  by_cases h : ∃ m ≤ d, iterFDeriv f d m g a ≠ 0 <;>
    by_cases h' : ∃ k ≤ d - 1, iterFDeriv f (d - 1) k (fDerivOp f d g) a ≠ 0
  · simp only [fMultiplicity, h, h', ↓reduceDIte]
    apply le_antisymm
    · refine Nat.find_min' h ⟨by have := (Nat.find_spec h').1; omega, ?_⟩
      rw [iterFDeriv_succ_eq h1 (by have := (Nat.find_spec h').1; omega)]
      exact (Nat.find_spec h').2
    · have hm_pos : 1 ≤ Nat.find h := by
        by_contra hlt; have hne := (Nat.find_spec h).2
        rw [show Nat.find h = 0 by omega, iterFDeriv_zero] at hne; exact hne ha
      have hne' : iterFDeriv f (d - 1) (Nat.find h - 1) (fDerivOp f d g) a ≠ 0 := by
        have hm_le := (Nat.find_spec h).1
        rw [← iterFDeriv_succ_eq h1 (by omega), Nat.sub_add_cancel hm_pos]
        exact (Nat.find_spec h).2
      have hmin := Nat.find_min' h' ⟨by have := (Nat.find_spec h).1; omega, hne'⟩; omega
  · exfalso; obtain ⟨m, hm, hne⟩ := h
    cases m with
    | zero => exact hne (by simpa using ha)
    | succ k =>
      apply h'; refine ⟨k, by omega, ?_⟩; rw [← iterFDeriv_succ_eq h1 (by omega)]; exact hne
  · exfalso; obtain ⟨k, hk, hne⟩ := h'; apply h
    refine ⟨k + 1, by omega, ?_⟩; rw [iterFDeriv_succ_eq h1 (by omega)]; exact hne
  · simp only [fMultiplicity, h, h', ↓reduceDIte]; omega

/-- Weighted root count of `g` on `S ⊆ ℝ` counted with `f`-multiplicity. -/
noncomputable def fRootCount (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (S : Set ℝ) : ℕ :=
  ∑ᶠ x ∈ {x ∈ S | g x = 0}, fMultiplicity f g d x

theorem fRootCount_def (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (d : ℕ) (S : Set ℝ) :
    fRootCount f g d S = ∑ᶠ x ∈ {x ∈ S | g x = 0}, fMultiplicity f g d x := by
  rw [fRootCount]

/-- The zero set of a function of `f`-degree `d` on any closed interval `[a, b] ⊆ I` is finite. -/
theorem finite_zeroSet_of_hasFDegree {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : {x ∈ Set.Icc a b | g x = 0}.Finite := by
  classical
  induction d generalizing g with
  | zero =>
    have hemp : {x ∈ Set.Icc a b | g x = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx; simpa using hg.g0_ne_zero_on hf x (hf.convex_I.ordConnected.out ha hb hx)
    rw [hemp]; exact Set.finite_empty
  | succ d ih =>
    let g' := fDerivOp f (d + 1) g
    have hfin' : {x ∈ Set.Icc a b | g' x = 0}.Finite := ih (hg.deriv_step hf (Nat.succ_pos d))
    by_contra hinf
    have hinf' : Set.Infinite {x ∈ Set.Icc a b | g x = 0} := hinf
    obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (hfin'.toFinset.card + 2)
    let emb : Fin (hfin'.toFinset.card + 2) ↪o ℝ := T.orderEmbOfFin hTcard
    have hemb_mem : ∀ i, emb i ∈ Set.Icc a b ∧ g (emb i) = 0 := fun i ↦
      hTsub (Finset.orderEmbOfFin_mem T hTcard i)
    have hrolle : ∀ i : Fin (hfin'.toFinset.card + 1),
        ∃ y ∈ Set.Ioo (emb i.castSucc) (emb i.succ), g' y = 0 := fun i ↦ by
      have hIcc : Set.Icc (emb i.castSucc) (emb i.succ) ⊆ I :=
        hf.convex_I.ordConnected.out (hf.convex_I.ordConnected.out ha hb (hemb_mem i.castSucc).1)
          (hf.convex_I.ordConnected.out ha hb (hemb_mem i.succ).1)
      have hφ_cont : ContinuousOn (fun x ↦ g x / f (d + 1) x)
          (Set.Icc (emb i.castSucc) (emb i.succ)) :=
        (hg.1.continuousOn.div (hf.smooth (d + 1)).continuousOn
          (fun x hx ↦ hf.ne_zero (d + 1) hx)).mono hIcc
      exact exists_deriv_eq_zero (emb.strictMono Fin.castSucc_lt_succ) hφ_cont
        (by simp [(hemb_mem i.castSucc).2, (hemb_mem i.succ).2])
    choose y hyIoo hgy using hrolle
    have hy_mem : ∀ i, y i ∈ hfin'.toFinset := fun i ↦ hfin'.mem_toFinset.mpr
      ⟨⟨le_trans (hemb_mem i.castSucc).1.1 (le_of_lt (hyIoo i).1),
        le_trans (le_of_lt (hyIoo i).2) (hemb_mem i.succ).1.2⟩, hgy i⟩
    have hy_strict : StrictMono y := fun i j hij ↦ lt_of_lt_of_le (hyIoo i).2
      (le_trans (emb.monotone (Fin.succ_le_castSucc_iff.mpr hij)) (le_of_lt (hyIoo j).1))
    have hcard_le : (Finset.univ.image y).card ≤ hfin'.toFinset.card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hy_mem i)
    rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_univ,
      Fintype.card_fin] at hcard_le
    omega

theorem fRootCount_eq_sum {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℕ} {S : Set ℝ}
    (hfin : {x ∈ S | g x = 0}.Finite) :
    fRootCount f g d S = ∑ x ∈ hfin.toFinset, fMultiplicity f g d x := by
  have hsupp : {x ∈ S | g x = 0} ∩ Function.support (fMultiplicity f g d) =
      {x ∈ S | g x = 0} :=
    Set.inter_eq_left.mpr fun _ hx ↦
      (Nat.succ_le_iff.mp (fMultiplicity_pos_of_eq_zero hx.2)).ne'
  rw [fRootCount_def, finsum_mem_eq_sum _ (hsupp.symm ▸ hfin)]
  refine Finset.sum_congr (by ext x; simp [hsupp]) fun _ _ ↦ rfl

theorem fRootCount_Ioc_split {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d)
    {a c b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hac : a < c) (hcb : c < b) :
    fRootCount f g d (Set.Ioc a b) =
      fRootCount f g d (Set.Ioc a c) + fRootCount f g d (Set.Ioc c b) := by
  have hcI := hf.convex_I.ordConnected.out ha hb ⟨le_of_lt hac, le_of_lt hcb⟩
  have hfin1 : {x ∈ Set.Ioc a c | g x = 0}.Finite :=
    (finite_zeroSet_of_hasFDegree hf hg ha hcI).subset
      (fun _ h ↦ ⟨Set.Ioc_subset_Icc_self h.1, h.2⟩)
  have hfin2 : {x ∈ Set.Ioc c b | g x = 0}.Finite :=
    (finite_zeroSet_of_hasFDegree hf hg hcI hb).subset
      (fun _ h ↦ ⟨Set.Ioc_subset_Icc_self h.1, h.2⟩)
  have hunion : {x ∈ Set.Ioc a b | g x = 0} =
      {x ∈ Set.Ioc a c | g x = 0} ∪ {x ∈ Set.Ioc c b | g x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
    have h : x ∈ Set.Ioc a b ↔ x ∈ Set.Ioc a c ∨ x ∈ Set.Ioc c b := by
      rw [← Set.mem_union, Set.Ioc_union_Ioc_eq_Ioc hac.le hcb.le]
    tauto
  have hdisj : Disjoint {x ∈ Set.Ioc a c | g x = 0} {x ∈ Set.Ioc c b | g x = 0} :=
    (Set.Ioc_disjoint_Ioc_of_le le_rfl).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  rw [fRootCount_def, hunion,
    finsum_mem_union' hdisj (hfin1.inter_of_left _) (hfin2.inter_of_left _),
    fRootCount_def, fRootCount_def]

end RootCount

/-! ### The Generalized Budan–Fourier Theorem -/

section MainTheorem

private theorem sign_const_on_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Ioo a b)) (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    SignType.sign (g x) = SignType.sign (g y) := by
  have hord : (g '' Set.Ioo a b).OrdConnected :=
    isPreconnected_iff_ordConnected.mp (isPreconnected_Ioo.image g hcont)
  by_contra hne_s
  have hgx : g x ≠ 0 := hne x hx
  have hgy : g y ≠ 0 := hne y hy
  rcases lt_or_gt_of_ne hgx with hx_lt | hx_gt <;>
    rcases lt_or_gt_of_ne hgy with hy_lt | hy_gt
  · exact hne_s (by rw [sign_neg hx_lt, sign_neg hy_lt])
  · obtain ⟨z, hz, hgz⟩ := hord.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hx_lt.le, hy_gt.le⟩
    exact hne z hz hgz
  · obtain ⟨z, hz, hgz⟩ := hord.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hy_lt.le, hx_gt.le⟩
    exact hne z hz hgz
  · exact hne_s (by rw [sign_pos hx_gt, sign_pos hy_gt])

private theorem sign_eq_of_abs_sub_lt_half {u v : ℝ} (hv : v ≠ 0) (h : |u - v| < |v| / 2) :
    SignType.sign u = SignType.sign v := by
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · have hu : u < 0 := by
      have habs : |v| = -v := abs_of_neg hv_neg
      linarith [abs_lt.mp h]
    rw [sign_neg hu, sign_neg hv_neg]
  · have hu : 0 < u := by
      have habs : |v| = v := abs_of_pos hv_pos
      linarith [abs_lt.mp h]
    rw [sign_pos hu, sign_pos hv_pos]

private theorem local_sign_nhds {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {c : ℝ} (hc : c ∈ I) :
    ∃ δ > 0, Metric.ball c δ ⊆ I ∧
      ∀ x ∈ Metric.ball c δ,
        SignType.sign (iterFDeriv f d (fMultiplicity f g d c) g x) =
          SignType.sign (iterFDeriv f d (fMultiplicity f g d c) g c) := by
  set m := fMultiplicity f g d c
  have hm_ne : iterFDeriv f d m g c ≠ 0 :=
    iterFDeriv_fMultiplicity_ne_zero (fMultiplicity_le_of_hasFDegree hf hg hc)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hf.open_I c hc
  have hm_cont : ContinuousAt (iterFDeriv f d m g) c :=
    (iterFDeriv_contDiffOn hf hg.1 d m).continuousOn.continuousAt (hf.open_I.mem_nhds hc)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hm_cont
    (|iterFDeriv f d m g c| / 2) (half_pos (abs_pos.mpr hm_ne))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · exact Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hball₁
  · intro x hx
    exact sign_eq_of_abs_sub_lt_half hm_ne
      (hball₂ ((Metric.ball_subset_ball (min_le_right _ _) hx)))

private theorem local_sign_right {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {c : ℝ} (hc : c ∈ I) :
    ∃ δ > 0, Set.Ioo c (c + δ) ⊆ I ∧
      ∀ x ∈ Set.Ioo c (c + δ),
        SignType.sign (g x) = SignType.sign (iterFDeriv f d (fMultiplicity f g d c) g c) := by
  set m := fMultiplicity f g d c
  obtain ⟨δ, hδ, hball, hsign⟩ := local_sign_nhds hf hg hc
  have hsub : Set.Ico c (c + δ) ⊆ Metric.ball c δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
  refine ⟨δ, hδ, fun _ hx ↦ hball (hsub ⟨hx.1.le, hx.2⟩), fun x hx ↦ ?_⟩
  have key : ∀ j, j ≤ m → ∀ x ∈ Set.Ioo c (c + δ),
      SignType.sign (iterFDeriv f d (m - j) g x) = SignType.sign (iterFDeriv f d m g c) := by
    intro j
    induction j with
    | zero => intro _ x hx; exact hsign x (hsub ⟨hx.1.le, hx.2⟩)
    | succ j ih =>
      intro hj x hx
      set k := m - (j + 1)
      have hIcc : Set.Icc c x ⊆ I := fun _ hy ↦ hball (hsub ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩)
      let φ : ℝ → ℝ := fun y ↦ iterFDeriv f d k g y / f (d - k) y
      have hφ_cd := (iterFDeriv_contDiffOn hf hg.1 d k).div (hf.smooth (d - k))
        (fun _ hy ↦ hf.ne_zero (d - k) hy)
      obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope φ hx.1 (hφ_cd.continuousOn.mono hIcc)
        ((hφ_cd.differentiableOn (by simp)).mono fun _ hy ↦ hIcc (Set.Ioo_subset_Icc_self hy))
      have hφc : φ c = 0 := by simp [φ, iterFDeriv_lt_fMultiplicity_eq_zero (by omega : k < m)]
      have hpos_f := hf.pos (d - k) x (hIcc (Set.right_mem_Icc.mpr hx.1.le))
      have hpos_dx : 0 < x - c := sub_pos.mpr hx.1
      have hmul : iterFDeriv f d k g x = (x - c) * f (d - k) x * deriv φ ξ := by
        have h1 := hpos_f.ne'; have h2 := hpos_dx.ne'
        rw [hderiv, hφc, sub_zero]; simp only [φ]; field_simp [h1, h2]
      rw [hmul, sign_mul, sign_mul, sign_pos hpos_dx, sign_pos hpos_f, mul_one, one_mul,
        show deriv φ ξ = iterFDeriv f d (m - j) g ξ by
          rw [show m - j = k + 1 by omega, iterFDeriv_succ, fDerivOp_apply],
        ih (Nat.le_of_succ_le hj) ξ ⟨hξ.1, lt_trans hξ.2 hx.2⟩]
  simpa using key m le_rfl x hx

private theorem local_sign_left {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {c : ℝ} (hc : c ∈ I) :
    ∃ δ > 0, Set.Ioo (c - δ) c ⊆ I ∧
      ∀ x ∈ Set.Ioo (c - δ) c, SignType.sign (g x) =
        (-1 : SignType) ^ fMultiplicity f g d c *
          SignType.sign (iterFDeriv f d (fMultiplicity f g d c) g c) := by
  set m := fMultiplicity f g d c
  obtain ⟨δ, hδ, hball, hsign⟩ := local_sign_nhds hf hg hc
  have hsub : Set.Ioc (c - δ) c ⊆ Metric.ball c δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]; linarith [hy.1]
  refine ⟨δ, hδ, fun _ hx ↦ hball (hsub ⟨hx.1, hx.2.le⟩), fun x hx ↦ ?_⟩
  have key : ∀ j, j ≤ m → ∀ x ∈ Set.Ioo (c - δ) c,
      SignType.sign (iterFDeriv f d (m - j) g x) =
        (-1 : SignType) ^ j * SignType.sign (iterFDeriv f d m g c) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx; rw [Nat.sub_zero, pow_zero, one_mul]; exact hsign x (hsub ⟨hx.1, hx.2.le⟩)
    | succ j ih =>
      intro hj x hx
      set k := m - (j + 1)
      have hIcc : Set.Icc x c ⊆ I := fun _ hy ↦ hball (hsub ⟨lt_of_lt_of_le hx.1 hy.1, hy.2⟩)
      let φ : ℝ → ℝ := fun y ↦ iterFDeriv f d k g y / f (d - k) y
      have hφ_cd := (iterFDeriv_contDiffOn hf hg.1 d k).div (hf.smooth (d - k))
        (fun _ hy ↦ hf.ne_zero (d - k) hy)
      obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope φ hx.2 (hφ_cd.continuousOn.mono hIcc)
        ((hφ_cd.differentiableOn (by simp)).mono fun _ hy ↦ hIcc (Set.Ioo_subset_Icc_self hy))
      have hφc : φ c = 0 := by simp [φ, iterFDeriv_lt_fMultiplicity_eq_zero (by omega : k < m)]
      have hpos_f := hf.pos (d - k) x (hIcc (Set.left_mem_Icc.mpr hx.2.le))
      have hpos_dx : 0 < c - x := sub_pos.mpr hx.2
      have hmul : iterFDeriv f d k g x = -(c - x) * f (d - k) x * deriv φ ξ := by
        have h1 := hpos_f.ne'; have h2 := hpos_dx.ne'
        rw [hderiv, hφc, zero_sub]; simp only [φ]; field_simp [h1, h2]
      rw [hmul, sign_mul, sign_mul, sign_neg (neg_lt_zero.mpr hpos_dx), sign_pos hpos_f, mul_one,
        show deriv φ ξ = iterFDeriv f d (m - j) g ξ by
          rw [show m - j = k + 1 by omega, iterFDeriv_succ, fDerivOp_apply],
        ih (Nat.le_of_succ_le hj) ξ ⟨lt_trans hx.1 hξ.1, hξ.2⟩, pow_succ', mul_assoc]
  simpa using key m le_rfl x hx

private theorem lastSign_append_singleton_zeros {l₁ l₂ : List ℝ} {b : ℝ}
    (hb : b ≠ 0) (hz : ∀ z ∈ l₂, z = 0) :
    List.lastSign (l₁ ++ b :: l₂) = SignType.sign b := by
  have hcons : l₁ ++ b :: l₂ = (l₁ ++ [b]) ++ l₂ := by simp
  rw [hcons, List.lastSign_append, List.lastSign_eq_zero_iff.mpr hz,
    ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), List.lastSign_append, List.lastSign_singleton]
  exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by simpa using hb))

private theorem lastSign_fDerivSeq {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {x : ℝ} (hx : x ∈ I) :
    List.lastSign (fDerivSeq f g d x) =
      SignType.sign (iterFDeriv f d (fMultiplicity f g d x) g x) := by
  set m := fMultiplicity f g d x
  have hm_le := fMultiplicity_le_of_hasFDegree hf hg hx
  rw [fDerivSeq_def, show d + 1 = (d - m + 1) + m by omega, List.range_add, List.range_succ,
    List.map_append, List.map_append, List.map_singleton, Nat.sub_sub_self hm_le]
  simp only [List.append_assoc, List.singleton_append]
  refine lastSign_append_singleton_zeros (iterFDeriv_fMultiplicity_ne_zero hm_le) fun z hz ↦ ?_
  rw [List.mem_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
  rw [List.mem_map] at hu; obtain ⟨j, hj, rfl⟩ := hu
  exact iterFDeriv_lt_fMultiplicity_eq_zero (by rw [List.mem_range] at hj; omega)

private theorem firstSign_fDerivSeq {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d) {x : ℝ} (hx : x ∈ I) :
    List.firstSign (fDerivSeq f g d x) = SignType.sign (iterFDeriv f d d g x) := by
  rw [fDerivSeq_def, List.range_succ_eq_map, List.map_cons, Nat.sub_zero]
  exact List.firstSign_cons_of_ne_zero _ (hg.g0_ne_zero_on hf x hx)

private theorem generalized_budan_fourier_no_interior {f : ℕ → ℝ → ℝ} {I : Set ℝ} {d : ℕ}
    (ih : ∀ {g' : ℝ → ℝ}, HasFDegree f I g' (d - 1) →
      ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b →
        fRootCount f g' (d - 1) (Set.Ioc a b) + fDerivSignVar f g' (d - 1) b ≤
          fDerivSignVar f g' (d - 1) a ∧
        Even (fDerivSignVar f g' (d - 1) a - fDerivSignVar f g' (d - 1) b -
          fRootCount f g' (d - 1) (Set.Ioc a b)))
    (hf : IsPositiveSmoothSeq f I) {g : ℝ → ℝ} (hg : HasFDegree f I g d) (h1 : 1 ≤ d)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hno : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    fRootCount f g d (Set.Ioc a b) + fDerivSignVar f g d b ≤ fDerivSignVar f g d a ∧
      Even (fDerivSignVar f g d a - fDerivSignVar f g d b - fRootCount f g d (Set.Ioc a b)) := by
  let g' := fDerivOp f d g
  have hg' := hg.deriv_step hf h1
  have hih := ih hg' ha hb hab
  have hR_eq : fRootCount f g d (Set.Ioc a b) = fMultiplicity f g d b := by
    rw [fRootCount_def]
    by_cases hgb : g b = 0
    · have hset : {x ∈ Set.Ioc a b | g x = 0} = {b} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
        refine ⟨?_, by rintro rfl; exact ⟨⟨hab, le_rfl⟩, hgb⟩⟩
        rintro ⟨⟨hax, hxb⟩, hgx⟩
        rcases eq_or_lt_of_le hxb with rfl | hlt
        · rfl
        · exact absurd hgx (hno x ⟨hax, hlt⟩)
      rw [hset, finsum_mem_singleton]
    · have hemp : {x ∈ Set.Ioc a b | g x = 0} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx; rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact hgb
        · exact hno x ⟨hx.1, hlt⟩
      rw [(fMultiplicity_eq_zero_iff f g d b).mpr hgb, hemp, finsum_mem_empty]
  set R := fRootCount f g d (Set.Ioc a b)
  have hVa : fDerivSignVar f g d a = fDerivSignVar f g' (d - 1) a +
      if List.lastSign (fDerivSeq f g' (d - 1) a) * SignType.sign (g a) = -1 then 1 else 0 := by
    rw [fDerivSignVar_def, fDerivSeq_succ f g h1 a, List.signVariations_append,
      List.firstSign_singleton, List.signVariations_singleton, add_zero, fDerivSignVar_def]
  have hVb : fDerivSignVar f g d b = fDerivSignVar f g' (d - 1) b +
      if List.lastSign (fDerivSeq f g' (d - 1) b) * SignType.sign (g b) = -1 then 1 else 0 := by
    rw [fDerivSignVar_def, fDerivSeq_succ f g h1 b, List.signVariations_append,
      List.firstSign_singleton, List.signVariations_singleton, add_zero, fDerivSignVar_def]
  have hih1 : fRootCount f g' (d - 1) (Set.Ioc a b) + fDerivSignVar f g' (d - 1) b ≤
      fDerivSignVar f g' (d - 1) a := hih.1
  have hlower : (R : ℤ) + fDerivSignVar f g d b ≤ (fDerivSignVar f g d a : ℤ) + 1 := by
    by_cases hgb : g b = 0
    · have hmb_pos : 1 ≤ fMultiplicity f g d b := fMultiplicity_pos_of_eq_zero hgb
      have hm_step : fMultiplicity f g d b = fMultiplicity f g' (d - 1) b + 1 :=
        fMultiplicity_deriv_step hgb h1
      have hR'_ge : R - 1 ≤ fRootCount f g' (d - 1) (Set.Ioc a b) := by
        by_cases hR1 : R = 1
        · simp [hR1]
        · have hgb' : g' b = 0 := by
            by_contra hne; have h0 := (fMultiplicity_eq_zero_iff f g' (d - 1) b).mpr hne; omega
          have hfin' : {x ∈ Set.Ioc a b | g' x = 0}.Finite :=
            (finite_zeroSet_of_hasFDegree hf hg' ha hb).subset
              (fun _ hx ↦ ⟨Set.Ioc_subset_Icc_self hx.1, hx.2⟩)
          rw [fRootCount_eq_sum hfin']
          have hle := Finset.single_le_sum (f := fun x ↦ fMultiplicity f g' (d - 1) x)
            (fun _ _ ↦ Nat.zero_le _) (hfin'.mem_toFinset.mpr ⟨⟨hab, le_rfl⟩, hgb'⟩)
          omega
      have hεb : (if List.lastSign (fDerivSeq f g' (d - 1) b) * SignType.sign (g b) = -1
          then 1 else 0) = 0 := by simp [hgb]
      omega
    · have hR0 : R = 0 := hR_eq.trans ((fMultiplicity_eq_zero_iff f g d b).mpr hgb)
      have hεb : (if List.lastSign (fDerivSeq f g' (d - 1) b) * SignType.sign (g b) = -1
          then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  have hparity : (fDerivSignVar f g d a) % 2 = (fDerivSignVar f g d b + R) % 2 := by
    obtain ⟨δa, _, _, hright⟩ := local_sign_right hf hg ha
    obtain ⟨δb, _, _, hleft⟩ := local_sign_left hf hg hb
    let x₁ := min ((a + b) / 2) (a + δa / 2)
    let x₂ := max ((a + b) / 2) (b - δb / 2)
    have hx₁_Ioo : x₁ ∈ Set.Ioo a b :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hx₂_Ioo : x₂ ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hg_cont : ContinuousOn g (Set.Ioo a b) := hg.1.continuousOn.mono
      (fun _ hx ↦ hf.convex_I.ordConnected.out ha hb (Set.Ioo_subset_Icc_self hx))
    have hsign_eq := sign_const_on_Ioo hg_cont hno hx₁_Ioo hx₂_Ioo
    have hlast_rel : List.lastSign (fDerivSeq f g d a) =
        (-1 : SignType) ^ R * List.lastSign (fDerivSeq f g d b) := by
      rw [lastSign_fDerivSeq hf hg ha,
        ← hright x₁ ⟨hx₁_Ioo.1, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, hsign_eq,
        lastSign_fDerivSeq hf hg hb, hR_eq,
        hleft x₂ ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hx₂_Ioo.2⟩]
    have hfirst_eq : List.firstSign (fDerivSeq f g d a) = List.firstSign (fDerivSeq f g d b) := by
      rw [firstSign_fDerivSeq hf hg ha, firstSign_fDerivSeq hf hg hb]
      exact hg.g0_sign_eq hf ha hb
    have hfirst_a_ne : List.firstSign (fDerivSeq f g d a) ≠ 0 := by
      rw [firstSign_fDerivSeq hf hg ha]; simpa using hg.g0_ne_zero_on hf a ha
    have hfirst_b_ne : List.firstSign (fDerivSeq f g d b) ≠ 0 := hfirst_eq ▸ hfirst_a_ne
    have hlast_b_ne := (List.lastSign_eq_zero_iff_firstSign_eq_zero.not).mpr hfirst_b_ne
    have hmod_a := signVariations_mod_two_eq hfirst_a_ne
    have hmod_b := signVariations_mod_two_eq hfirst_b_ne
    rw [← fDerivSignVar_def] at hmod_a hmod_b
    rw [hmod_a, Nat.add_mod, hmod_b, hfirst_eq, hlast_rel]
    rcases Nat.even_or_odd R with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hpow : (-1 : SignType) ^ R = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      rw [show R % 2 = 0 by omega, hpow, one_mul, add_zero]; split_ifs <;> rfl
    · have hpow : (-1 : SignType) ^ R = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      rw [show R % 2 = 1 by omega, hpow]
      revert hfirst_b_ne hlast_b_ne
      cases List.firstSign (fDerivSeq f g d b) <;>
        cases List.lastSign (fDerivSeq f g d b) <;> decide
  exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩

/-- **Generalized Budan–Fourier Theorem** (Coste, Lajous-Loaeza, Lombardi, Roy 2005, Theorem 1):
for a positive `C^∞` sequence `f` on an open interval `I ⊆ ℝ` and a function `g` of `f`-degree `d`
on `I`, for any `a < b` in `I`, the `f`-multiplicity root count on `(a, b]` plus the sign
variations at `b` is at most the sign variations at `a`, and the excess is even. -/
theorem generalized_budan_fourier {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    fRootCount f g d (Set.Ioc a b) + fDerivSignVar f g d b ≤ fDerivSignVar f g d a ∧
      Even (fDerivSignVar f g d a - fDerivSignVar f g d b - fRootCount f g d (Set.Ioc a b)) := by
  suffices aux : ∀ (d : ℕ) {g : ℝ → ℝ}, HasFDegree f I g d →
      ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b →
        fRootCount f g d (Set.Ioc a b) + fDerivSignVar f g d b ≤ fDerivSignVar f g d a ∧
        Even (fDerivSignVar f g d a - fDerivSignVar f g d b - fRootCount f g d (Set.Ioc a b)) from
    aux d hg ha hb hab
  intro d
  induction d with
  | zero =>
    intro g hg a b ha hb hab
    have hR0 : fRootCount f g 0 (Set.Ioc a b) = 0 := by
      rw [fRootCount_def]; refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hne : g x ≠ 0 := by
        simpa using hg.g0_ne_zero_on hf x
          (hf.convex_I.ordConnected.out ha hb (Set.Ioc_subset_Icc_self hx.1))
      exact absurd hx.2 hne
    simp [hR0]
  | succ d ih =>
    intro g hg a b ha hb hab
    have hfin : ∀ (u v : ℝ), u ∈ I → v ∈ I → {x ∈ Set.Ioo u v | g x = 0}.Finite := fun u v hu hv ↦
      (finite_zeroSet_of_hasFDegree hf hg hu hv).subset
        (fun _ hx ↦ ⟨Set.Ioo_subset_Icc_self hx.1, hx.2⟩)
    suffices main : ∀ (n : ℕ) (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I), u < v →
        (hfin u v hu hv).toFinset.card ≤ n →
        fRootCount f g (d + 1) (Set.Ioc u v) + fDerivSignVar f g (d + 1) v ≤
          fDerivSignVar f g (d + 1) u ∧
        Even (fDerivSignVar f g (d + 1) u - fDerivSignVar f g (d + 1) v -
          fRootCount f g (d + 1) (Set.Ioc u v)) from
      main (hfin a b ha hb).toFinset.card a b ha hb hab le_rfl
    intro n
    induction n with
    | zero =>
      intro u v hu hv huv hcard
      have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hno : ∀ x ∈ Set.Ioo u v, g x ≠ 0 := fun x hx hgx ↦
        Finset.notMem_empty x (hemp ▸ (hfin u v hu hv).mem_toFinset.mpr ⟨hx, hgx⟩)
      exact generalized_budan_fourier_no_interior ih hf hg (Nat.succ_pos d) hu hv huv hno
    | succ n ihn =>
      intro u v hu hv huv hcard
      by_cases hno : ∀ x ∈ Set.Ioo u v, g x ≠ 0
      · exact generalized_budan_fourier_no_interior ih hf hg (Nat.succ_pos d) hu hv huv hno
      · push Not at hno
        obtain ⟨c, hcIoo, hgc⟩ := hno
        have hcI := hf.convex_I.ordConnected.out hu hv (Set.Ioo_subset_Icc_self hcIoo)
        have hc_mem : c ∈ (hfin u v hu hv).toFinset :=
          (hfin u v hu hv).mem_toFinset.mpr ⟨hcIoo, hgc⟩
        have hsub1 : (hfin u c hu hcI).toFinset ⊂ (hfin u v hu hv).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨c, hc_mem, fun h ↦ lt_irrefl c ((hfin u c hu hcI).mem_toFinset.mp h).1.2⟩
          · intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢
            exact ⟨⟨hx.1.1, lt_trans hx.1.2 hcIoo.2⟩, hx.2⟩
        have hsub2 : (hfin c v hcI hv).toFinset ⊂ (hfin u v hu hv).toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨c, hc_mem, fun h ↦ lt_irrefl c ((hfin c v hcI hv).mem_toFinset.mp h).1.1⟩
          · intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢
            exact ⟨⟨lt_trans hcIoo.1 hx.1.1, hx.1.2⟩, hx.2⟩
        have h1 := ihn u c hu hcI hcIoo.1
          (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub1) hcard))
        have h2 := ihn c v hcI hv hcIoo.2
          (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub2) hcard))
        have hsplit := fRootCount_Ioc_split hf hg hu hv hcIoo.1 hcIoo.2
        refine ⟨by omega, ?_⟩
        obtain ⟨k1, hk1⟩ := h1.2; obtain ⟨k2, hk2⟩ := h2.2
        exact ⟨k1 + k2, by omega⟩

/-- The `f`-multiplicity root count on `(a, b] ⊆ I` is at most the `f`-degree `d`. -/
theorem fRootCount_le_degree {f : ℕ → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ} {d : ℕ}
    (hf : IsPositiveSmoothSeq f I) (hg : HasFDegree f I g d)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    fRootCount f g d (Set.Ioc a b) ≤ d := by
  have h := (generalized_budan_fourier hf hg ha hb hab).1
  exact le_trans (Nat.le_add_right _ _) (le_trans h (fDerivSignVar_le f g d a))

end MainTheorem

/-! ### Examples: classical derivatives and generalized polynomials -/

section Examples

/-- The constant sequence `f i x = 1` is positive and smooth on any nonempty open interval
`I ⊆ ℝ`. -/
theorem isPositiveSmoothSeq_const_one {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (hconn : IsPreconnected I) : IsPositiveSmoothSeq (fun _ _ ↦ 1) I where
  open_I := hopen
  nonempty_I := hne
  preconnected_I := hconn
  smooth _ := contDiffOn_const
  pos _ _ _ := zero_lt_one

/-- When `f _ _ = 1`, `iterFDeriv f d k g` coincides with the classical `k`-th derivative
`iteratedDeriv k g`. -/
theorem iterFDeriv_const_one (g : ℝ → ℝ) (d k : ℕ) :
    iterFDeriv (fun _ _ ↦ 1) d k g = iteratedDeriv k g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterFDeriv_succ, fDerivOp_def, ih, iteratedDeriv_succ]
    simp

/-- When `f _ _ = 1`, `fDerivSeq` reduces to the classical derivative sequence
`[g^(d)(x), ..., g'(x), g(x)]`. -/
theorem fDerivSeq_const_one (g : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    fDerivSeq (fun _ _ ↦ 1) g d x =
      (List.range (d + 1)).map (fun i ↦ iteratedDeriv (d - i) g x) := by
  simp [fDerivSeq_def, iterFDeriv_const_one]

/-- Classical Budan–Fourier theorem obtained by specializing `f _ _ = 1`. -/
theorem classical_budan_fourier {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (hconn : IsPreconnected I) {g : ℝ → ℝ} {d : ℕ}
    (hg : HasFDegree (fun _ _ ↦ 1) I g d) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    fRootCount (fun _ _ ↦ 1) g d (Set.Ioc a b) + fDerivSignVar (fun _ _ ↦ 1) g d b ≤
        fDerivSignVar (fun _ _ ↦ 1) g d a ∧
      Even (fDerivSignVar (fun _ _ ↦ 1) g d a - fDerivSignVar (fun _ _ ↦ 1) g d b -
        fRootCount (fun _ _ ↦ 1) g d (Set.Ioc a b)) :=
  generalized_budan_fourier (isPositiveSmoothSeq_const_one hopen hne hconn) hg ha hb hab

/-- The positive smooth sequence on `(0, ∞)` adapted to generalized polynomials with exponents
`a : Fin (d + 1) → ℝ`: `f_d(x) = x^{a_0}` and `f_{d - k}(x) = x^{a_k - a_{k - 1} - 1}` for
`1 ≤ k ≤ d`. -/
noncomputable def genPolySeq (d : ℕ) (a : Fin (d + 1) → ℝ) : ℕ → ℝ → ℝ
  | i, x =>
    if hi : i < d then
      x ^ (a ⟨d - i, by omega⟩ - a ⟨d - i - 1, by omega⟩ - 1)
    else if i = d then
      x ^ a 0
    else
      1

theorem genPolySeq_def (d : ℕ) (a : Fin (d + 1) → ℝ) (i : ℕ) (x : ℝ) :
    genPolySeq d a i x =
      if hi : i < d then
        x ^ (a ⟨d - i, by omega⟩ - a ⟨d - i - 1, by omega⟩ - 1)
      else if i = d then
        x ^ a 0
      else
        1 := by
  rw [genPolySeq]

/-- `genPolySeq d a` is positive and `C^∞` on `(0, ∞)`. -/
theorem genPolySeq_isPositiveSmoothSeq (d : ℕ) (a : Fin (d + 1) → ℝ) :
    IsPositiveSmoothSeq (genPolySeq d a) (Set.Ioi (0 : ℝ)) where
  open_I := isOpen_Ioi
  nonempty_I := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  preconnected_I := isPreconnected_Ioi
  smooth i := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
    have hfun : genPolySeq d a i = fun y ↦
        if hi : i < d then y ^ (a ⟨d - i, by omega⟩ - a ⟨d - i - 1, by omega⟩ - 1)
        else if i = d then y ^ a 0 else 1 :=
      funext (genPolySeq_def d a i)
    rw [hfun]
    split_ifs
    · exact (Real.contDiffAt_rpow_const_of_ne hx_ne).contDiffWithinAt
    · exact (Real.contDiffAt_rpow_const_of_ne hx_ne).contDiffWithinAt
    · exact contDiffWithinAt_const
  pos i x hx := by
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    simp only [genPolySeq_def]
    split_ifs
    · exact Real.rpow_pos_of_pos hx_pos _
    · exact Real.rpow_pos_of_pos hx_pos _
    · exact zero_lt_one

private noncomputable def genPolyCoeff {d : ℕ} (a c : Fin (d + 1) → ℝ) (k : ℕ)
    (i : Fin (d + 1)) : ℝ :=
  c i * ∏ j ∈ Finset.range k, (a i - if h : j < d + 1 then a ⟨j, h⟩ else 0)

private noncomputable def genPolyShift {d : ℕ} (a : Fin (d + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (if h : k < d + 1 then a ⟨k, h⟩ else 0) + 1

private theorem genPolySeq_sub_eq {d : ℕ} (a : Fin (d + 1) → ℝ) {k : ℕ} (hk : k < d) (x : ℝ) :
    genPolySeq d a (d - k) x = x ^ (a ⟨k, by omega⟩ - genPolyShift a k) := by
  cases k with
  | zero => simp [genPolySeq_def, genPolyShift]
  | succ k =>
    have hlt : d - (k + 1) < d := by omega
    rw [genPolySeq_def]
    simp only [hlt, ↓reduceDIte, genPolyShift, show k < d + 1 by omega]
    have h1 : d - (d - (1 + k)) = 1 + k := by omega
    have h2 : 1 + k - 1 = k := by omega
    congr 1; simp only [Nat.add_comm k 1, h1, h2]; ring

private theorem iterFDeriv_genPoly_eq {d : ℕ} (a c : Fin (d + 1) → ℝ) :
    ∀ {k : ℕ}, k ≤ d → ∀ {x : ℝ}, 0 < x →
      iterFDeriv (genPolySeq d a) d k (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x =
        ∑ i : Fin (d + 1),
          if k ≤ i.1 then genPolyCoeff a c k i * x ^ (a i - genPolyShift a k) else 0 := by
  intro k
  induction k with
  | zero => intro _ x _; simp [genPolyCoeff, genPolyShift]
  | succ k ih =>
    intro hk x hx
    have hk_lt : k < d := by omega
    have ih_on : Set.EqOn
        (iterFDeriv (genPolySeq d a) d k (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i))
        (fun y ↦ ∑ i : Fin (d + 1),
          if k ≤ i.1 then genPolyCoeff a c k i * y ^ (a i - genPolyShift a k) else 0)
        (Set.Ioi (0 : ℝ)) := fun _ hy ↦ ih hk_lt.le hy
    rw [iterFDeriv_succ, fDerivOp_congrOn isOpen_Ioi (d - k) (fun _ _ ↦ rfl) ih_on hx,
      fDerivOp_apply]
    let H : ℝ → ℝ := fun y ↦ ∑ i : Fin (d + 1),
      if k ≤ i.1 then genPolyCoeff a c k i * y ^ (a i - a ⟨k, by omega⟩) else 0
    have hEq_H : (fun y ↦ (∑ i : Fin (d + 1),
        if k ≤ i.1 then genPolyCoeff a c k i * y ^ (a i - genPolyShift a k) else 0) /
        genPolySeq d a (d - k) y) =ᶠ[𝓝 x] H := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [genPolySeq_sub_eq a hk_lt y, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [mul_div_assoc, ← Real.rpow_sub (Set.mem_Ioi.mp hy)]; congr 2; ring
      · exact zero_div _
    rw [hEq_H.deriv_eq]
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).deriv
    by_cases hi : k ≤ i.1
    · simp only [hi, ↓reduceIte]
      have hd := (Real.hasDerivAt_rpow_const (p := a i - a ⟨k, by omega⟩)
        (Or.inl hx.ne')).const_mul (genPolyCoeff a c k i)
      convert hd using 1
      rcases eq_or_lt_of_le hi with heq | hlt
      · simp [show i = ⟨k, by omega⟩ from Fin.ext heq.symm]
      · simp only [show k + 1 ≤ i.1 from hlt, ↓reduceIte, genPolyCoeff, Finset.prod_range_succ,
          genPolyShift, show k < d + 1 by omega, ↓reduceDIte]; ring_nf
    · simp only [hi, show ¬ k + 1 ≤ i.1 by omega, ↓reduceIte]; exact hasDerivAt_const x 0

private theorem genPolyCoeff_pos_factor {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : StrictMono a)
    {k : ℕ} {i : Fin (d + 1)} (hki : k ≤ i.1) :
    0 < ∏ j ∈ Finset.range k, (a i - if h : j < d + 1 then a ⟨j, h⟩ else 0) := by
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [show j < d + 1 by omega, ↓reduceDIte]
  exact sub_pos.mpr (ha (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hj hki)))

/-- For strictly increasing exponents `a_0 < ... < a_d` and `c_d ≠ 0`, the generalized
polynomial `g(x) = ∑ i, c_i x^{a_i}` has `genPolySeq d a`-degree `d` on `(0, ∞)`. -/
theorem generalized_polynomial_hasFDegree {d : ℕ} {a c : Fin (d + 1) → ℝ}
    (ha : StrictMono a) (hc : c (Fin.last d) ≠ 0) :
    HasFDegree (genPolySeq d a) (Set.Ioi (0 : ℝ))
      (fun x ↦ ∑ i : Fin (d + 1), c i * x ^ a i) d := by
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin (d + 1), c i * x ^ a i
  refine ⟨fun x hx ↦ ContDiffWithinAt.sum fun i _ ↦ contDiffWithinAt_const.mul
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (Set.mem_Ioi.mp hx))).contDiffWithinAt,
    fun x hx ↦ ?_, ⟨1, Set.mem_Ioi.mpr zero_lt_one, ?_⟩⟩
  · have ih_on : Set.EqOn (iterFDeriv (genPolySeq d a) d d g)
        (fun y ↦ genPolyCoeff a c d (Fin.last d) *
          y ^ (a (Fin.last d) - genPolyShift a d)) (Set.Ioi (0 : ℝ)) := fun y hy ↦ by
      rw [iterFDeriv_genPoly_eq a c le_rfl (Set.mem_Ioi.mp hy), Finset.sum_eq_single (Fin.last d)]
      · simp
      · intro i _ hi
        simp [show ¬ d ≤ i.1 from fun hle ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [iterFDeriv_succ, Nat.sub_self, fDerivOp_congrOn isOpen_Ioi 0 (fun _ _ ↦ rfl) ih_on hx,
      fDerivOp_apply]
    have hconst_fn : (fun y ↦ genPolyCoeff a c d (Fin.last d) *
        y ^ (a (Fin.last d) - genPolyShift a d) / genPolySeq d a 0 y) =ᶠ[𝓝 x]
        fun _ ↦ genPolyCoeff a c d (Fin.last d) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hseq0 : genPolySeq d a 0 y = y ^ (a (Fin.last d) - genPolyShift a d) := by
        cases d with
        | zero => simp [genPolySeq_def, genPolyShift]
        | succ d' =>
          simp only [genPolySeq_def, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero,
            genPolyShift, show d' < d' + 2 by omega]
          congr 1; simp only [Fin.last, Nat.add_comm d' 1, show 1 + d' - 1 = d' by omega]; ring
      rw [hseq0, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hy) _).ne']
    rw [hconst_fn.deriv_eq, deriv_const]
  · rw [iterFDeriv_genPoly_eq a c le_rfl zero_lt_one, Finset.sum_eq_single (Fin.last d)]
    · simp only [Fin.val_last, le_refl, ↓reduceIte, Real.one_rpow, mul_one]
      exact mul_ne_zero hc (genPolyCoeff_pos_factor ha (by simp)).ne'
    · intro i _ hi
      simp [show ¬ d ≤ i.1 from fun hle ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private theorem sign_iterFDeriv_genPoly_limit {d : ℕ} {a c : Fin (d + 1) → ℝ}
    (ha : StrictMono a) {k : ℕ} (hk : k ≤ d) (mFin : Fin (d + 1)) (hkm : k ≤ mFin.1)
    (hcm : c mFin ≠ 0) {L : Filter ℝ} (hL_pos : ∀ᶠ x in L, 0 < x)
    (hL_off : ∀ i : Fin (d + 1), i ≠ mFin → k ≤ i.1 →
      Tendsto (fun x : ℝ ↦ genPolyCoeff a c k i * x ^ (a i - a mFin)) L (𝓝 0)) :
    ∀ᶠ x in L,
      SignType.sign (iterFDeriv (genPolySeq d a) d k
        (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x) = SignType.sign (c mFin) := by
  let A := genPolyCoeff a c k mFin
  have hpos := genPolyCoeff_pos_factor (d := d) (a := a) ha (k := k) (i := mFin) hkm
  have hA_ne : A ≠ 0 := mul_ne_zero hcm hpos.ne'
  have hA_sign : SignType.sign A = SignType.sign (c mFin) := by
    simp only [A, genPolyCoeff]; rw [sign_mul, sign_pos hpos, mul_one]
  have htend : Tendsto (fun x : ℝ ↦ (∑ i : Fin (d + 1),
      if k ≤ i.1 then genPolyCoeff a c k i * x ^ (a i - genPolyShift a k) else 0) /
      x ^ (a mFin - genPolyShift a k)) L (𝓝 A) := by
    have hsum : Tendsto (fun x : ℝ ↦ ∑ i : Fin (d + 1),
        if k ≤ i.1 then genPolyCoeff a c k i * x ^ (a i - a mFin) else 0)
        L (𝓝 (∑ i : Fin (d + 1), if i = mFin then A else 0)) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      by_cases hi : i = mFin
      · subst hi; simp only [↓reduceIte, hkm, sub_self, Real.rpow_zero, mul_one, A]
        exact tendsto_const_nhds
      · simp only [hi, ↓reduceIte]
        by_cases hki : k ≤ i.1
        · simp only [hki, ↓reduceIte]; exact hL_off i hi hki
        · simp only [hki, ↓reduceIte]; exact tendsto_const_nhds
    rw [show (∑ i : Fin (d + 1), if i = mFin then A else 0) = A by simp] at hsum
    refine hsum.congr' ?_
    filter_upwards [hL_pos] with x hx
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hki
    · rw [mul_div_assoc, ← Real.rpow_sub hx]; congr 2; ring
    · exact (zero_div _).symm
  have hball := htend.eventually (Metric.ball_mem_nhds A (half_pos (abs_pos.mpr hA_ne)))
  filter_upwards [hL_pos, hball] with x hx hdist
  have hx_pow := Real.rpow_pos_of_pos hx (a mFin - genPolyShift a k)
  rw [Real.dist_eq] at hdist
  have hs := sign_eq_of_abs_sub_lt_half hA_ne hdist
  rw [← iterFDeriv_genPoly_eq a c hk hx] at hs
  have hmul_eq : iterFDeriv (genPolySeq d a) d k (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x =
      (iterFDeriv (genPolySeq d a) d k (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x /
        x ^ (a mFin - genPolyShift a k)) * x ^ (a mFin - genPolyShift a k) :=
    (div_mul_cancel₀ _ hx_pow.ne').symm
  rw [hmul_eq, sign_mul, sign_pos hx_pow, mul_one, hs, hA_sign]

/-- For large `x > 0`, every entry of the generalized derivative sequence of a generalized
polynomial has the sign of its leading coefficient `c_d`, so `fDerivSignVar` vanishes. -/
theorem generalized_polynomial_fDerivSignVar_large {d : ℕ} {a c : Fin (d + 1) → ℝ}
    (ha : StrictMono a) (hc : c (Fin.last d) ≠ 0) :
    ∃ X > 0, ∀ x > X,
      fDerivSignVar (genPolySeq d a)
        (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) d x = 0 := by
  have hall : ∀ᶠ x in atTop, ∀ k ∈ Finset.range (d + 1),
      SignType.sign (iterFDeriv (genPolySeq d a) d k
        (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x) = SignType.sign (c (Fin.last d)) := by
    refine (Finset.eventually_all (Finset.range (d + 1))).mpr fun k hk ↦ ?_
    have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine sign_iterFDeriv_genPoly_limit ha hk_le (Fin.last d) (by simp [hk_le]) hc
      (eventually_gt_atTop (0 : ℝ)) fun i hi _ ↦ ?_
    have hneg := sub_pos.mpr (ha (Fin.lt_last_iff_ne_last.mpr hi))
    simpa [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop hneg).const_mul (genPolyCoeff a c k i)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x hx ↦ ?_⟩
  rw [fDerivSignVar_def, fDerivSeq_def]
  have hmap : ((List.range (d + 1)).map (fun i ↦
      iterFDeriv (genPolySeq d a) d (d - i)
        (fun y ↦ ∑ j : Fin (d + 1), c j * y ^ a j) x)).map SignType.sign =
      List.replicate (d + 1) (SignType.sign (c (Fin.last d))) := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hi : i < d + 1 := by simpa using h1
    exact hM x (le_trans (le_max_left _ _) hx.le) (d - i) (Finset.mem_range.mpr (by omega))
  have hrep : (List.replicate (d + 1) (SignType.sign (c (Fin.last d)))).signVariations = 0 := by
    induction (d + 1) with
    | zero => simp
    | succ n ihn =>
      simp only [List.replicate_succ, List.signVariations_cons]
      cases n with
      | zero => simp
      | succ m =>
        have hf : (List.replicate (m + 1) (SignType.sign (c (Fin.last d)))).firstSign =
            SignType.sign (c (Fin.last d)) := by
          rw [List.replicate_succ, List.firstSign_cons_of_ne_zero _ (by simpa using hc)]
          cases SignType.sign (c (Fin.last d)) <;> rfl
        have hmul : SignType.sign (SignType.sign (c (Fin.last d))) *
            (List.replicate (m + 1) (SignType.sign (c (Fin.last d)))).firstSign ≠ -1 := by
          rw [hf]; cases SignType.sign (c (Fin.last d)) <;> decide
        simp [hmul, ihn]
  rw [← List.signVariations_map_sign, hmap, hrep]

private theorem fillZerosRight_getElem_eq {l : List SignType}
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    ∀ k (hk : k < l.length),
      ∃ m : ℕ, ∃ hm : m < l.length, k ≤ m ∧ l[m] ≠ 0 ∧
        (∀ j, k ≤ j → ∀ hjm : j < m, l[j]'(lt_trans hjm hm) = 0) ∧
        (fillZerosRight l)[k]'(by simpa [fillZerosRight_length] using hk) = l[m] := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons s t ih =>
    intro k hk
    have hlast_t : ∀ ht : t ≠ [], t.getLast ht ≠ 0 := fun ht ↦ by
      rw [← List.getLast_cons ht]; exact hlast (List.cons_ne_nil _ _)
    by_cases hs : s = 0
    · subst hs
      have ht_ne : t ≠ [] := fun hnil ↦ by subst hnil; exact hlast (List.cons_ne_nil _ _) rfl
      cases k with
      | zero =>
        obtain ⟨m, hm, _, hm_ne, hzero, hval⟩ := ih hlast_t 0 (List.length_pos_of_ne_nil ht_ne)
        refine ⟨m + 1, by simp [hm], Nat.zero_le _, by simpa using hm_ne, fun j _ hjm ↦ ?_, ?_⟩
        · cases j with
          | zero => rfl
          | succ j' => exact hzero j' (Nat.zero_le _) (Nat.succ_lt_succ_iff.mp hjm)
        · simp only [fillZerosRight, List.getElem_cons_zero]
          cases hf : fillZerosRight t with
          | nil =>
            have := fillZerosRight_length t; rw [hf, List.length_nil] at this
            exact absurd (List.eq_nil_of_length_eq_zero this.symm) ht_ne
          | cons u us => simpa [hf] using hval
      | succ k' =>
        obtain ⟨m, hm, hkm, hm_ne, hzero, hval⟩ := ih hlast_t k' (by simpa using hk)
        refine ⟨m + 1, by simp [hm], Nat.succ_le_succ hkm, by simpa using hm_ne,
          fun j hkj hjm ↦ ?_, by simpa [fillZerosRight] using hval⟩
        cases j with
        | zero => omega
        | succ j' => exact hzero j' (Nat.succ_le_succ_iff.mp hkj) (Nat.succ_lt_succ_iff.mp hjm)
    · cases k with
      | zero =>
        refine ⟨0, by simp, le_rfl, by simpa using hs, fun _ h1 h2 ↦ by omega, ?_⟩
        cases s <;> simp [fillZerosRight] at hs ⊢
      | succ k' =>
        obtain ⟨m, hm, hkm, hm_ne, hzero, hval⟩ := ih hlast_t k' (by simpa using hk)
        refine ⟨m + 1, by simp [hm], Nat.succ_le_succ hkm, by simpa using hm_ne,
          fun j hkj hjm ↦ ?_, ?_⟩
        · cases j with
          | zero => omega
          | succ j' => exact hzero j' (Nat.succ_le_succ_iff.mp hkj) (Nat.succ_lt_succ_iff.mp hjm)
        · cases s with
          | zero => exact absurd rfl hs
          | pos => exact hval
          | neg => exact hval

/-- For sufficiently small `x > 0`, the sign variations of the generalized derivative sequence of a
generalized polynomial equal `(List.ofFn c).signVariations` (Coste et al. 2005, Example 2). -/
theorem generalized_polynomial_fDerivSignVar_small {d : ℕ} {a c : Fin (d + 1) → ℝ}
    (ha : StrictMono a) (hc : c (Fin.last d) ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      fDerivSignVar (genPolySeq d a)
        (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) d x =
        (List.ofFn c).signVariations := by
  let l := (List.ofFn c).map SignType.sign
  have hl_len : l.length = d + 1 := by simp [l]
  have hl_last : ∀ h : l ≠ [], l.getLast h ≠ 0 := fun h ↦ by
    have hget : l.getLast h = SignType.sign (c (Fin.last d)) := by
      rw [List.getLast_eq_getElem]
      simp only [l, List.getElem_map, List.getElem_ofFn, List.length_map, List.length_ofFn,
        Nat.add_sub_cancel]; rfl
    rw [hget]; simpa using hc
  have hprop : ∀ k ∈ Finset.range (d + 1), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      SignType.sign (iterFDeriv (genPolySeq d a) d k
        (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) x) = (fillZerosRight l)[k]?.getD 0 := by
    intro k hk
    have hk_lt := Finset.mem_range.mp hk
    have hk_le := Nat.lt_succ_iff.mp hk_lt
    obtain ⟨m, hm, hkm, hm_ne, hzero, hval⟩ :=
      fillZerosRight_getElem_eq hl_last k (by rw [hl_len]; exact hk_lt)
    let mFin : Fin (d + 1) := ⟨m, by simpa [hl_len] using hm⟩
    have hcm : c mFin ≠ 0 := fun h0 ↦ by
      apply hm_ne; simp only [l, List.getElem_map, List.getElem_ofFn]; rw [h0, sign_zero]
    have hgetD : (fillZerosRight l)[k]?.getD 0 = SignType.sign (c mFin) := by
      rw [List.getElem?_eq_getElem (by rw [fillZerosRight_length, hl_len]; exact hk_lt)]
      simp only [Option.getD_some, hval, l, List.getElem_map, List.getElem_ofFn, mFin]
    rw [hgetD]
    refine sign_iterFDeriv_genPoly_limit ha hk_le mFin hkm hcm self_mem_nhdsWithin
      fun i hi hki ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with him | hmi
    · have hz := hzero i.1 hki him
      simp only [l, List.getElem_map, List.getElem_ofFn] at hz
      have hci : c i = 0 := by simpa using hz
      simp only [genPolyCoeff, hci, zero_mul]; exact tendsto_const_nhds
    · have hpos : 0 < a i - a mFin := sub_pos.mpr (ha (Fin.mk_lt_mk.mpr hmi))
      have h0 := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero
        hpos
      simpa [mul_zero] using h0.const_mul (genPolyCoeff a c k i)
  have hall := (Finset.eventually_all (Finset.range (d + 1))).mpr hprop
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx_mem := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
    (Set.mem_Ioi.mpr hx.1)
  have hmap : ((fDerivSeq (genPolySeq d a)
      (fun y ↦ ∑ i : Fin (d + 1), c i * y ^ a i) d x).map SignType.sign) =
      (fillZerosRight l).reverse := by
    apply List.ext_getElem (by simp [fillZerosRight_length, hl_len])
    intro i h1 _
    have hi : i < d + 1 := by simpa using h1
    rw [List.getElem_map, fDerivSeq_getElem _ _ _ _ i hi, List.getElem_reverse]
    have hdi : (fillZerosRight l).length - 1 - i = d - i := by
      rw [fillZerosRight_length, hl_len]; omega
    have hgetD : (fillZerosRight l)[d - i]?.getD 0 =
        (fillZerosRight l)[(fillZerosRight l).length - 1 - i]'(by
          rw [fillZerosRight_length, hl_len]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [fillZerosRight_length, hl_len]; omega)]
      simp only [Option.getD_some]
      have heq_idx : ∀ {u v : ℕ} (_ : u < (fillZerosRight l).length)
          (_ : v < (fillZerosRight l).length), u = v →
          (fillZerosRight l)[u] = (fillZerosRight l)[v] := by
        intro u v _ _ huv; subst huv; rfl
      exact heq_idx _ _ hdi.symm
    rw [← hgetD]; exact hx_mem (d - i) (Finset.mem_range.mpr (by omega))
  rw [fDerivSignVar_def, ← List.signVariations_map_sign, hmap, List.signVariations_reverse,
    signVariations_fillZerosRight, show l = (List.ofFn c).map SignType.sign from rfl,
    List.signVariations_map_sign]

/-- Descartes-type rule of signs for generalized polynomials on `(0, ∞)`. -/
theorem generalized_descartes_rule_of_signs {d : ℕ} {a c : Fin (d + 1) → ℝ}
    (ha : StrictMono a) (hc : c (Fin.last d) ≠ 0) :
    ∃ δ > 0, ∃ X > δ, ∀ x ∈ Set.Ioo (0 : ℝ) δ, ∀ y > X,
      fRootCount (genPolySeq d a)
          (fun t ↦ ∑ i : Fin (d + 1), c i * t ^ a i) d (Set.Ioc x y) ≤
          (List.ofFn c).signVariations ∧
        Even ((List.ofFn c).signVariations -
          fRootCount (genPolySeq d a)
            (fun t ↦ ∑ i : Fin (d + 1), c i * t ^ a i) d (Set.Ioc x y)) := by
  obtain ⟨δ, hδ, hsmall⟩ := generalized_polynomial_fDerivSignVar_small ha hc
  obtain ⟨X, hX, hlarge⟩ := generalized_polynomial_fDerivSignVar_large ha hc
  refine ⟨δ, hδ, max X δ + 1, by linarith [le_max_right X δ], fun x hx y hy ↦ ?_⟩
  have hxy : x < y := lt_of_lt_of_le hx.2 (le_trans (le_max_right X δ) (by linarith))
  have hbf := generalized_budan_fourier (genPolySeq_isPositiveSmoothSeq d a)
    (generalized_polynomial_hasFDegree ha hc) (Set.mem_Ioi.mpr hx.1)
    (Set.mem_Ioi.mpr (lt_trans hx.1 hxy)) hxy
  rw [hsmall x hx, hlarge y (lt_of_le_of_lt (le_max_left X δ) (by linarith))] at hbf
  simpa using hbf

end Examples

end BudanFourier
