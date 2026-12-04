module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.BooleanCSPComplexity
public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferHornSolvers

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine `ZMod 2` Polynomial-Time Solver for Boolean CSPs

This module proves polynomial-time solvability (`InP (encodeBoolCSP L) (cspLanguage L)`) for every
affine Boolean constraint language (`IsAffineLang L`) under standard Lean axioms by extracting a
uniform `ZMod 2` linear equation system for each constraint relation and executing polynomial-time
Gaussian elimination over `ZMod 2`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.inP_cspLanguage_of_isAffine`: polynomial-time
  Gaussian elimination solver over `ZMod 2` for affine Boolean CSPs.

## References

- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
- L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and how to use them*, in *The Constraint
  Satisfaction Problem: Complexity and Approximability*, Dagstuhl Follow-Ups **7** (2017), 1–44,
  doi:10.4230/DFU.Vol7.15301.1.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

private def allBoolFuns : (r : ℕ) → List (Fin r → Bool)
  | 0 => [Fin.elim0]
  | r + 1 => (allBoolFuns r).map (Fin.cons false) ++ (allBoolFuns r).map (Fin.cons true)

private lemma mem_allBoolFuns : ∀ {r : ℕ} (f : Fin r → Bool), f ∈ allBoolFuns r
  | 0, f => by
    simp only [allBoolFuns, List.mem_singleton]
    exact funext fun i ↦ Fin.elim0 i
  | r + 1, f => by
    have hcons : f = Fin.cons (f 0) (fun i : Fin r ↦ f i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons]
    simp only [allBoolFuns, List.mem_append, List.mem_map]
    cases f 0
    · exact Or.inl ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩
    · exact Or.inr ⟨fun i ↦ f i.succ, mem_allBoolFuns _, rfl⟩

private lemma computableInPolyTime_any_fixed {α αΓ ι : Type} [Finite αΓ]
    {ea : α → List αΓ} (xs : List ι) (P : ι → α → Bool)
    (hP : ∀ i ∈ xs, ComputableInPolyTime ea encodeBool (P i)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.any fun i ↦ P i x) := by
  induction xs with
  | nil => exact computableInPolyTime_const ea encodeBool false
  | cons i is ih =>
    have hi := hP i (List.mem_cons_self)
    have his := ih fun j hj ↦ hP j (List.mem_cons_of_mem i hj)
    exact (hi.or his).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_xor_bool {α αΓ : Type}
    {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

/-! ### Section 5: `ZMod 2` Affine Dual Extraction and Gaussian Elimination Solver -/

private def bToZ (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bToZ_inj {a b : Bool} (h : bToZ a = bToZ b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma bToZ_xor (a b : Bool) : bToZ (xor a b) = bToZ a + bToZ b := by
  cases a <;> cases b <;> decide

private lemma bToZ_and (a b : Bool) : bToZ (a && b) = bToZ a * bToZ b := by
  cases a <;> cases b <;> decide

private def boolXorDot {r : ℕ} (c x : Fin r → Bool) : Bool :=
  (List.finRange r).foldl (fun acc t ↦ xor acc (c t && x t)) false

private lemma bToZ_boolXorDot {r : ℕ} (c x : Fin r → Bool) :
    bToZ (boolXorDot c x) = ∑ t : Fin r, bToZ (c t) * bToZ (x t) := by
  have hfold : ∀ (l : List (Fin r)) (init : Bool),
      bToZ (l.foldl (fun acc t ↦ xor acc (c t && x t)) init) =
        bToZ init + (l.map fun t ↦ bToZ (c t) * bToZ (x t)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons t ts ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, bToZ_xor, bToZ_and]; ring
  rw [boolXorDot, hfold]
  simp only [bToZ, Bool.false_eq_true, ↓reduceIte, zero_add, ← Fin.sum_univ_def]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_subspace_eqs : ∀ {r : ℕ} (V : Set (Fin r → ZMod 2)),
    0 ∈ V → (∀ u v, u ∈ V → v ∈ V → u + v ∈ V) →
    ∃ eqs : List (Fin r → ZMod 2), ∀ w, w ∈ V ↔ ∀ c ∈ eqs, ∑ t : Fin r, c t * w t = 0
  | 0, _, h0, _ => ⟨[], fun w ↦ by
      have hw : w = 0 := funext fun i ↦ Fin.elim0 i
      subst hw; exact ⟨(fun _ _ hc ↦ by cases hc), fun _ ↦ h0⟩⟩
  | r + 1, V, h0, hadd => by
    let V₀ : Set (Fin r → ZMod 2) := {y | Fin.cons 0 y ∈ V}
    have hV₀_0 : (0 : Fin r → ZMod 2) ∈ V₀ := by
      change Fin.cons 0 0 ∈ V
      convert h0 using 1; ext i; cases i using Fin.cases <;> rfl
    have hV₀_add : ∀ u v, u ∈ V₀ → v ∈ V₀ → u + v ∈ V₀ := fun u v hu hv ↦ by
      change Fin.cons 0 (u + v) ∈ V
      convert hadd _ _ hu hv using 1
      ext i; cases i using Fin.cases <;> simp
    rcases zmod2_subspace_eqs V₀ hV₀_0 hV₀_add with ⟨eqs₀, heqs₀⟩
    by_cases h1 : ∃ y₁ : Fin r → ZMod 2, Fin.cons 1 y₁ ∈ V
    · rcases h1 with ⟨y₁, hy₁⟩
      refine ⟨eqs₀.map fun c₀ ↦ Fin.cons (∑ t : Fin r, c₀ t * y₁ t) c₀, fun w ↦ ?_⟩
      have hwCons : w = Fin.cons (w 0) (fun t : Fin r ↦ w t.succ) := by
        ext i; cases i using Fin.cases <;> rfl
      have h2w : w 0 + w 0 = 0 := CharTwo.add_self_eq_zero (w 0)
      have hequiv : w ∈ V ↔ (fun t ↦ w t.succ + w 0 * y₁ t) ∈ V₀ := by
        rcases zmod2_eq_zero_or_one (w 0) with ha | ha
        · constructor
          · intro hw
            have hcons : Fin.cons 0 (fun t : Fin r ↦ w t.succ + w 0 * y₁ t) = w := by
              ext i; cases i using Fin.cases <;> simp [ha]
            simpa [V₀, hcons] using hw
          · intro hw'
            have hcons : Fin.cons 0 (fun t : Fin r ↦ w t.succ + w 0 * y₁ t) = w := by
              ext i; cases i using Fin.cases <;> simp [ha]
            simpa [V₀, hcons] using hw'
        · constructor
          · intro hw
            have hsum := hadd _ _ hw hy₁
            have hcons : Fin.cons 0 (fun t : Fin r ↦ w t.succ + w 0 * y₁ t) =
                w + Fin.cons 1 y₁ := by
              ext i; cases i using Fin.cases
              · simp only [Fin.cons_zero, Pi.add_apply, ha]
                exact CharTwo.add_self_eq_zero 1 |>.symm
              · simp [ha]
            simpa [V₀, hcons] using hsum
          · intro hw'
            have hsum := hadd _ _ hw' hy₁
            have hcons : w = Fin.cons 0 (fun t : Fin r ↦ w t.succ + w 0 * y₁ t) +
                Fin.cons 1 y₁ := by
              ext i; cases i using Fin.cases
              · simp [ha]
              · simp only [Fin.cons_succ, Pi.add_apply, ha, one_mul, add_assoc]
                rw [CharTwo.add_self_eq_zero, add_zero]
            simpa [V₀, ← hcons] using hsum
      rw [hequiv, heqs₀]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall_congr' fun c₀ ↦ imp_congr_right fun _ ↦ ?_
      have hdot : ∑ i : Fin (r + 1),
          (Fin.cons (∑ t : Fin r, c₀ t * y₁ t) c₀ : Fin (r + 1) → ZMod 2) i * w i =
          ∑ t : Fin r, c₀ t * (w t.succ + w 0 * y₁ t) := by
        rw [Fin.sum_univ_succ, Fin.cons_zero, Finset.sum_mul]
        simp only [Fin.cons_succ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      rw [hdot]
    · refine ⟨Fin.cons 1 0 :: eqs₀.map (Fin.cons 0), fun w ↦ ?_⟩
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
        one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hwCons : w = Fin.cons (w 0) (fun t : Fin r ↦ w t.succ) := by
        ext i; cases i using Fin.cases <;> rfl
      constructor
      · intro hw
        have hw0 : w 0 = 0 := by
          by_contra hnz
          have hw1 : w 0 = 1 := (zmod2_eq_zero_or_one (w 0)).resolve_left hnz
          apply h1; refine ⟨fun t ↦ w t.succ, ?_⟩
          have hceq : Fin.cons 1 (fun t : Fin r ↦ w t.succ) = w := by
            ext i; cases i using Fin.cases <;> simp [hw1]
          rwa [hceq]
        refine ⟨hw0, (heqs₀ _).mp ?_⟩
        change Fin.cons 0 (fun t : Fin r ↦ w t.succ) ∈ V
        rwa [← hw0, ← hwCons]
      · rintro ⟨hw0, hwV₀⟩
        have hw' := (heqs₀ _).mpr hwV₀
        change Fin.cons 0 (fun t : Fin r ↦ w t.succ) ∈ V at hw'
        rwa [← hw0, ← hwCons] at hw'

private def zToB (a : ZMod 2) : Bool := decide (a = 1)

private lemma bToZ_zToB (a : ZMod 2) : bToZ (zToB a) = a := by
  fin_cases a <;> rfl

private lemma zToB_bToZ (b : Bool) : zToB (bToZ b) = b := by
  cases b <;> rfl

private lemma affine_eqs_of_isAffine {r : ℕ} {g : (Fin r → Bool) → Bool}
    (haff : ∀ x y z : Fin r → Bool, g x = true → g y = true → g z = true →
      g (fun t ↦ xor (xor (x t) (y t)) (z t)) = true)
    {x₀ : Fin r → Bool} (hx₀ : g x₀ = true) :
    ∃ eqs : List ((Fin r → Bool) × Bool),
      ∀ x : Fin r → Bool, g x = true ↔ ∀ e ∈ eqs, boolXorDot e.1 x = e.2 := by
  let V : Set (Fin r → ZMod 2) := {v | g (fun t ↦ zToB (bToZ (x₀ t) + v t)) = true}
  have hV0 : (0 : Fin r → ZMod 2) ∈ V := by
    simpa [V, zToB_bToZ] using hx₀
  have hVadd : ∀ u v : Fin r → ZMod 2, u ∈ V → v ∈ V → u + v ∈ V := by
    intro u v hu hv
    let x1 : Fin r → Bool := fun t ↦ zToB (bToZ (x₀ t) + u t)
    let x2 : Fin r → Bool := fun t ↦ zToB (bToZ (x₀ t) + v t)
    have hcomb : (fun t ↦ zToB (bToZ (x₀ t) + (u + v) t)) =
        fun t ↦ xor (xor (x₀ t) (x1 t)) (x2 t) := by
      funext t
      apply bToZ_inj
      simp only [bToZ_zToB, bToZ_xor, x1, x2, Pi.add_apply]
      symm
      calc bToZ (x₀ t) + (bToZ (x₀ t) + u t) + (bToZ (x₀ t) + v t)
          = (bToZ (x₀ t) + bToZ (x₀ t)) + (bToZ (x₀ t) + u t + v t) := by ring
        _ = bToZ (x₀ t) + u t + v t := by rw [CharTwo.add_self_eq_zero, zero_add]
        _ = bToZ (x₀ t) + (u t + v t) := by rw [add_assoc]
    change g (fun t ↦ zToB (bToZ (x₀ t) + (u + v) t)) = true
    rw [hcomb]
    exact haff x₀ x1 x2 hx₀ hu hv
  rcases zmod2_subspace_eqs V hV0 hVadd with ⟨eqsZ, heqsZ⟩
  refine ⟨eqsZ.map fun c ↦ (fun t ↦ zToB (c t), zToB (∑ t : Fin r, c t * bToZ (x₀ t))), fun x ↦ ?_⟩
  have hxV : g x = true ↔ (fun t ↦ bToZ (x t) + bToZ (x₀ t)) ∈ V := by
    have heqx : (fun t ↦ zToB (bToZ (x₀ t) + (bToZ (x t) + bToZ (x₀ t)))) = x := by
      funext t
      rw [add_comm (bToZ (x t)), ← add_assoc, CharTwo.add_self_eq_zero, zero_add, zToB_bToZ]
    change g x = true ↔ g (fun t ↦ zToB (bToZ (x₀ t) + (bToZ (x t) + bToZ (x₀ t)))) = true
    rw [heqx]
  rw [hxV, heqsZ]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  have hdot : ∑ t : Fin r, c t * (bToZ (x t) + bToZ (x₀ t)) = 0 ↔
      boolXorDot (fun t ↦ zToB (c t)) x = zToB (∑ t : Fin r, c t * bToZ (x₀ t)) := by
    have hsum : ∑ t : Fin r, c t * (bToZ (x t) + bToZ (x₀ t)) =
        (∑ t : Fin r, c t * bToZ (x t)) + (∑ t : Fin r, c t * bToZ (x₀ t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ mul_add _ _ _
    have hb : (∑ t : Fin r, c t * bToZ (x t)) + (∑ t : Fin r, c t * bToZ (x₀ t)) = 0 ↔
        ∑ t : Fin r, c t * bToZ (x t) = ∑ t : Fin r, c t * bToZ (x₀ t) := by
      constructor
      · intro h
        have h' := congrArg (· + ∑ t : Fin r, c t * bToZ (x₀ t)) h
        simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h'
        exact h'
      · intro h; rw [h, CharTwo.add_self_eq_zero]
    rw [hsum, hb]
    constructor
    · intro h
      apply bToZ_inj
      rw [bToZ_boolXorDot, bToZ_zToB]
      simpa [bToZ_zToB] using h
    · intro h
      have h' := congrArg bToZ h
      rw [bToZ_boolXorDot, bToZ_zToB] at h'
      simpa [bToZ_zToB] using h'
  exact hdot

private def affUsedBit (_m : ℕ) (st : List Bool) (r : ℕ) : Bool :=
  st.getD r false

private def affMatBit (m n : ℕ) (st : List Bool) (r c : ℕ) : Bool :=
  st.getD (m + r * (n + 1) + c) false

private def affIsFirstPivot (m n : ℕ) (st : List Bool) (col r : ℕ) : Bool :=
  !affUsedBit m st r && affMatBit m n st r col &&
    !((List.range r).any fun r' ↦ !affUsedBit m st r' && affMatBit m n st r' col)

private def affElimStep (m n : ℕ) (col : ℕ) (st : List Bool) : List Bool :=
  (List.range (m + m * (n + 1))).map fun idx ↦
    if idx < m then
      affUsedBit m st idx || affIsFirstPivot m n st col idx
    else
      let pos := idx - m
      let r := pos / (n + 1)
      let c := pos % (n + 1)
      if !affUsedBit m st r && affMatBit m n st r col && !affIsFirstPivot m n st col r then
        xor (affMatBit m n st r c)
          ((List.range m).any fun r₀ ↦ affIsFirstPivot m n st col r₀ && affMatBit m n st r₀ c)
      else affMatBit m n st r c

private lemma length_affElimStep (m n col : ℕ) (st : List Bool) :
    (affElimStep m n col st).length = m + m * (n + 1) := by
  simp [affElimStep]

private lemma affIsFirstPivot_unique {m n col r₁ r₂ : ℕ} {st : List Bool}
    (h1 : affIsFirstPivot m n st col r₁ = true) (h2 : affIsFirstPivot m n st col r₂ = true) :
    r₁ = r₂ := by
  simp only [affIsFirstPivot, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, not_and] at h1 h2
  rcases Nat.lt_trichotomy r₁ r₂ with h | h | h
  · exact False.elim (h2.2 r₁ h (by simpa using h1.1.1) h1.1.2)
  · exact h
  · exact False.elim (h1.2 r₂ h (by simpa using h2.1.1) h2.1.2)

private lemma affIsFirstPivot_exists_le {m n col r : ℕ} {st : List Bool}
    (hused : affUsedBit m st r = false) (hcol : affMatBit m n st r col = true) :
    ∃ r₀ ≤ r, affIsFirstPivot m n st col r₀ = true := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  by_cases hprev : (List.range r).any (fun r' ↦ !affUsedBit m st r' && affMatBit m n st r' col)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hprev
    rcases hprev with ⟨r', hr', hu', hc'⟩
    rcases ih r' hr' hu' hc' with ⟨r₀, hr₀r', hp⟩
    exact ⟨r₀, hr₀r'.trans (Nat.le_of_lt hr'), hp⟩
  · have hpf : (List.range r).any (fun r' ↦ !affUsedBit m st r' && affMatBit m n st r' col) =
        false := Bool.eq_false_iff.mpr hprev
    exact ⟨r, le_rfl, by simp [affIsFirstPivot, hused, hcol, hpf]⟩

private lemma affUsedBit_affElimStep {m n col r : ℕ} (hr : r < m) (st : List Bool) :
    affUsedBit m (affElimStep m n col st) r =
      (affUsedBit m st r || affIsFirstPivot m n st col r) := by
  simp [affUsedBit, affElimStep, List.getD_eq_getElem?_getD,
    show r < m + m * (n + 1) by omega, hr]

private lemma affMatBit_affElimStep {m n col r c : ℕ} (hr : r < m) (hc : c < n + 1)
    (st : List Bool) :
    affMatBit m n (affElimStep m n col st) r c =
      (if !affUsedBit m st r && affMatBit m n st r col && !affIsFirstPivot m n st col r then
        xor (affMatBit m n st r c)
          ((List.range m).any fun r₀ ↦ affIsFirstPivot m n st col r₀ && affMatBit m n st r₀ c)
      else affMatBit m n st r c) := by
  have hpos : r * (n + 1) + c < m * (n + 1) := by
    calc r * (n + 1) + c < r * (n + 1) + (n + 1) := by omega
      _ = (r + 1) * (n + 1) := by ring
      _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hr
  have hlt : m + r * (n + 1) + c < m + m * (n + 1) := by omega
  have hnot : ¬ (m + r * (n + 1) + c < m) := by omega
  have hsub : m + r * (n + 1) + c - m = r * (n + 1) + c := by omega
  have hdiv : (r * (n + 1) + c) / (n + 1) = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : (r * (n + 1) + c) % (n + 1) = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [affMatBit, affElimStep, List.getD_eq_getElem?_getD, hlt, hnot, hsub, hdiv, hmod]

private lemma affRowSat_iff_sol {m n : ℕ} (st : List Bool) (r : ℕ) (x : Fin n → Bool) :
    (boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x = affMatBit m n st r n) ↔
      (∑ c : Fin n, bToZ (affMatBit m n st r c.1) * bToZ (x c)) = bToZ (affMatBit m n st r n) := by
  constructor
  · intro h
    have hz := congrArg bToZ h
    rwa [bToZ_boolXorDot] at hz
  · intro h
    apply bToZ_inj
    rwa [bToZ_boolXorDot]

private lemma affElimStep_preserves_sols (m n col : ℕ) (st : List Bool) (x : Fin n → Bool) :
    (∀ r < m, boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x = affMatBit m n st r n) ↔
      (∀ r < m, boolXorDot (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r c.1) x =
        affMatBit m n (affElimStep m n col st) r n) := by
  by_cases hpiv : ∃ r₀ < m, affIsFirstPivot m n st col r₀ = true
  · rcases hpiv with ⟨r₀, hr₀, hpr₀⟩
    have huniq_all : ∀ c : ℕ,
        ((List.range m).any fun s ↦ affIsFirstPivot m n st col s && affMatBit m n st s c) =
          affMatBit m n st r₀ c := fun c ↦ by
      by_cases hb : affMatBit m n st r₀ c = true
      · rw [hb]; exact List.any_eq_true.mpr ⟨r₀, List.mem_range.mpr hr₀, by simp [hpr₀, hb]⟩
      · have hbf : affMatBit m n st r₀ c = false := Bool.eq_false_iff.mpr hb
        rw [hbf, List.any_eq_false]
        intro s _; by_cases hsr : s = r₀
        · subst hsr; simp [hbf]
        · have hnot : affIsFirstPivot m n st col s = false := Bool.eq_false_iff.mpr fun hps ↦
            hsr (affIsFirstPivot_unique hps hpr₀)
          simp [hnot]
    have hxEq : ∀ (r : ℕ) (hr : r < m)
        (h0 : boolXorDot (fun c : Fin n ↦ affMatBit m n st r₀ c.1) x = affMatBit m n st r₀ n),
        (boolXorDot (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r c.1) x =
          affMatBit m n (affElimStep m n col st) r n) ↔
        (boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x = affMatBit m n st r n) := by
      intro r hr h0
      rw [affRowSat_iff_sol, affRowSat_iff_sol]
      have h0z := (affRowSat_iff_sol st r₀ x).mp h0
      by_cases hcond : !affUsedBit m st r && affMatBit m n st r col && !affIsFirstPivot m n st col r
      · have hlhs :
            (∑ c : Fin n, bToZ (affMatBit m n (affElimStep m n col st) r c.1) * bToZ (x c)) =
            (∑ c : Fin n, bToZ (affMatBit m n st r c.1) * bToZ (x c)) +
              (∑ c : Fin n, bToZ (affMatBit m n st r₀ c.1) * bToZ (x c)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [affMatBit_affElimStep hr (by omega)]
          simp only [hcond, ↓reduceIte, huniq_all c.1, bToZ_xor]
          ring
        have hrhs : bToZ (affMatBit m n (affElimStep m n col st) r n) =
            bToZ (affMatBit m n st r n) + bToZ (affMatBit m n st r₀ n) := by
          rw [affMatBit_affElimStep hr (by omega)]
          simp only [hcond, ↓reduceIte, huniq_all n, bToZ_xor]
        rw [hlhs, hrhs, h0z]
        exact ⟨fun h ↦ add_right_cancel h, fun h ↦ congrArg (· + bToZ (affMatBit m n st r₀ n)) h⟩
      · have hcf : (!affUsedBit m st r && affMatBit m n st r col &&
            !affIsFirstPivot m n st col r) = false := Bool.eq_false_iff.mpr hcond
        have hlhs :
            (∑ c : Fin n, bToZ (affMatBit m n (affElimStep m n col st) r c.1) * bToZ (x c)) =
            ∑ c : Fin n, bToZ (affMatBit m n st r c.1) * bToZ (x c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [affMatBit_affElimStep hr (by omega)]
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hrhs :
            bToZ (affMatBit m n (affElimStep m n col st) r n) = bToZ (affMatBit m n st r n) := by
          rw [affMatBit_affElimStep hr (by omega)]
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rw [hlhs, hrhs]
    constructor
    · intro h r hr; exact (hxEq r hr (h r₀ hr₀)).mpr (h r hr)
    · intro h
      have hr₀Fix : boolXorDot (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r₀ c.1) x =
          affMatBit m n (affElimStep m n col st) r₀ n := h r₀ hr₀
      have h0 : boolXorDot (fun c : Fin n ↦ affMatBit m n st r₀ c.1) x = affMatBit m n st r₀ n := by
        have hcf : (!affUsedBit m st r₀ && affMatBit m n st r₀ col &&
            !affIsFirstPivot m n st col r₀) = false := by simp [hpr₀]
        have hlhs : (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r₀ c.1) =
            fun c : Fin n ↦ affMatBit m n st r₀ c.1 := funext fun c ↦ by
          rw [affMatBit_affElimStep hr₀ (by omega)]
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hrhs : affMatBit m n (affElimStep m n col st) r₀ n = affMatBit m n st r₀ n := by
          rw [affMatBit_affElimStep hr₀ (by omega)]
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        simpa [hlhs, hrhs] using hr₀Fix
      intro r hr; exact (hxEq r hr h0).mp (h r hr)
  · push Not at hpiv
    have hnoop : ∀ r < m, ∀ c < n + 1,
        affMatBit m n (affElimStep m n col st) r c = affMatBit m n st r c := fun r hr c hc ↦ by
      rw [affMatBit_affElimStep hr hc]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases affIsFirstPivot_exists_le hcond.1.1 hcond.1.2 with ⟨r₀, hr₀r, hp⟩
        exact False.elim (hpiv r₀ (lt_of_le_of_lt hr₀r hr) hp)
      · rfl
    constructor
    · intro h r hr
      have hl : (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r c.1) =
          fun c : Fin n ↦ affMatBit m n st r c.1 := funext fun c ↦ hnoop r hr c.1 (by omega)
      rw [hl, hnoop r hr n (by omega)]
      exact h r hr
    · intro h r hr
      have hl : (fun c : Fin n ↦ affMatBit m n (affElimStep m n col st) r c.1) =
          fun c : Fin n ↦ affMatBit m n st r c.1 := funext fun c ↦ hnoop r hr c.1 (by omega)
      have h' := h r hr
      rwa [hl, hnoop r hr n (by omega)] at h'

private lemma boolXorDot_update_eq {n : ℕ} (row : Fin n → Bool) (x : Fin n → Bool) (k : Fin n)
    (b : Bool) :
    boolXorDot row (Function.update x k b) =
      xor (boolXorDot row x) (row k && xor (x k) b) := by
  apply bToZ_inj
  rw [bToZ_boolXorDot, bToZ_xor, bToZ_boolXorDot, bToZ_and, bToZ_xor]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  rw [← Finset.add_sum_erase Finset.univ (fun t ↦ bToZ (row t) * bToZ (x t)) (Finset.mem_univ k)]
  have hrest : (∑ t ∈ Finset.univ.erase k, bToZ (row t) * bToZ (Function.update x k b t)) =
      ∑ t ∈ Finset.univ.erase k, bToZ (row t) * bToZ (x t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne : t ≠ k := (Finset.mem_erase.mp ht).1
    simp [Function.update_of_ne hne]
  rw [hrest, Function.update_self]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

private lemma exists_sol_of_echelon {m n : ℕ} (st : List Bool)
    (hUnused : ∀ r < m, affUsedBit m st r = false → ∀ c < n, affMatBit m n st r c = false)
    (hpiv : ∀ r < m, affUsedBit m st r = true →
      ∃ p < n, affMatBit m n st r p = true ∧ (∀ c < p, affMatBit m n st r c = false) ∧
        ∀ r' < m, affUsedBit m st r' = true → r' ≠ r → affMatBit m n st r' p = false →
          True)
    (hpivInj : ∀ r₁ r₂, r₁ < m → r₂ < m → affUsedBit m st r₁ = true → affUsedBit m st r₂ = true →
      ∀ p₁ p₂, p₁ < n → p₂ < n →
        affMatBit m n st r₁ p₁ = true → (∀ c < p₁, affMatBit m n st r₁ c = false) →
        affMatBit m n st r₂ p₂ = true → (∀ c < p₂, affMatBit m n st r₂ c = false) →
        p₁ = p₂ → r₁ = r₂)
    (hRhsZero : ∀ r < m, affUsedBit m st r = false → affMatBit m n st r n = false) :
    ∃ x : Fin n → Bool,
      ∀ r < m, boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x = affMatBit m n st r n := by
  classical
  have hpSpec : ∀ r : ℕ, ∃ p : ℕ, r < m → affUsedBit m st r = true →
      p < n ∧ affMatBit m n st r p = true ∧ ∀ c < p, affMatBit m n st r c = false := by
    intro r
    by_cases h : r < m ∧ affUsedBit m st r = true
    · rcases hpiv r h.1 h.2 with ⟨p, hpn, htp, hlt, _⟩
      exact ⟨p, fun _ _ ↦ ⟨hpn, htp, hlt⟩⟩
    · exact ⟨0, fun h1 h2 ↦ False.elim (h ⟨h1, h2⟩)⟩
  choose pcol hpcol using hpSpec
  have hback : ∀ d ≤ n, ∃ x : Fin n → Bool,
      ∀ r < m, affUsedBit m st r = true → n - d ≤ pcol r →
        boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x = affMatBit m n st r n := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ ↦ false, fun r hr hu hp ↦ ?_⟩
      have hlt := (hpcol r hr hu).1
      omega
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨x', hx'⟩
      let k : ℕ := n - (d + 1)
      have hkn : k < n := by omega
      by_cases hex : ∃ r₀ < m, affUsedBit m st r₀ = true ∧ pcol r₀ = k
      · rcases hex with ⟨r₀, hr₀, hu₀, hpr₀⟩
        let diff := xor (boolXorDot (fun c : Fin n ↦ affMatBit m n st r₀ c.1) x')
          (affMatBit m n st r₀ n)
        let kFin : Fin n := ⟨k, hkn⟩
        let x := Function.update x' kFin (xor (x' kFin) diff)
        refine ⟨x, fun r hr hu hle ↦ ?_⟩
        rw [boolXorDot_update_eq _ x' kFin]
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          have hk1 : affMatBit m n st r k = true := hpr₀ ▸ (hpcol r hr hu).2.1
          simp only [hk1, Bool.true_and, kFin, diff]
          cases x' kFin <;> cases boolXorDot (fun c : Fin n ↦ affMatBit m n st r c.1) x' <;>
            cases affMatBit m n st r n <;> rfl
        · have hne : pcol r ≠ k := fun hpeq ↦ hrr₀ (hpivInj r r₀ hr hr₀ hu hu₀ (pcol r) (pcol r₀)
            (hpcol r hr hu).1 (hpcol r₀ hr₀ hu₀).1 (hpcol r hr hu).2.1 (hpcol r hr hu).2.2
            (hpcol r₀ hr₀ hu₀).2.1 (hpcol r₀ hr₀ hu₀).2.2 (hpeq.trans hpr₀.symm))
          have hgt : k < pcol r := by omega
          have hnd : n - d ≤ pcol r := by omega
          have hz : affMatBit m n st r k = false := (hpcol r hr hu).2.2 k hgt
          simp only [kFin, hz, Bool.false_and, Bool.xor_false]
          exact hx' r hr hu hnd
      · refine ⟨x', fun r hr hu hle ↦ ?_⟩
        have hne : pcol r ≠ k := fun hpeq ↦ hex ⟨r, hr, hu, hpeq⟩
        exact hx' r hr hu (by omega)
  rcases hback n le_rfl with ⟨x, hx⟩
  refine ⟨x, fun r hr ↦ ?_⟩
  by_cases hu : affUsedBit m st r = true
  · exact hx r hr hu (by omega)
  · have huf : affUsedBit m st r = false := Bool.eq_false_iff.mpr hu
    have hzero : (fun c : Fin n ↦ affMatBit m n st r c.1) = fun _ ↦ false :=
      funext fun c ↦ hUnused r hr huf c.1 c.isLt
    have hrhs : affMatBit m n st r n = false := hRhsZero r hr huf
    rw [hzero, hrhs]
    apply bToZ_inj
    rw [bToZ_boolXorDot]
    simp [bToZ]

private lemma computableInPolyTime_affElimStep {L : BoolCSPLang} (m_fn : BoolCSPInstance L → ℕ)
    (hm_fn : ComputableInPolyTime (encodeBoolCSP L) unaryUnit m_fn) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : (BoolCSPInstance L × ℕ) × List Bool ↦
        affElimStep (m_fn q.1.1) q.1.1.numVars q.1.2 q.2) := by
  let enc :=
    encodeProdList (encodeProdList (encodeBoolCSP L) unaryUnit) (id : List Bool → List Bool)
  have hΦ : ComputableInPolyTime enc (encodeBoolCSP L) (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hm := hΦ.comp hm_fn
  have hn := hΦ.comp (computableInPolyTime_numVars_csp L)
  have hn1 := (hn.prodMk (computableInPolyTime_const enc unaryUnit 1)).comp
    computableInPolyTime_add_unary
  have hlen := (hm.prodMk ((hm.prodMk hn1).comp computableInPolyTime_mul_unary)).comp
    computableInPolyTime_add_unary
  refine (hlen.build_bool_list (f := fun p ↦
    let m := m_fn p.1.1.1
    let n := p.1.1.1.numVars
    let col := p.1.1.2
    let st := p.1.2
    if decide (p.2 < m) then affUsedBit m st p.2 || affIsFirstPivot m n st col p.2
    else
      let pos := p.2 - m
      let r := pos / (n + 1)
      let c := pos % (n + 1)
      if !affUsedBit m st r && affMatBit m n st r col && !affIsFirstPivot m n st col r then
        xor (affMatBit m n st r c)
          ((List.range m).any fun r₀ ↦ affIsFirstPivot m n st col r₀ && affMatBit m n st r₀ c)
      else affMatBit m n st r c) ?_).of_eq fun _ ↦ by
    dsimp only [affElimStep, Function.comp_apply]
    exact List.map_congr_left fun _ _ ↦ by simp only [decide_eq_true_eq]
  let enc' := encodeProdList enc unaryUnit
  have hm' := (computableInPolyTime_fst enc unaryUnit).comp hm
  have hn1' := (computableInPolyTime_fst enc unaryUnit).comp hn1
  have hcol' : ComputableInPolyTime enc' unaryUnit (fun p ↦ p.1.1.2) :=
    (computableInPolyTime_fst _ _).comp ((computableInPolyTime_fst _ _).comp
      (computableInPolyTime_snd _ _))
  have hst' : ComputableInPolyTime enc' (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hidx' := computableInPolyTime_snd enc unaryUnit
  have hMat : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      (stFn : α → List Bool) (hst : ComputableInPolyTime ea (id : List Bool → List Bool) stFn)
      (mFn n1Fn rFn cFn : α → ℕ)
      (hmF : ComputableInPolyTime ea unaryUnit mFn)
      (hn1F : ComputableInPolyTime ea unaryUnit n1Fn)
      (hrF : ComputableInPolyTime ea unaryUnit rFn)
      (hcF : ComputableInPolyTime ea unaryUnit cFn),
      ComputableInPolyTime ea encodeBool
        (fun a ↦ (stFn a).getD (mFn a + rFn a * n1Fn a + cFn a) false) :=
    fun stFn hst mFn n1Fn rFn cFn hmF hn1F hrF hcF ↦
      (hst.prodMk ((((hmF.prodMk ((hrF.prodMk hn1F).comp computableInPolyTime_mul_unary)).comp
        computableInPolyTime_add_unary).prodMk hcF).comp computableInPolyTime_add_unary)).comp
        computableInPolyTime_list_getD
  have hFstPiv : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      (stFn : α → List Bool) (hst : ComputableInPolyTime ea (id : List Bool → List Bool) stFn)
      (mFn n1Fn colFn rFn : α → ℕ)
      (hmF : ComputableInPolyTime ea unaryUnit mFn)
      (hn1F : ComputableInPolyTime ea unaryUnit n1Fn)
      (hcolF : ComputableInPolyTime ea unaryUnit colFn)
      (hrF : ComputableInPolyTime ea unaryUnit rFn),
      ComputableInPolyTime ea encodeBool
        (fun a ↦ !(stFn a).getD (rFn a) false &&
          (stFn a).getD (mFn a + rFn a * n1Fn a + colFn a) false &&
          !((List.range (rFn a)).any fun r' ↦
            !(stFn a).getD r' false && (stFn a).getD (mFn a + r' * n1Fn a + colFn a) false)) := by
    intro α αΓ _ ea stFn hst mFn n1Fn colFn rFn hmF hn1F hcolF hrF
    have hA := ((hst.prodMk hrF).comp computableInPolyTime_list_getD).not
    have hB := hMat stFn hst mFn n1Fn rFn colFn hmF hn1F hrF hcolF
    have hC : ComputableInPolyTime ea encodeBool
        (fun a ↦ (List.range (rFn a)).any fun r' ↦
          !(stFn a).getD r' false && (stFn a).getD (mFn a + r' * n1Fn a + colFn a) false) := by
      refine (hrF.exists_lt (P := fun q ↦
          !(stFn q.1).getD q.2 false &&
            (stFn q.1).getD (mFn q.1 + q.2 * n1Fn q.1 + colFn q.1) false) ?_).of_eq fun _ ↦ rfl
      have hstP := (computableInPolyTime_fst ea unaryUnit).comp hst
      have hmP := (computableInPolyTime_fst ea unaryUnit).comp hmF
      have hn1P := (computableInPolyTime_fst ea unaryUnit).comp hn1F
      have hcolP := (computableInPolyTime_fst ea unaryUnit).comp hcolF
      have hrP := computableInPolyTime_snd ea unaryUnit
      exact ((hstP.prodMk hrP).comp computableInPolyTime_list_getD).not.and
        (hMat _ hstP _ _ _ _ hmP hn1P hrP hcolP)
    exact (hA.and hB).and hC.not
  have hlt := (hidx'.prodMk hm').comp computableInPolyTime_lt_unary
  have hbr1 : ComputableInPolyTime enc' encodeBool
      (fun p ↦ affUsedBit (m_fn p.1.1.1) p.1.2 p.2 ||
        affIsFirstPivot (m_fn p.1.1.1) p.1.1.1.numVars p.1.2 p.1.1.2 p.2) := by
    have h1 := (hst'.prodMk hidx').comp computableInPolyTime_list_getD
    have h2 := hFstPiv _ hst' _ _ _ _ hm' hn1' hcol' hidx'
    exact (h1.or h2).of_eq fun _ ↦ rfl
  have hpos := (hidx'.prodMk hm').comp computableInPolyTime_sub_unary
  have hr := (hpos.prodMk hn1').comp computableInPolyTime_div_unary
  have hc := (hpos.prodMk hn1').comp computableInPolyTime_mod_unary
  have hcond : ComputableInPolyTime enc' encodeBool (fun p ↦
      !affUsedBit (m_fn p.1.1.1) p.1.2 ((p.2 - m_fn p.1.1.1) / (p.1.1.1.numVars + 1)) &&
      affMatBit (m_fn p.1.1.1) p.1.1.1.numVars p.1.2
        ((p.2 - m_fn p.1.1.1) / (p.1.1.1.numVars + 1)) p.1.1.2 &&
      !affIsFirstPivot (m_fn p.1.1.1) p.1.1.1.numVars p.1.2 p.1.1.2
        ((p.2 - m_fn p.1.1.1) / (p.1.1.1.numVars + 1))) := by
    refine ((((hst'.prodMk hr).comp computableInPolyTime_list_getD).not.and
      (hMat _ hst' _ _ _ _ hm' hn1' hr hcol')).and
      ((hFstPiv _ hst' _ _ _ _ hm' hn1' hcol' hr).not)).of_eq fun _ ↦ by
      dsimp only [Function.comp_apply, affUsedBit, affMatBit, affIsFirstPivot]
  have hmatOrig : ComputableInPolyTime enc' encodeBool (fun p ↦
      affMatBit (m_fn p.1.1.1) p.1.1.1.numVars p.1.2
        ((p.2 - m_fn p.1.1.1) / (p.1.1.1.numVars + 1))
        ((p.2 - m_fn p.1.1.1) % (p.1.1.1.numVars + 1))) :=
    (hMat _ hst' _ _ _ _ hm' hn1' hr hc).of_eq fun _ ↦ rfl
  have hanyPiv : ComputableInPolyTime enc' encodeBool (fun p ↦
      (List.range (m_fn p.1.1.1)).any fun r₀ ↦
        affIsFirstPivot (m_fn p.1.1.1) p.1.1.1.numVars p.1.2 p.1.1.2 r₀ &&
          affMatBit (m_fn p.1.1.1) p.1.1.1.numVars p.1.2 r₀
            ((p.2 - m_fn p.1.1.1) % (p.1.1.1.numVars + 1))) := by
    refine (hm'.exists_lt (P := fun q ↦
        affIsFirstPivot (m_fn q.1.1.1.1) q.1.1.1.1.numVars q.1.1.2 q.1.1.1.2 q.2 &&
          affMatBit (m_fn q.1.1.1.1) q.1.1.1.1.numVars q.1.1.2 q.2
            ((q.1.2 - m_fn q.1.1.1.1) % (q.1.1.1.1.numVars + 1))) ?_).of_eq fun _ ↦ rfl
    have hstP := (computableInPolyTime_fst enc' unaryUnit).comp hst'
    have hmP := (computableInPolyTime_fst enc' unaryUnit).comp hm'
    have hn1P := (computableInPolyTime_fst enc' unaryUnit).comp hn1'
    have hcolP := (computableInPolyTime_fst enc' unaryUnit).comp hcol'
    have hcP := (computableInPolyTime_fst enc' unaryUnit).comp hc
    have hr0 := computableInPolyTime_snd enc' unaryUnit
    exact (hFstPiv _ hstP _ _ _ _ hmP hn1P hcolP hr0).and (hMat _ hstP _ _ _ _ hmP hn1P hr0 hcP)
  have hbr2 := hcond.ite (computableInPolyTime_xor_bool hmatOrig hanyPiv) hmatOrig
  exact (hlt.ite hbr1 hbr2).of_eq fun _ ↦ by
    dsimp only [Function.comp_apply]

private lemma any_range_decide_and (n q : ℕ) (f : ℕ → Bool) :
    (List.range n).any (fun q₀ ↦ decide (q = q₀) && f q₀) =
      if q < n then f q else false := by
  by_cases hq : q < n
  · simp only [hq, ↓reduceIte]
    cases hf : f q
    · rw [List.any_eq_false]
      intro q₀ _
      by_cases heq : q = q₀
      · subst heq; simp [hf]
      · simp [heq]
    · rw [List.any_eq_true]
      exact ⟨q, List.mem_range.mpr hq, by simp [hf]⟩
  · simp only [hq, ↓reduceIte, List.any_eq_false, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, not_and]
    intro q₀ hmem heq; subst heq; exact False.elim (hq hmem)

private def affInitMatEntry (L : BoolCSPLang) (M : ℕ)
    (eqCoeff : (i : Fin L.length) → ℕ → Fin L[i].1 → Bool)
    (Φ : BoolCSPInstance L) (r c : ℕ) : Bool :=
  (List.finRange L.length).any fun i ↦
    decide (Φ.clauseRelIdx (r / M) = i.1) &&
      (List.finRange L[i].1).foldl (fun b t ↦
        xor b (decide (Φ.clauseArg (r / M) t.1 = c) && eqCoeff i (r % M) t)) false

private def affInitMatRhs (L : BoolCSPLang) (M : ℕ)
    (eqRhs : Fin L.length → ℕ → Bool) (Φ : BoolCSPInstance L) (r : ℕ) : Bool :=
  (List.finRange L.length).any fun i ↦
    decide (Φ.clauseRelIdx (r / M) = i.1) && eqRhs i (r % M)

private def affInit (L : BoolCSPLang) (M : ℕ)
    (eqCoeff : (i : Fin L.length) → ℕ → Fin L[i].1 → Bool)
    (eqRhs : Fin L.length → ℕ → Bool) (Φ : BoolCSPInstance L) : List Bool :=
  let m := Φ.clauses.length * M
  let n := Φ.numVars
  (List.range (m + m * (n + 1))).map fun idx ↦
    if idx < m then false
    else
      let pos := idx - m
      let r := pos / (n + 1)
      let c := pos % (n + 1)
      if c = n then affInitMatRhs L M eqRhs Φ r else affInitMatEntry L M eqCoeff Φ r c

private lemma computableInPolyTime_affEqLookup {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (len : ℕ) (f : ℕ → Bool) (hf0 : ∀ q, ¬ (q < len) → f q = false)
    {qFn : α → ℕ} (hqFn : ComputableInPolyTime ea unaryUnit qFn) :
    ComputableInPolyTime ea encodeBool (fun a ↦ f (qFn a)) := by
  refine (computableInPolyTime_any_fixed (List.range len)
    (fun q₀ a ↦ decide (qFn a = q₀) && f q₀) fun q₀ _ ↦ ?_).of_eq fun a ↦ ?_
  · exact ((hqFn.prodMk (computableInPolyTime_const ea unaryUnit q₀)).comp
      computableInPolyTime_eq_unary).and (computableInPolyTime_const ea encodeBool (f q₀))
  · rw [any_range_decide_and]
    by_cases hq : qFn a < len
    · simp [hq]
    · simp [hq, hf0 _ hq]

private lemma computableInPolyTime_affClauseFold {L : BoolCSPLang}
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (ΦFn : α → BoolCSPInstance L) (hΦ : ComputableInPolyTime ea (encodeBoolCSP L) ΦFn)
    (jFn : α → ℕ) (hjFn : ComputableInPolyTime ea unaryUnit jFn)
    (cFn : α → ℕ) (hcFn : ComputableInPolyTime ea unaryUnit cFn)
    (qFn : α → ℕ) (hqFn : ComputableInPolyTime ea unaryUnit qFn)
    (i : Fin L.length) (len : ℕ)
    (eqC : ℕ → Fin L[i].1 → Bool) (heqC0 : ∀ q t, ¬ (q < len) → eqC q t = false)
    (ts : List (Fin L[i].1)) :
    ComputableInPolyTime ea encodeBool (fun a ↦
      ts.foldl (fun b t ↦
        xor b (decide ((ΦFn a).clauseArg (jFn a) t.1 = cFn a) && eqC (qFn a) t)) false) := by
  suffices h : ∀ (initB : α → Bool), ComputableInPolyTime ea encodeBool initB →
      ComputableInPolyTime ea encodeBool (fun a ↦
        ts.foldl (fun b t ↦
          xor b (decide ((ΦFn a).clauseArg (jFn a) t.1 = cFn a) && eqC (qFn a) t)) (initB a)) from
    h (fun _ ↦ false) (computableInPolyTime_const ea encodeBool false)
  induction ts with
  | nil => intro initB hB; exact hB
  | cons t ts ih =>
    intro initB hB
    refine ih (fun a ↦ xor (initB a)
      (decide ((ΦFn a).clauseArg (jFn a) t.1 = cFn a) && eqC (qFn a) t)) ?_
    have hargt := (hΦ.prodMk hjFn).comp (computableInPolyTime_clauseArg L t.1)
    have heqc := (hargt.prodMk hcFn).comp computableInPolyTime_eq_unary
    have hcoeff := computableInPolyTime_affEqLookup len (fun q ↦ eqC q t)
      (fun q hq ↦ heqC0 q t hq) hqFn
    exact computableInPolyTime_xor_bool hB (heqc.and hcoeff)

private lemma computableInPolyTime_affInit (L : BoolCSPLang) (M : ℕ)
    (eqLen : Fin L.length → ℕ)
    (eqCoeff : (i : Fin L.length) → ℕ → Fin L[i].1 → Bool)
    (eqRhs : Fin L.length → ℕ → Bool)
    (heqCoeff0 : ∀ i q t, ¬ (q < eqLen i) → eqCoeff i q t = false)
    (heqRhs0 : ∀ i q, ¬ (q < eqLen i) → eqRhs i q = false) :
    ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool)
      (affInit L M eqCoeff eqRhs) := by
  have hm := ((computableInPolyTime_numClauses_csp L).prodMk
    (computableInPolyTime_const (encodeBoolCSP L) unaryUnit M)).comp
    computableInPolyTime_mul_unary
  have hn := computableInPolyTime_numVars_csp L
  have hn1 := (hn.prodMk (computableInPolyTime_const (encodeBoolCSP L) unaryUnit 1)).comp
    computableInPolyTime_add_unary
  have hlen := (hm.prodMk ((hm.prodMk hn1).comp computableInPolyTime_mul_unary)).comp
    computableInPolyTime_add_unary
  refine (hlen.build_bool_list (f := fun p ↦
    let m := p.1.clauses.length * M
    let n := p.1.numVars
    if decide (p.2 < m) then false
    else
      let pos := p.2 - m
      let r := pos / (n + 1)
      let c := pos % (n + 1)
      if decide (c = n) then affInitMatRhs L M eqRhs p.1 r
      else affInitMatEntry L M eqCoeff p.1 r c) ?_).of_eq fun _ ↦ by
    dsimp only [affInit, Function.comp_apply]
    exact List.map_congr_left fun _ _ ↦ by simp only [decide_eq_true_eq]
  let enc := encodeProdList (encodeBoolCSP L) unaryUnit
  have hΦ := computableInPolyTime_fst (encodeBoolCSP L) unaryUnit
  have hm' := hΦ.comp hm
  have hn' := hΦ.comp hn
  have hn1' := hΦ.comp hn1
  have hidx := computableInPolyTime_snd (encodeBoolCSP L) unaryUnit
  have hpos := (hidx.prodMk hm').comp computableInPolyTime_sub_unary
  have hr := (hpos.prodMk hn1').comp computableInPolyTime_div_unary
  have hc := (hpos.prodMk hn1').comp computableInPolyTime_mod_unary
  have hj := (hr.prodMk (computableInPolyTime_const enc unaryUnit M)).comp
    computableInPolyTime_div_unary
  have hq := (hr.prodMk (computableInPolyTime_const enc unaryUnit M)).comp
    computableInPolyTime_mod_unary
  have hrel := (hΦ.prodMk hj).comp (computableInPolyTime_clauseRelIdx L)
  have hrhs : ComputableInPolyTime enc encodeBool (fun p ↦
      affInitMatRhs L M eqRhs p.1 ((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1))) := by
    refine (computableInPolyTime_any_fixed (List.finRange L.length) (fun i p ↦
        decide (p.1.clauseRelIdx (((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1)) / M) =
          i.1) &&
        eqRhs i (((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1)) % M))
        fun i _ ↦ ?_).of_eq fun _ ↦ by
      dsimp only [affInitMatRhs]
    have heqi := (hrel.prodMk (computableInPolyTime_const enc unaryUnit i.1)).comp
      computableInPolyTime_eq_unary
    have heqQ := computableInPolyTime_affEqLookup (eqLen i) (eqRhs i) (heqRhs0 i) hq
    exact heqi.and heqQ
  have hentry : ComputableInPolyTime enc encodeBool (fun p ↦
      affInitMatEntry L M eqCoeff p.1 ((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1))
        ((p.2 - p.1.clauses.length * M) % (p.1.numVars + 1))) := by
    refine (computableInPolyTime_any_fixed (List.finRange L.length) (fun i p ↦
        decide (p.1.clauseRelIdx (((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1)) / M) =
          i.1) &&
        (List.finRange L[i].1).foldl (fun b t ↦
          xor b (decide (p.1.clauseArg (((p.2 - p.1.clauses.length * M) /
            (p.1.numVars + 1)) / M) t.1 = (p.2 - p.1.clauses.length * M) % (p.1.numVars + 1)) &&
            eqCoeff i (((p.2 - p.1.clauses.length * M) / (p.1.numVars + 1)) % M) t)) false)
        fun i _ ↦ ?_).of_eq fun _ ↦ by
      dsimp only [affInitMatEntry]
    have heqi := (hrel.prodMk (computableInPolyTime_const enc unaryUnit i.1)).comp
      computableInPolyTime_eq_unary
    have hfold := computableInPolyTime_affClauseFold Prod.fst hΦ _ hj _ hc _ hq
      i (eqLen i) (eqCoeff i) (heqCoeff0 i) (List.finRange L[i].1)
    exact heqi.and hfold
  have hlt := (hidx.prodMk hm').comp computableInPolyTime_lt_unary
  have heqc := (hc.prodMk hn').comp computableInPolyTime_eq_unary
  exact (hlt.ite (computableInPolyTime_const enc encodeBool false) (heqc.ite hrhs hentry)).of_eq
    fun _ ↦ rfl

/-- Polynomial-time solvability for affine constraint languages (`IsAffineLang L`). -/
theorem inP_cspLanguage_of_isAffine {L : BoolCSPLang} (hL : IsAffineLang L) :
    InP (encodeBoolCSP L) (cspLanguage L) := by
  classical
  have hEqSpec : ∀ i : Fin L.length, ∃ eqs : List ((Fin L[i].1 → Bool) × Bool),
      (∃ x : Fin L[i].1 → Bool, L[i].2 x = true) →
        ∀ x : Fin L[i].1 → Bool, L[i].2 x = true ↔ ∀ e ∈ eqs, boolXorDot e.1 x = e.2 := by
    intro i
    by_cases hne : ∃ x : Fin L[i].1 → Bool, L[i].2 x = true
    · rcases hne with ⟨x₀, hx₀⟩
      rcases affine_eqs_of_isAffine ((isAffineLang_iff.mp hL) L[i] (List.getElem_mem i.isLt))
        hx₀ with ⟨eqs, heqs⟩
      exact ⟨eqs, fun _ ↦ heqs⟩
    · exact ⟨[], fun h ↦ False.elim (hne h)⟩
  choose rawEqs hrawEqs using hEqSpec
  let M : ℕ := 1 + (List.finRange L.length).foldr (fun i acc ↦ max (rawEqs i).length acc) 0
  have hMpos : 0 < M := by dsimp [M]; omega
  let eqCoeff (i : Fin L.length) (q : ℕ) (t : Fin L[i].1) : Bool :=
    if hq : q < (rawEqs i).length then ((rawEqs i)[q]'hq).1 t else false
  let eqRhs (i : Fin L.length) (q : ℕ) : Bool :=
    if hq : q < (rawEqs i).length then ((rawEqs i)[q]'hq).2 else false
  let initMatEntry := affInitMatEntry L M eqCoeff
  let initMatRhs := affInitMatRhs L M eqRhs
  let init := affInit L M eqCoeff eqRhs
  let finalState (Φ : BoolCSPInstance L) : List Bool :=
    iterUnary (fun q ↦ affElimStep (q.1.1.clauses.length * M) q.1.1.numVars q.1.2 q.2)
      init Φ Φ.numVars
  let decider (Φ : BoolCSPInstance L) : Bool :=
    ((List.range Φ.clauses.length).all fun j ↦
      (List.finRange L.length).any fun i ↦
        decide (Φ.clauseRelIdx j = i.1) && (allBoolFuns L[i].1).any L[i].2) &&
    (List.range (Φ.clauses.length * M)).all fun r ↦
      let st := finalState Φ
      let m := Φ.clauses.length * M
      affUsedBit m st r || !(affMatBit m Φ.numVars st r Φ.numVars)
  have hMle : ∀ i : Fin L.length, (rawEqs i).length ≤ M := by
    intro i
    suffices h : ∀ (l : List (Fin L.length)), i ∈ l →
        (rawEqs i).length ≤ l.foldr (fun j acc ↦ max (rawEqs j).length acc) 0 by
      exact (h (List.finRange L.length) (List.mem_finRange i)).trans (Nat.le_add_left _ 1)
    intro l hl; induction l with
    | nil => cases hl
    | cons a as ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hm
      · exact le_max_left _ _
      · exact (ih hm).trans (le_max_right _ _)
  have hinit_poly : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool) init :=
    computableInPolyTime_affInit L M (fun i ↦ (rawEqs i).length) eqCoeff eqRhs
      (fun i q t hq ↦ by simp [eqCoeff, hq]) (fun i q hq ↦ by simp [eqRhs, hq])
  have hm_poly : ComputableInPolyTime (encodeBoolCSP L) unaryUnit (fun Φ ↦ Φ.clauses.length * M) :=
    ((computableInPolyTime_numClauses_csp L).prodMk
      (computableInPolyTime_const (encodeBoolCSP L) unaryUnit M)).comp
      computableInPolyTime_mul_unary
  have hstep_poly := computableInPolyTime_affElimStep (fun Φ ↦ Φ.clauses.length * M) hm_poly
  have hfinal_poly : ComputableInPolyTime (encodeBoolCSP L) (id : List Bool → List Bool)
      finalState := by
    have hSlen : ∃ S : Polynomial ℕ, ∀ Φ,
        Φ.clauses.length * M + Φ.clauses.length * M * (Φ.numVars + 1) ≤
          S.eval (encodeBoolCSP L Φ).length := by
      refine ⟨Polynomial.C (M * M + 2 * M) * Polynomial.X * Polynomial.X +
          Polynomial.C (2 * M) * Polynomial.X, fun Φ ↦ ?_⟩
      have hn : Φ.numVars ≤ (encodeBoolCSP L Φ).length := length_encodeBoolCSP_ge_vars L Φ
      have hcl : Φ.clauses.length ≤ (encodeBoolCSP L Φ).length := by
        have h1 : (encodeBoolCSP L Φ).length ≥ Φ.clauses.length + 1 := by
          rw [encodeBoolCSP_def]
          simp only [List.length_append, length_encodeUnaryNat]
          omega
        omega
      let N := (encodeBoolCSP L Φ).length
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      calc Φ.clauses.length * M + Φ.clauses.length * M * (Φ.numVars + 1)
          ≤ N * M + N * M * (N + 1) := by gcongr
        _ = M * N * N + 2 * M * N := by ring
        _ ≤ (M * M + 2 * M) * N * N + 2 * M * N := by
            have hM1 : M ≤ M * M + 2 * M := by
              rw [show M * M + 2 * M = M + (M * M + M) by ring]
              exact Nat.le_add_right _ _
            gcongr
    rcases hSlen with ⟨S, hS⟩
    refine ((computableInPolyTime_numVars_csp L).iterate_unary hinit_poly hstep_poly S
      fun Φ j _ ↦ ?_).of_eq fun _ ↦ rfl
    cases j with
    | zero =>
      simp only [iterUnary_zero, init, affInit, List.length_map, List.length_range]
      exact hS Φ
    | succ j =>
      rw [iterUnary_succ, length_affElimStep]
      exact hS Φ
  have hneClauses : ComputableInPolyTime (encodeBoolCSP L) encodeBool (fun Φ ↦
      (List.range Φ.clauses.length).all fun j ↦ (List.finRange L.length).any fun i ↦
        decide (Φ.clauseRelIdx j = i.1) && (allBoolFuns L[i].1).any L[i].2) := by
    refine ((computableInPolyTime_numClauses_csp L).forall_lt (P := fun p ↦
        (List.finRange L.length).any fun i ↦
          decide (p.1.clauseRelIdx p.2 = i.1) && (allBoolFuns L[i].1).any L[i].2) ?_).of_eq
      fun _ ↦ rfl
    refine computableInPolyTime_any_fixed (List.finRange L.length) _ fun i _ ↦ ?_
    have heqi := ((computableInPolyTime_clauseRelIdx L).prodMk
      (computableInPolyTime_const _ unaryUnit i.1)).comp computableInPolyTime_eq_unary
    exact heqi.and (computableInPolyTime_const _ encodeBool ((allBoolFuns L[i].1).any L[i].2))
  have hcompat : ComputableInPolyTime (encodeBoolCSP L) encodeBool (fun Φ ↦
      (List.range (Φ.clauses.length * M)).all fun r ↦
        let st := finalState Φ
        let m := Φ.clauses.length * M
        affUsedBit m st r || !(affMatBit m Φ.numVars st r Φ.numVars)) := by
    refine (hm_poly.forall_lt (P := fun p ↦
        affUsedBit (p.1.clauses.length * M) (finalState p.1) p.2 ||
          !(affMatBit (p.1.clauses.length * M) p.1.numVars (finalState p.1) p.2 p.1.numVars))
        ?_).of_eq fun _ ↦ rfl
    let enc := encodeProdList (encodeBoolCSP L) unaryUnit
    have hΦ := computableInPolyTime_fst (encodeBoolCSP L) unaryUnit
    have hst := hΦ.comp hfinal_poly
    have hm' := hΦ.comp hm_poly
    have hn' := hΦ.comp (computableInPolyTime_numVars_csp L)
    have hn1' := (hn'.prodMk (computableInPolyTime_const enc unaryUnit 1)).comp
      computableInPolyTime_add_unary
    have hr := computableInPolyTime_snd (encodeBoolCSP L) unaryUnit
    have h1 := (hst.prodMk hr).comp computableInPolyTime_list_getD
    have hpos := ((((hm'.prodMk ((hr.prodMk hn1').comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary).prodMk hn').comp computableInPolyTime_add_unary)
    have h2 := ((hst.prodMk hpos).comp computableInPolyTime_list_getD).not
    exact (h1.or h2).of_eq fun _ ↦ rfl
  refine inP_iff.mpr ⟨decider, fun Φ ↦ ?_, hneClauses.and hcompat⟩
  simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def,
    BoolCSPInstance.satisfies_def, decider, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  let m := Φ.clauses.length * M
  let n := Φ.numVars
  let stk (k : ℕ) :=
    iterUnary (fun q ↦ affElimStep (q.1.1.clauses.length * M) q.1.1.numVars q.1.2 q.2) init Φ k
  have hsol_inv : ∀ k (x : Fin n → Bool),
      (∀ r < m, boolXorDot (fun c : Fin n ↦ affMatBit m n (init Φ) r c.1) x =
        affMatBit m n (init Φ) r n) ↔
      (∀ r < m, boolXorDot (fun c : Fin n ↦ affMatBit m n (stk k) r c.1) x =
        affMatBit m n (stk k) r n) := by
    intro k x; induction k with
    | zero => simp only [stk, iterUnary_zero]
    | succ k ih =>
      rw [ih]
      refine (affElimStep_preserves_sols m n k (stk k) x).trans ?_
      dsimp only [stk]
      rw [iterUnary_succ]
  have hinit_row : ∀ j (hj : j < Φ.clauses.length) (q : ℕ) (hq : q < M) (x : Fin n → Bool),
      boolXorDot (fun c : Fin n ↦ affMatBit m n (init Φ) (j * M + q) c.1) x =
        boolXorDot (eqCoeff (Φ.clauses[j]'hj).1 q) (x ∘ (Φ.clauses[j]'hj).2) ∧
      affMatBit m n (init Φ) (j * M + q) n = eqRhs (Φ.clauses[j]'hj).1 q := by
    intro j hj q hq x
    have hr : j * M + q < m := by
      calc j * M + q < j * M + M := by omega
        _ = (j + 1) * M := by ring
        _ ≤ Φ.clauses.length * M := Nat.mul_le_mul_right M hj
    have hdiv : (j * M + q) / M = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hq, Nat.zero_add]
    have hmod : (j * M + q) % M = q := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    have hmat_at : ∀ c < n + 1, affMatBit m n (init Φ) (j * M + q) c =
        if c = n then initMatRhs Φ (j * M + q) else initMatEntry Φ (j * M + q) c := by
      intro c hc
      have hpos : (j * M + q) * (n + 1) + c < m * (n + 1) := by
        calc (j * M + q) * (n + 1) + c < (j * M + q) * (n + 1) + (n + 1) := by omega
          _ = (j * M + q + 1) * (n + 1) := by ring
          _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hr
      have hlt : m + (j * M + q) * (n + 1) + c < m + m * (n + 1) := by omega
      have hnot : ¬ (m + (j * M + q) * (n + 1) + c < m) := by omega
      have hsub : m + (j * M + q) * (n + 1) + c - m = (j * M + q) * (n + 1) + c := by omega
      have hd : ((j * M + q) * (n + 1) + c) / (n + 1) = j * M + q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
      have hm : ((j * M + q) * (n + 1) + c) % (n + 1) = c := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      dsimp only [affMatBit, init, affInit, m, n] at hlt hnot hsub hd hm ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact hlt),
        List.getElem_range, Option.map_some, Option.getD_some,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hsub, hd, hm]
    let i₀ := (Φ.clauses[j]'hj).1
    have hrel_only : ∀ i : Fin L.length, decide (Φ.clauseRelIdx j = i.1) = decide (i = i₀) := by
      intro i; rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj, Fin.ext_iff, i₀, eq_comm]
    constructor
    · apply bToZ_inj
      rw [bToZ_boolXorDot, bToZ_boolXorDot]
      have hentry : ∀ c : Fin n, affMatBit m n (init Φ) (j * M + q) c.1 =
          (List.finRange L[i₀].1).foldl (fun b t ↦
            xor b (decide (Φ.clauseArg j t.1 = c.1) && eqCoeff i₀ q t)) false := fun c ↦ by
        rw [hmat_at c.1 (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h c.isLt.ne)]
        dsimp only [initMatEntry, affInitMatEntry]
        rw [hdiv, hmod]
        simp_rw [hrel_only]
        by_cases hb : (List.finRange L[i₀].1).foldl (fun b t ↦
            xor b (decide (Φ.clauseArg j t.1 = c.1) && eqCoeff i₀ q t)) false = true
        · rw [hb, List.any_eq_true]
          exact ⟨i₀, List.mem_finRange i₀, by simpa [i₀] using hb⟩
        · have hbf : (List.finRange L[i₀].1).foldl (fun b t ↦
              xor b (decide (Φ.clauseArg j t.1 = c.1) && eqCoeff i₀ q t)) false = false :=
            Bool.eq_false_iff.mpr hb
          rw [hbf, List.any_eq_false]
          intro i _; by_cases hi : i = i₀
          · subst hi; simpa [i₀] using hbf
          · simp [hi]
      have hfoldZ : ∀ c : Fin n, bToZ ((List.finRange L[i₀].1).foldl (fun b t ↦
            xor b (decide (Φ.clauseArg j t.1 = c.1) && eqCoeff i₀ q t)) false) =
          ∑ t : Fin L[i₀].1,
            if ((Φ.clauses[j]'hj).2 t).1 = c.1 then bToZ (eqCoeff i₀ q t) else 0 := fun c ↦ by
        have hfl : ∀ (l : List (Fin L[i₀].1)) (acc : Bool),
            bToZ (l.foldl (fun b t ↦
              xor b (decide (Φ.clauseArg j t.1 = c.1) && eqCoeff i₀ q t)) acc) =
            bToZ acc + (l.map fun t ↦
              if ((Φ.clauses[j]'hj).2 t).1 = c.1 then bToZ (eqCoeff i₀ q t) else 0).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons t ts ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih, bToZ_xor, bToZ_and]
            have harg : Φ.clauseArg j t.1 = ((Φ.clauses[j]'hj).2 t).1 := by
              rw [BoolCSPInstance.clauseArg_def]
              have ht : (t : ℕ) < L[(Φ.clauses[j]'hj).1].1 := t.isLt
              simp only [hj, ↓reduceDIte, ht]
              rfl
            rw [harg]
            by_cases hc : ((Φ.clauses[j]'hj).2 t).1 = c.1
            · simp [hc, bToZ]; ring
            · simp [hc, bToZ]
        rw [hfl]
        have hb0 : bToZ false = 0 := rfl
        rw [hb0, zero_add, ← Fin.sum_univ_def]
      simp_rw [hentry, hfoldZ, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        (Finset.sum_ite_eq' Finset.univ ((Φ.clauses[j]'hj).2 t)
          (fun c ↦ bToZ (eqCoeff i₀ q t) * bToZ (x c))) |>.trans (by simp [i₀])
      by_cases htc : ((Φ.clauses[j]'hj).2 t).1 = c.1
      · have hce : c = (Φ.clauses[j]'hj).2 t := (Fin.ext htc).symm
        simp [htc, hce]
      · have hcne : c ≠ (Φ.clauses[j]'hj).2 t := fun h ↦ htc (congrArg Fin.val h.symm)
        simp [htc, hcne]
    · rw [hmat_at n (Nat.lt_succ_self n)]
      simp only [↓reduceIte]
      dsimp only [initMatRhs, affInitMatRhs]
      rw [hdiv, hmod]
      simp_rw [hrel_only]
      by_cases hb : eqRhs i₀ q = true
      · rw [hb, List.any_eq_true]
        exact ⟨i₀, List.mem_finRange i₀, by simp [hb]⟩
      · have hbf : eqRhs i₀ q = false := Bool.eq_false_iff.mpr hb
        rw [hbf, List.any_eq_false]
        intro i _; by_cases hi : i = i₀
        · subst hi; simp [hbf]
        · simp [hi]
  have hech_inv : ∀ k ≤ n,
      (∀ r < m, affUsedBit m (stk k) r = false → ∀ c < k, affMatBit m n (stk k) r c = false) ∧
      (∀ r < m, affUsedBit m (stk k) r = true →
        ∃ p < k, affMatBit m n (stk k) r p = true ∧ ∀ c < p, affMatBit m n (stk k) r c = false) ∧
      (∀ r₁ r₂, r₁ < m → r₂ < m → affUsedBit m (stk k) r₁ = true →
        affUsedBit m (stk k) r₂ = true → ∀ p₁ p₂, p₁ < k → p₂ < k →
          affMatBit m n (stk k) r₁ p₁ = true → (∀ c < p₁, affMatBit m n (stk k) r₁ c = false) →
          affMatBit m n (stk k) r₂ p₂ = true → (∀ c < p₂, affMatBit m n (stk k) r₂ c = false) →
          p₁ = p₂ → r₁ = r₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun r _ _ c hc ↦ False.elim (Nat.not_lt_zero _ hc),
        fun r hr hu ↦ ?_,
        fun r₁ r₂ _ _ _ _ p₁ _ hp₁ ↦ False.elim (Nat.not_lt_zero _ hp₁)⟩
      have huf : affUsedBit m (stk 0) r = false := by
        have hr' : r < Φ.clauses.length * M := hr
        have hlt : r < Φ.clauses.length * M + Φ.clauses.length * M * (Φ.numVars + 1) := by omega
        simp [stk, iterUnary_zero, affUsedBit, init, affInit, List.getD_eq_getElem?_getD,
          hlt, hr']
      exact False.elim (Bool.false_ne_true (huf.symm.trans hu))
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ihUn, ihPiv, ihInj⟩
      rw [show stk (k + 1) = affElimStep m n k (stk k) from iterUnary_succ _ _ _ _]
      refine ⟨?_, ?_, ?_⟩
      · intro r hr huf c hc
        rw [affUsedBit_affElimStep hr] at huf
        simp only [Bool.or_eq_false_iff] at huf
        rw [affMatBit_affElimStep hr (by omega)]
        by_cases hck : c < k
        · split_ifs with hcond
          · have h1 := ihUn r hr huf.1 c hck
            have hcol : ∀ r₀ < m, affIsFirstPivot m n (stk k) k r₀ = true →
                affMatBit m n (stk k) r₀ c = false := fun r₀ hr₀ hp ↦ by
              simp only [affIsFirstPivot, Bool.and_eq_true, Bool.not_eq_true'] at hp
              exact ihUn r₀ hr₀ hp.1.1 c hck
            have hany : ((List.range m).any fun r₀ ↦
                affIsFirstPivot m n (stk k) k r₀ && affMatBit m n (stk k) r₀ c) = false := by
              rw [List.any_eq_false]
              intro r₀ hr₀
              by_cases hp : affIsFirstPivot m n (stk k) k r₀ = true
              · simp [hp, hcol r₀ (List.mem_range.mp hr₀) hp]
              · simp [Bool.eq_false_iff.mpr hp]
            simp [h1, hany]
          · exact ihUn r hr huf.1 c hck
        · have hce : c = k := by omega
          rw [hce]
          by_cases hm : affMatBit m n (stk k) r k = true
          · have hcond : (!affUsedBit m (stk k) r && affMatBit m n (stk k) r k &&
                !affIsFirstPivot m n (stk k) k r) = true := by simp [huf.1, hm, huf.2]
            simp only [hcond, ↓reduceIte]
            rcases affIsFirstPivot_exists_le huf.1 hm with ⟨r₀, hr₀r, hpr₀⟩
            have hmat₀ : affMatBit m n (stk k) r₀ k = true := by
              simp only [affIsFirstPivot, Bool.and_eq_true] at hpr₀; exact hpr₀.1.2
            have hany : ((List.range m).any fun s ↦
                affIsFirstPivot m n (stk k) k s && affMatBit m n (stk k) s k) = true :=
              List.any_eq_true.mpr ⟨r₀, List.mem_range.mpr (lt_of_le_of_lt hr₀r hr),
                by simp [hpr₀, hmat₀]⟩
            simp [hm, hany]
          · have hmf : affMatBit m n (stk k) r k = false := Bool.eq_false_iff.mpr hm
            simp [hmf]
      · intro r hr hu
        rw [affUsedBit_affElimStep hr] at hu
        rcases Bool.or_eq_true _ _ |>.mp hu with hu_old | hpiv_new
        · rcases ihPiv r hr hu_old with ⟨p, hpk, htp, hlt⟩
          have hnoop : ∀ c < n + 1, affMatBit m n (affElimStep m n k (stk k)) r c =
              affMatBit m n (stk k) r c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr hc]
            simp [hu_old]
          exact ⟨p, by omega, by rwa [hnoop p (by omega)], fun c hc ↦ by
            rw [hnoop c (by omega)]; exact hlt c hc⟩
        · have hu_old : affUsedBit m (stk k) r = false := by
            simp only [affIsFirstPivot, Bool.and_eq_true, Bool.not_eq_true'] at hpiv_new
            exact hpiv_new.1.1
          have hnoop : ∀ c < n + 1, affMatBit m n (affElimStep m n k (stk k)) r c =
              affMatBit m n (stk k) r c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr hc]
            simp [hpiv_new]
          have htk : affMatBit m n (stk k) r k = true := by
            simp only [affIsFirstPivot, Bool.and_eq_true] at hpiv_new; exact hpiv_new.1.2
          refine ⟨k, Nat.lt_succ_self k, by rwa [hnoop k (by omega)], fun c hc ↦ ?_⟩
          rw [hnoop c (by omega)]
          exact ihUn r hr hu_old c hc
      · intro r₁ r₂ hr₁ hr₂ hu₁ hu₂ p₁ p₂ hp₁ hp₂ ht₁ hlt₁ ht₂ hlt₂ hpeq
        subst hpeq
        rw [affUsedBit_affElimStep hr₁] at hu₁
        rw [affUsedBit_affElimStep hr₂] at hu₂
        have hlt_old : ∀ r < m, affUsedBit m (stk k) r = true →
            ∃ p < k, affMatBit m n (affElimStep m n k (stk k)) r p = true := fun r hr hu ↦ by
          rcases ihPiv r hr hu with ⟨p, hpk, htp, _⟩
          refine ⟨p, hpk, ?_⟩
          rw [affMatBit_affElimStep hr (by omega)]; simp [hu, htp]
        rcases Bool.or_eq_true _ _ |>.mp hu₁ with h1o | h1n <;>
          rcases Bool.or_eq_true _ _ |>.mp hu₂ with h2o | h2n
        · have hp1k : p₁ < k := by
            by_contra hge
            have hpe : p₁ = k := by omega
            subst hpe
            rcases hlt_old r₁ hr₁ h1o with ⟨q, hqk, hq⟩
            exact Bool.false_ne_true ((hlt₁ q hqk).symm.trans hq)
          have hnoop1 : ∀ c < n + 1, affMatBit m n (affElimStep m n k (stk k)) r₁ c =
              affMatBit m n (stk k) r₁ c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr₁ hc]; simp [h1o]
          have hnoop2 : ∀ c < n + 1, affMatBit m n (affElimStep m n k (stk k)) r₂ c =
              affMatBit m n (stk k) r₂ c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr₂ hc]; simp [h2o]
          exact ihInj r₁ r₂ hr₁ hr₂ h1o h2o p₁ p₁ hp1k hp1k
            (by rwa [← hnoop1 p₁ (by omega)])
            (fun c hc ↦ by rw [← hnoop1 c (by omega)]; exact hlt₁ c hc)
            (by rwa [← hnoop2 p₁ (by omega)])
            (fun c hc ↦ by rw [← hnoop2 c (by omega)]; exact hlt₂ c hc)
            rfl
        · rcases hlt_old r₁ hr₁ h1o with ⟨q, hqk, hq⟩
          have hu2_old : affUsedBit m (stk k) r₂ = false := by
            simp only [affIsFirstPivot, Bool.and_eq_true, Bool.not_eq_true'] at h2n; exact h2n.1.1
          have hnoop2 : ∀ c < k, affMatBit m n (affElimStep m n k (stk k)) r₂ c =
              affMatBit m n (stk k) r₂ c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr₂ (by omega)]; simp [h2n]
          have hp2k : p₁ = k := by
            by_contra hne
            have hlt : p₁ < k := by omega
            have := ihUn r₂ hr₂ hu2_old p₁ hlt
            rw [← hnoop2 p₁ hlt] at this
            exact Bool.false_ne_true (this.symm.trans ht₂)
          subst hp2k
          exact False.elim (Bool.false_ne_true ((hlt₁ q hqk).symm.trans hq))
        · rcases hlt_old r₂ hr₂ h2o with ⟨q, hqk, hq⟩
          have hu1_old : affUsedBit m (stk k) r₁ = false := by
            simp only [affIsFirstPivot, Bool.and_eq_true, Bool.not_eq_true'] at h1n; exact h1n.1.1
          have hnoop1 : ∀ c < k, affMatBit m n (affElimStep m n k (stk k)) r₁ c =
              affMatBit m n (stk k) r₁ c := fun c hc ↦ by
            rw [affMatBit_affElimStep hr₁ (by omega)]; simp [h1n]
          have hp1k : p₁ = k := by
            by_contra hne
            have hlt : p₁ < k := by omega
            have := ihUn r₁ hr₁ hu1_old p₁ hlt
            rw [← hnoop1 p₁ hlt] at this
            exact Bool.false_ne_true (this.symm.trans ht₁)
          subst hp1k
          exact False.elim (Bool.false_ne_true ((hlt₂ q hqk).symm.trans hq))
        · exact affIsFirstPivot_unique h1n h2n
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun j hj ↦ ?_, fun r hr ↦ ?_⟩
    · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨(Φ.clauses[j]'hj).1, by rw [BoolCSPInstance.clauseRelIdx_def]; simp [hj],
        τ ∘ (Φ.clauses[j]'hj).2, mem_allBoolFuns _, hτ _ (List.getElem_mem hj)⟩
    · have hinit_sat : ∀ r₀ < m,
          boolXorDot (fun c : Fin n ↦ affMatBit m n (init Φ) r₀ c.1) τ =
            affMatBit m n (init Φ) r₀ n := by
        intro r₀ hr₀
        let j := r₀ / M
        let q := r₀ % M
        have hj : j < Φ.clauses.length := Nat.div_lt_of_lt_mul (mul_comm Φ.clauses.length M ▸ hr₀)
        have hqM : q < M := Nat.mod_lt r₀ hMpos
        have hr₀eq : j * M + q = r₀ := by
          rw [mul_comm]; exact Nat.div_add_mod r₀ M
        rcases hinit_row j hj q hqM τ with ⟨hlhs, hrhs⟩
        rw [← hr₀eq, hlhs, hrhs]
        by_cases hql : q < (rawEqs (Φ.clauses[j]'hj).1).length
        · have hcl := hτ _ (List.getElem_mem hj)
          have hspec := (hrawEqs (Φ.clauses[j]'hj).1 ⟨τ ∘ _, hcl⟩ _).mp hcl _
            (List.getElem_mem hql)
          simpa [eqCoeff, eqRhs, hql] using hspec
        · have hcf : eqCoeff (Φ.clauses[j]'hj).1 q = fun _ ↦ false :=
            funext fun t ↦ by simp [eqCoeff, hql]
          have hrf : eqRhs (Φ.clauses[j]'hj).1 q = false := by simp [eqRhs, hql]
          rw [hcf, hrf]
          apply bToZ_inj; rw [bToZ_boolXorDot]; simp [bToZ]
      have hfin_sat := (hsol_inv n τ).mp hinit_sat r hr
      rcases hech_inv n le_rfl with ⟨hUn, _, _⟩
      by_cases hu : affUsedBit m (finalState Φ) r = true
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hu)
      · have huf : affUsedBit m (finalState Φ) r = false := Bool.eq_false_iff.mpr hu
        have hz : (fun c : Fin n ↦ affMatBit m n (finalState Φ) r c.1) = fun _ ↦ false :=
          funext fun c ↦ hUn r hr huf c.1 c.isLt
        rw [hz] at hfin_sat
        have hrhs0 : affMatBit m n (finalState Φ) r n = false := by
          rw [← hfin_sat]
          apply bToZ_inj; rw [bToZ_boolXorDot]; simp [bToZ]
        exact Bool.or_eq_true _ _ |>.mpr (Or.inr (by rw [Bool.not_eq_true']; exact hrhs0))
  · rintro ⟨hneC, hcompat⟩
    have hcl_ne : ∀ j (hj : j < Φ.clauses.length),
        ∃ y : Fin L[(Φ.clauses[j]'hj).1].1 → Bool, L[(Φ.clauses[j]'hj).1].2 y = true := by
      intro j hj
      have hj' := hneC j hj
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hj'
      rcases hj' with ⟨i, hi, y, _, hy⟩
      rw [BoolCSPInstance.clauseRelIdx_def] at hi
      simp only [hj, ↓reduceDIte] at hi
      have hi' : (Φ.clauses[j]'hj).1 = i := Fin.ext hi
      let jIdx : Fin L.length := (Φ.clauses[j]'hj).1
      change ∃ y : Fin L[jIdx].1 → Bool, L[jIdx].2 y = true
      have hjIdx : jIdx = i := hi'
      subst hjIdx
      exact ⟨y, hy⟩
    rcases hech_inv n le_rfl with ⟨hUn, hPiv, hInj⟩
    have hRhs : ∀ r < m, affUsedBit m (finalState Φ) r = false →
        affMatBit m n (finalState Φ) r n = false := by
      intro r hr hu
      have hcr := hcompat r hr
      simp only [Bool.or_eq_true, Bool.not_eq_true', finalState] at hcr
      rcases hcr with hu' | hrhs
      · exact False.elim (Bool.false_ne_true (hu.symm.trans hu'))
      · exact hrhs
    rcases exists_sol_of_echelon (finalState Φ) hUn
      (fun r hr hu ↦ let ⟨p, hp, htp, hlt⟩ := hPiv r hr hu
        ⟨p, hp, htp, hlt, fun _ _ _ _ _ ↦ trivial⟩)
      hInj hRhs with ⟨τ, hτfinal⟩
    have hτinit := (hsol_inv n τ).mpr hτfinal
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
    refine (hrawEqs (Φ.clauses[j]'hj).1 (hcl_ne j hj) (τ ∘ (Φ.clauses[j]'hj).2)).mpr ?_
    intro e he
    rcases List.getElem_of_mem he with ⟨q, hqLen, rfl⟩
    have hqM : q < M := lt_of_lt_of_le hqLen (hMle _)
    have hr : j * M + q < m := by
      calc j * M + q < j * M + M := by omega
        _ = (j + 1) * M := by ring
        _ ≤ Φ.clauses.length * M := Nat.mul_le_mul_right M hj
    have hsat := hτinit (j * M + q) hr
    rcases hinit_row j hj q hqM τ with ⟨hlhs, hrhs⟩
    rw [hlhs, hrhs] at hsat
    simpa [eqCoeff, eqRhs, hqLen] using hsat

end PaperLib.Computability.SchaeferHolantKernel
