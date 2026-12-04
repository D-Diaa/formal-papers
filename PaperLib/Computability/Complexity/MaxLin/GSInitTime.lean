module

public import PaperLib.Computability.Complexity.MaxLin.GSInitialOrder
public import PaperLib.Computability.Complexity.MaxLin.MatrixPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Primitives for GS Initial Orders

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for the shared encoding bounds,
unary arithmetic, tower parameter selection, polynomial/algebra helpers, point enumeration, and
denominator recurrence used in `PaperLib.Computability.Complexity.MaxLin.GSInitialOrder`.

## Main definitions

* `PaperLib.Computability.encTensor`: framed nested-list encoding of 3D polynomial tensors.
* `PaperLib.Computability.gsTowerParams`: unary-time selection of `(m, (D, shifts))` with
  `D = Q ^ m ≤ k ≤ Q ^ (m + 1)`.
* `PaperLib.Computability.gsPointsListCapped`: size-guarded splitting-point enumeration.

## Main results

* `PaperLib.Computability.length_encList_le`, `PaperLib.Computability.length_encMat_le`,
  `PaperLib.Computability.length_encTensor_le`.
* `PaperLib.Computability.computableInPolyTime_unary_divMod`.
* `PaperLib.Computability.gsTowerParams_spec`,
  `PaperLib.Computability.computableInPolyTime_gsTowerParams`.
* `PaperLib.Computability.gsPointsListCapped_eq`,
  `PaperLib.Computability.computableInPolyTime_algMul`,
  `PaperLib.Computability.computableInPolyTime_algPowPos`,
  `PaperLib.Computability.computableInPolyTime_gsPointsListCapped`,
  `PaperLib.Computability.computableInPolyTime_gsDenomList`.

## References

* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Turing.MultiTapeTM PaperLib.FieldTheory PaperLib.PowerSeries
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators

namespace PaperLib.Computability

/-! ### 1. Shared Encoding Bounds, Unary Division/Modulo, and Tower Parameters -/

section EncodingAndArith

/-- Transport `ComputableInPolyTime` across pointwise equality of functions without unfolding
encodings or polynomial-time proof terms. -/
theorem computableInPolyTime_of_fun_eq {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (h : ComputableInPolyTime g encIn encOut)
    (heq : ∀ x, f x = g x) : ComputableInPolyTime f encIn encOut := by
  rwa [show f = g from funext heq]

/-- Compose a 2-argument polynomial-time function without duplicating tuple projections. -/
theorem computableInPolyTime_comp2 {α β₁ β₂ γ : Type} {eA : α ↪ List Bool}
    {e₁ : β₁ ↪ List Bool} {e₂ : β₂ ↪ List Bool} {eG : γ ↪ List Bool}
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInPolyTime (fun p : β₁ × β₂ => f p.1 p.2) (encPair e₁ e₂) eG)
    (hg₁ : ComputableInPolyTime g₁ eA e₁) (hg₂ : ComputableInPolyTime g₂ eA e₂) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a)) eA eG :=
  hf.comp' (hg₁.prod hg₂)

/-- Compose a 3-argument polynomial-time function without duplicating tuple projections. -/
theorem computableInPolyTime_comp3 {α β₁ β₂ β₃ γ : Type} {eA : α ↪ List Bool}
    {e₁ : β₁ ↪ List Bool} {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {eG : γ ↪ List Bool}
    {f : β₁ → β₂ → β₃ → γ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hf : ComputableInPolyTime (fun p : (β₁ × β₂) × β₃ => f p.1.1 p.1.2 p.2)
      (encPair (encPair e₁ e₂) e₃) eG)
    (hg₁ : ComputableInPolyTime g₁ eA e₁) (hg₂ : ComputableInPolyTime g₂ eA e₂)
    (hg₃ : ComputableInPolyTime g₃ eA e₃) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a) (g₃ a)) eA eG :=
  hf.comp' ((hg₁.prod hg₂).prod hg₃)

/-- Framed nested-list encoding of 3D polynomial tensors `List (List (List (List E)))`. -/
noncomputable abbrev encTensor (E : Type) [Fintype E] [DecidableEq E] :=
  encList (encList (encMat E))

/-- Generic encoding-length upper bound for framed lists with bounded element encodings. -/
theorem length_encList_le {α : Type} {enc : α ↪ List Bool} {l : List α} {B : ℕ}
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have has := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

/-- Encoding-length upper bound for matrices over `E` with bounded row widths. -/
theorem length_encMat_le (E : Type) [Fintype E] [DecidableEq E] {M : List (List E)} {W : ℕ}
    (hW : ∀ r ∈ M, r.length ≤ W) :
    (encMat E M).length ≤ M.length * (2 * (W * (2 * Fintype.card E + 1)) + 1) :=
  length_encList_le fun r hr => by
    rw [length_encVec]
    exact Nat.mul_le_mul_right _ (hW r hr)

/-- Encoding-length upper bound for 3D polynomial tensors bounded by `(D, D, D, L)`. -/
theorem length_encTensor_le (E : Type) [Fintype E] [DecidableEq E]
    {T : List (List (List (List E)))} {D L : ℕ}
    (hD0 : T.length ≤ D)
    (hD1 : ∀ a ∈ T, a.length ≤ D ∧ ∀ b ∈ a, b.length ≤ D ∧ ∀ p ∈ b, p.length ≤ L) :
    (encTensor E T).length ≤
      D * (2 * (D * (2 * (D * (2 * (L * (2 * Fintype.card E + 1)) + 1)) + 1)) + 1) := by
  have h1 : (encTensor E T).length ≤
      T.length * (2 * (D * (2 * (D * (2 * (L * (2 * Fintype.card E + 1)) + 1)) + 1)) + 1) :=
    length_encList_le fun a ha => by
      have ha1 := (hD1 a ha).1
      have h2 : (encList (encMat E) a).length ≤
          a.length * (2 * (D * (2 * (L * (2 * Fintype.card E + 1)) + 1)) + 1) :=
        length_encList_le fun b hb => by
          have hb1 := ((hD1 a ha).2 b hb).1
          have h3 := length_encMat_le E ((hD1 a ha).2 b hb).2
          exact h3.trans (Nat.mul_le_mul_right _ hb1)
      exact h2.trans (Nat.mul_le_mul_right _ ha1)
  exact h1.trans (Nat.mul_le_mul_right _ hD0)

/-- Encoding-length upper bound for lists of unary natural numbers bounded by `B`. -/
theorem length_encList_unary_le {l : List ℕ} {B : ℕ} (hB : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) :=
  length_encList_le fun x hx => by
    simpa [encUnary_apply, List.length_replicate] using hB x hx

/-- Polynomial-time computability of strict inequality on unary naturals. -/
theorem computableInPolyTime_unary_lt :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool := by
  have h := ComputableInPolyTime.unary_le.comp'
    ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
      (.const 1)).prod (ComputableInPolyTime.snd encUnary encUnary))
  convert h using 1

/-- Polynomial-time computability of unary Euclidean division and remainder `(a / b, a % b)`. -/
theorem computableInPolyTime_unary_divMod :
    ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
      (encPair encUnary encUnary) (encPair encUnary encUnary) := by
  let eIn := encPair encUnary encUnary
  let eSt := encPair encUnary encUnary
  let stepFn (p : ℕ × ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
    if p.2 = 0 then (0, p.1)
    else if st.2 + 1 = p.2 then (st.1 + 1, 0)
    else (st.1, st.2 + 1)
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => stepFn q.1 q.2)
      (encPair eIn eSt) eSt := by
    let eQ := encPair eIn eSt
    have ha : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    have hr1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2 + 1) eQ encUnary :=
      ComputableInPolyTime.unary_add' hr (.const 1)
    have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 + 1) eQ encUnary :=
      ComputableInPolyTime.unary_add' hq (.const 1)
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hb (.const 0))
      ((ComputableInPolyTime.const 0).prod ha)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hr1 hb)
        (hq1.prod (.const 0))
        (hq.prod hr1))
  have ha_in : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := stepFn) .id' ha_in (.const (0, 0)) hstep
    (fun p t st => st.1 ≤ t ∧ ((p.2 = 0 ∧ st.2 ≤ p.1) ∨ (p.2 ≠ 0 ∧ st.2 ≤ t)))
    (fun p => by by_cases h : p.2 = 0 <;> simp [h])
    (fun p t st ht ⟨h1, h2⟩ => by
      dsimp only [stepFn]
      split_ifs with hb0 hmod
      · exact ⟨by omega, Or.inl ⟨hb0, le_rfl⟩⟩
      · exact ⟨by omega, Or.inr ⟨hb0, by omega⟩⟩
      · rcases h2 with ⟨hb0', _⟩ | ⟨_, hr_le⟩
        · exact absurd hb0' hb0
        · exact ⟨by omega, Or.inr ⟨hb0, by omega⟩⟩)
    (size := fun p => 2 * p.1 + 1 + p.1)
    ((((PolyBounded.const 2).mul ha_in.polyBounded).add (.const 1)).add ha_in.polyBounded)
    (fun p t st ht ⟨h1, h2⟩ => by
      have hr_le : st.2 ≤ p.1 := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)).1
  convert hit using 1
  funext ⟨a, b⟩
  dsimp only
  by_cases hb0 : b = 0
  · subst hb0
    cases a with
    | zero => simp [stepFn]
    | succ a =>
      rw [Function.iterate_succ_apply']
      simp [stepFn]
  · have hrec : ∀ k : ℕ, (stepFn (a, b))^[k] (0, 0) = (k / b, k % b) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [stepFn]
        rw [ite_eq_right hb0]
        split_ifs with h
        · have hq : k + 1 = b * (k / b + 1) := by nlinarith [Nat.div_add_mod k b]
          ext
          · dsimp only; rw [hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb0)]
          · dsimp only; rw [hq, Nat.mul_mod_right]
        · have hlt : k % b < b := Nat.mod_lt k (Nat.pos_of_ne_zero hb0)
          have hlt1 : k % b + 1 < b := by omega
          have hq : k + 1 = (k % b + 1) + b * (k / b) := by nlinarith [Nat.div_add_mod k b]
          ext
          · dsimp only
            rw [hq, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hb0),
              Nat.div_eq_of_lt hlt1, zero_add]
          · dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
    exact (hrec a).symm

/-- Polynomial-time computability of unary Euclidean division `a / b`. -/
theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp' computableInPolyTime_unary_divMod

/-- Polynomial-time computability of unary remainder `a % b`. -/
theorem computableInPolyTime_unary_mod :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
      (encPair encUnary encUnary) encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp' computableInPolyTime_unary_divMod

/-- Step function for selecting the smallest GS tower level `m` with `k ≤ Q ^ (m + 1)`. -/
@[expose]
def gsTowerParamsStep (Q k : ℕ) (st : ℕ × (ℕ × List ℕ)) : ℕ × (ℕ × List ℕ) :=
  let m := st.1
  let D := st.2.1
  let shifts := st.2.2
  if Q * D < k then (m + 1, (Q * D, (Q * D) :: shifts)) else st

@[simp]
theorem gsTowerParamsStep_of_not_lt {Q k : ℕ} {st : ℕ × (ℕ × List ℕ)} (h : ¬ Q * st.2.1 < k) :
    gsTowerParamsStep Q k st = st := by
  simp [gsTowerParamsStep, h]

/-- Constructive unary-time tower parameter selector returning `(m, (D, shifts))` where
`D = Q ^ m ≤ max k 1`, `k ≤ Q * D = Q ^ (m + 1)`, and `shifts = [Q ^ m, Q ^ (m - 1), ..., 1]`. -/
@[expose]
def gsTowerParams (Q k : ℕ) : ℕ × (ℕ × List ℕ) :=
  (gsTowerParamsStep Q k)^[k] (0, (1, [1]))

/-- Exactness specification of `gsTowerParams`. -/
theorem gsTowerParams_spec {Q k : ℕ} (hQ : 2 ≤ Q) (hk : 1 ≤ k) :
    let r := gsTowerParams Q k
    r.1 ≤ k ∧ r.2.1 = Q ^ r.1 ∧ r.2.1 ≤ k ∧ k ≤ Q * r.2.1 ∧
      r.2.2.length = r.1 + 1 ∧
      ∀ i : Fin (r.1 + 1), r.2.2.getD i.val 0 = Q ^ (r.1 - i.val) := by
  have hpow_ge : ∀ t : ℕ, t + 1 ≤ Q ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ']
      have : 1 ≤ Q ^ t := Nat.one_le_pow _ _ (by omega)
      nlinarith
  have hinv : ∀ t : ℕ,
      let st := (gsTowerParamsStep Q k)^[t] (0, (1, [1]))
      st.1 ≤ t ∧ st.2.1 = Q ^ st.1 ∧ st.2.1 ≤ k ∧
        (k ≤ Q * st.2.1 ∨ st.1 = t) ∧
        st.2.2.length = st.1 + 1 ∧
        ∀ i : Fin (st.1 + 1), st.2.2.getD i.val 0 = Q ^ (st.1 - i.val) := by
    intro t
    induction t with
    | zero =>
      refine ⟨le_rfl, by simp, hk, Or.inr rfl, rfl, fun i => ?_⟩
      have hi : i.val = 0 := by have := i.isLt; simp at this; omega
      simp [hi]
    | succ t ih =>
      obtain ⟨hm_le, hD_eq, hD_le, hdisj, hsh_len, hsh_get⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (gsTowerParamsStep Q k)^[t] (0, (1, [1]))
      dsimp only [gsTowerParamsStep]
      by_cases hlt : Q * st.2.1 < k
      · rw [ite_eq_left hlt]
        refine ⟨by dsimp only; omega, by dsimp only; rw [hD_eq, pow_succ'], by dsimp only; omega,
          ?_, by simp [hsh_len], fun i => ?_⟩
        · rcases hdisj with hge | hteq
          · omega
          · exact Or.inr (by dsimp only; omega)
        · cases hi : i.val with
          | zero =>
            simp only [List.getD_cons_zero, Nat.sub_zero, hD_eq, pow_succ']
          | succ j =>
            simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
            exact hsh_get ⟨j, by have := i.isLt; dsimp only at this; omega⟩
      · rw [ite_eq_right hlt]
        exact ⟨by omega, hD_eq, hD_le, Or.inl (by omega), hsh_len, hsh_get⟩
  obtain ⟨hm_le, hD_eq, hD_le, hdisj, hsh_len, hsh_get⟩ := hinv k
  refine ⟨hm_le, hD_eq, hD_le, ?_, hsh_len, hsh_get⟩
  dsimp only [gsTowerParams]
  rcases hdisj with hge | hkeq
  · exact hge
  · have h1 := hpow_ge k
    rw [hD_eq, hkeq]
    nlinarith

/-- Polynomial-time computability of `gsTowerParams Q` for any fixed `Q : ℕ`. -/
theorem computableInPolyTime_gsTowerParams (Q : ℕ) :
    ComputableInPolyTime (gsTowerParams Q) encUnary
      (encPair encUnary (encPair encUnary (encList encUnary))) := by
  let eSt := encPair encUnary (encPair encUnary (encList encUnary))
  let eQ := encPair encUnary eSt
  have hk : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => q.1) eQ encUnary :=
    ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => q.2.1) eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hD : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => q.2.2.1) eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hsh : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => q.2.2.2) eQ
      (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hQD : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => Q * q.2.2.1) eQ encUnary :=
    ComputableInPolyTime.unary_mul' (.const Q) hD
  have hstep : ComputableInPolyTime (fun q : ℕ × (ℕ × (ℕ × List ℕ)) => gsTowerParamsStep Q q.1 q.2)
      eQ eSt :=
    ComputableInPolyTime.ite_decide
      (computableInPolyTime_unary_lt.comp' (hQD.prod hk))
      ((ComputableInPolyTime.unary_add' hm (.const 1)).prod
        (hQD.prod ((ComputableInPolyTime.cons encUnary).comp' (hQD.prod hsh))))
      (ComputableInPolyTime.snd _ _)
  let sizeFn : ℕ → ℕ := fun k =>
    2 * k + 1 + (2 * (k + 1) + 1 + (k + 1) * (2 * (k + 1) + 1))
  have hk_pb : PolyBounded (fun k : ℕ => (encUnary k).length) (fun k => k) :=
    (ComputableInPolyTime.id' (encIn := encUnary)).polyBounded
  have hk1_pb : PolyBounded (fun k : ℕ => (encUnary k).length) (fun k => k + 1) :=
    hk_pb.add (.const 1)
  have hsize : PolyBounded (fun k : ℕ => (encUnary k).length) sizeFn :=
    (((PolyBounded.const 2).mul hk_pb).add (.const 1)).add
      ((((PolyBounded.const 2).mul hk1_pb).add (.const 1)).add
        (hk1_pb.mul (((PolyBounded.const 2).mul hk1_pb).add (.const 1))))
  exact (ComputableInPolyTime.iterateWith_spec
    (step := gsTowerParamsStep Q) .id' .id' (.const (0, (1, [1]))) hstep
    (fun k t st => st.1 ≤ t ∧ st.2.1 ≤ k + 1 ∧ st.2.2.length ≤ t + 1 ∧
      ∀ x ∈ st.2.2, x ≤ k + 1)
    (fun _ => ⟨le_rfl, by dsimp only; omega, by simp, fun x hx => by
      simp only [List.mem_singleton] at hx; omega⟩)
    (fun k t st _ ⟨h1, h2, h3, h4⟩ => by
      dsimp only [gsTowerParamsStep]
      split_ifs with hlt
      · refine ⟨by dsimp only; omega, by dsimp only; omega,
          by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact h4 x hx'
      · exact ⟨by omega, h2, by omega, h4⟩)
    (size := sizeFn) hsize
    (fun k t st ht ⟨h1, h2, h3, h4⟩ => by
      have hsh_enc := length_encList_unary_le h4
      have hsh_le : st.2.2.length * (2 * (k + 1) + 1) ≤ (k + 1) * (2 * (k + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate, sizeFn]
      omega)).1

end EncodingAndArith

/-! ### 2. Polynomial-Time Computability of Polynomial and Algebra Helpers -/

section PolyAndAlgebraPolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of field exponentiation `(a, q) ↦ a ^ q` in unary `q`. -/
theorem computableInPolyTime_fieldPow :
    ComputableInPolyTime (fun p : E × ℕ => p.1 ^ p.2)
      (encPair (encE E) encUnary) (encE E) := by
  have hstep : ComputableInPolyTime (fun q : E × E => q.2 * q.1)
      (encPair (encE E) (encE E)) (encE E) :=
    ComputableInPolyTime.of_finite _
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (a : E) (acc : E) => acc * a)
    (ComputableInPolyTime.fst (encE E) encUnary)
    (ComputableInPolyTime.snd (encE E) encUnary)
    (.const (1 : E)) hstep
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (size := fun _ => Fintype.card E) (.const _)
    (fun _ _ acc _ _ => by simp)).1
  convert hit using 1
  funext p
  rcases p with ⟨a, n⟩
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ]

/-- Polynomial-time computability of `polyScale`. -/
theorem computableInPolyTime_polyScale :
    ComputableInPolyTime (fun p : (ℕ × E) × List E => polyScale p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encE E)) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair encUnary (encE E)) (encVec E)
  have hL : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.1.2) eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.2) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hL)
    ((computableInPolyTime_fieldMul E).comp'
      ((hc.comp' (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.listGetDWithInput (hp.comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0)))

/-- Polynomial-time computability of `polyMulLinTrunc`. -/
theorem computableInPolyTime_polyMulLinTrunc :
    ComputableInPolyTime (fun p : (ℕ × E) × List E => polyMulLinTrunc p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encE E)) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair encUnary (encE E)) (encVec E)
  have hL : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hα : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.1.2) eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.2) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  let eBody := encPair eIn encUnary
  have hk : ComputableInPolyTime (fun q : ((ℕ × E) × List E) × ℕ => q.2) eBody encUnary :=
    ComputableInPolyTime.snd _ _
  have hprev : ComputableInPolyTime
      (fun q : ((ℕ × E) × List E) × ℕ => q.1.2.getD (q.2 - 1) 0) eBody (encE E) :=
    ComputableInPolyTime.listGetDWithInput (hp.comp' (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_sub' hk (.const 1)) 0
  have hcur : ComputableInPolyTime
      (fun q : ((ℕ × E) × List E) × ℕ => q.1.2.getD q.2 0) eBody (encE E) :=
    ComputableInPolyTime.listGetDWithInput (hp.comp' (ComputableInPolyTime.fst _ _)) hk 0
  have hα_b : ComputableInPolyTime (fun q : ((ℕ × E) × List E) × ℕ => q.1.1.2) eBody (encE E) :=
    hα.comp' (ComputableInPolyTime.fst _ _)
  have hlhs : ComputableInPolyTime
      (fun q : ((ℕ × E) × List E) × ℕ => if q.2 = 0 then (0 : E) else q.1.2.getD (q.2 - 1) 0)
      eBody (encE E) :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hk (.const 0)) (.const 0) hprev
  have hrhs : ComputableInPolyTime
      (fun q : ((ℕ × E) × List E) × ℕ => q.1.1.2 * q.1.2.getD q.2 0) eBody (encE E) :=
    (computableInPolyTime_fieldMul E).comp' (hα_b.prod hcur)
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hL)
    ((computableInPolyTime_fieldSub E).comp' (hlhs.prod hrhs))

/-- Polynomial-time computability of `polySum`. -/
theorem computableInPolyTime_polySum :
    ComputableInPolyTime (fun p : ℕ × List (List E) => polySum p.1 p.2)
      (encPair encUnary (encMat E)) (encVec E) := by
  let eIn := encPair encUnary (encMat E)
  have hL : ComputableInPolyTime (fun p : ℕ × List (List E) => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hps : ComputableInPolyTime (fun p : ℕ × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × List (List E) => List.replicate p.1 (0 : E))
      eIn (encVec E) :=
    ComputableInPolyTime.replicate hL (.const 0)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List E) × List E => polyAdd q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encVec E)) (encVec E)) (encVec E) :=
    computableInPolyTime_polyAdd E
  exact (ComputableInPolyTime.foldlWith_spec hL hps hinit hstep
    (fun p _ acc => acc.length = p.1)
    (fun p => List.length_replicate)
    (fun p _ _ _ _ _ => length_polyAdd p.1 _ _)
    (size := fun p => p.1 * (2 * Fintype.card E + 1))
    (hL.polyBounded.mul (.const _))
    (fun p _ acc _ hacc => by rw [length_encVec, hacc])).1

/-- Polynomial-time computability of `polyMonomial E`. -/
theorem computableInPolyTime_polyMonomial :
    ComputableInPolyTime (fun p : ℕ × ℕ => polyMonomial E p.1 p.2)
      (encPair encUnary encUnary) (encVec E) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp' (ComputableInPolyTime.fst encUnary encUnary))
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _)))
      (.const 1) (.const 0))

/-- Polynomial-time computability of `polyPowTrunc`. -/
theorem computableInPolyTime_polyPowTrunc :
    ComputableInPolyTime (fun p : (ℕ × List E) × ℕ => polyPowTrunc p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encVec E)) encUnary) (encVec E) := by
  let eIn := encPair (encPair encUnary (encVec E)) encUnary
  have hL : ComputableInPolyTime (fun p : (ℕ × List E) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun p : (ℕ × List E) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : (ℕ × List E) × ℕ => psOne (E := E) p.1.1)
      eIn (encVec E) :=
    (computableInPolyTime_psOne E).comp' hL
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (par : ℕ × List E) (acc : List E) => polyMulTrunc par.1 par.2 acc)
    (ComputableInPolyTime.fst _ _) hn hinit (computableInPolyTime_polyMulTrunc E)
    (fun p _ acc => acc.length = p.1.1)
    (fun p => length_psOne p.1.1)
    (fun p _ _ _ _ => length_polyMulTrunc p.1.1 _ _)
    (size := fun p => p.1.1 * (2 * Fintype.card E + 1))
    (hL.polyBounded.mul (.const _))
    (fun p _ acc _ hacc => by rw [length_encVec, hacc])).1
  convert hit using 1
  funext q
  rcases q with ⟨⟨L, p⟩, n⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

end PolyAndAlgebraPolyTime

private def algMulTerm {E : Type*} [Semiring E]
    (s : (((ℕ × List (List (List (List E)))) × (List (List E) × List (List E))) × ℕ) × ℕ) (j : ℕ) :
    List E :=
  polyMulTrunc s.1.1.1.1
    (polyMulTrunc s.1.1.1.1 (s.1.1.2.1.getD s.2 []) (s.1.1.2.2.getD j []))
    (((s.1.1.1.2.getD s.2 []).getD j []).getD s.1.2 [])

private def algMulFlat {E : Type*} [Semiring E]
    (p : (ℕ × List (List (List (List E)))) × (List (List E) × List (List E))) (c : ℕ) :
    List (List E) :=
  (List.range p.1.2.length).flatMap fun i =>
    (List.range p.1.2.length).map (algMulTerm ((p, c), i))

section PolyAndAlgebraPolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

private theorem computableInPolyTime_algMulTerm :
    ComputableInPolyTime
      (fun q : ((((ℕ × List (List (List (List E)))) × (List (List E) × List (List E))) × ℕ) × ℕ)
          × ℕ => algMulTerm q.1 q.2)
      (encPair (encPair (encPair
        (encPair (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E)))
        encUnary) encUnary) encUnary) (encVec E) := by
  let eIn := encPair (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E))
  let eC := encPair eIn encUnary
  let eCI := encPair eC encUnary
  let eCIJ := encPair eCI encUnary
  have hp := (ComputableInPolyTime.fst eIn encUnary).comp'
    ((ComputableInPolyTime.fst eC encUnary).comp' (ComputableInPolyTime.fst eCI encUnary))
  have hqL := ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp' hp
  have hqT := ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp' hp
  have hqa := ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)).comp' hp
  have hqb := ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)).comp' hp
  have hc := (ComputableInPolyTime.snd eIn encUnary).comp'
    ((ComputableInPolyTime.fst eC encUnary).comp' (ComputableInPolyTime.fst eCI encUnary))
  have hi := (ComputableInPolyTime.snd eC encUnary).comp' (ComputableInPolyTime.fst eCI encUnary)
  have hj := ComputableInPolyTime.snd eCI encUnary
  have hai := ComputableInPolyTime.listGetDWithInput hqa hi []
  have hbj := ComputableInPolyTime.listGetDWithInput hqb hj []
  have hprod := computableInPolyTime_comp3 (computableInPolyTime_polyMulTrunc E) hqL hai hbj
  have hTi := ComputableInPolyTime.listGetDWithInput hqT hi []
  have hTij := ComputableInPolyTime.listGetDWithInput hTi hj []
  have hTijc := ComputableInPolyTime.listGetDWithInput hTij hc []
  have hres := computableInPolyTime_comp3 (computableInPolyTime_polyMulTrunc E) hqL hprod hTijc
  exact computableInPolyTime_of_fun_eq hres fun _ => rfl

/-- Polynomial-time computability of `algMul`. -/
theorem computableInPolyTime_algMul :
    ComputableInPolyTime
      (fun p : (ℕ × List (List (List (List E)))) × (List (List E) × List (List E)) =>
        algMul p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E))) (encMat E) := by
  let eIn := encPair (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E))
  have hL := (ComputableInPolyTime.fst encUnary (encTensor E)).comp'
    (ComputableInPolyTime.fst (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E)))
  have hT := (ComputableInPolyTime.snd encUnary (encTensor E)).comp'
    (ComputableInPolyTime.fst (encPair encUnary (encTensor E)) (encPair (encMat E) (encMat E)))
  have hD := (ComputableInPolyTime.length_list (encList (encMat E))).comp' hT
  have hrangeD := ComputableInPolyTime.range.comp' hD
  let eC := encPair eIn encUnary
  let eCI := encPair eC encUnary
  have hrangeC := hrangeD.comp' (ComputableInPolyTime.fst eIn encUnary)
  have hrangeCI := hrangeC.comp' (ComputableInPolyTime.fst eC encUnary)
  have hinner := ComputableInPolyTime.mapWithInput (f := algMulTerm) hrangeCI
    (computableInPolyTime_algMulTerm E)
  have hflat_raw := ComputableInPolyTime.flatMapWith (encB := encVec E) hinner
    ComputableInPolyTime.id' hrangeC
  have hflat : ComputableInPolyTime
      (fun c : ((ℕ × List (List (List (List E)))) × (List (List E) × List (List E))) × ℕ =>
        algMulFlat c.1 c.2) eC (encMat E) := by
    convert hflat_raw using 1
    funext ⟨p, c⟩
    rfl
  have hsum := (computableInPolyTime_polySum E).comp'
    ((hL.comp' (ComputableInPolyTime.fst eIn encUnary)).prod hflat)
  have hres := ComputableInPolyTime.mapWithInput (f := fun p c => polySum p.1.1 (algMulFlat p c))
    hrangeD hsum
  convert hres using 1
  funext ⟨⟨L, T⟩, a, b⟩
  rfl

/-- Polynomial-time computability of `algPowPos`. -/
theorem computableInPolyTime_algPowPos :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ =>
        algPowPos p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encTensor E)) (encMat E)) encUnary) (encMat E) := by
  let ePar := encPair (encPair encUnary (encTensor E)) (encMat E)
  let eIn := encPair ePar encUnary
  have hL : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hT : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ => p.1.1.2)
      eIn (encTensor E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hw : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ => p.1.2) eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hn1 : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ => p.2 - 1) eIn encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.snd _ _) (.const 1)
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ => p.1.1.2.length)
      eIn encUnary :=
    (ComputableInPolyTime.length_list (encList (encMat E))).comp' hT
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List (List (List E)))) × List (List E)) × List (List E) =>
        algMul q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair ePar (encMat E)) (encMat E) :=
    (computableInPolyTime_algMul E).comp'
      (((ComputableInPolyTime.fst (encPair encUnary (encTensor E)) (encMat E)).comp'
          (ComputableInPolyTime.fst ePar (encMat E))).prod
        (((ComputableInPolyTime.snd (encPair encUnary (encTensor E)) (encMat E)).comp'
            (ComputableInPolyTime.fst ePar (encMat E))).prod
          (ComputableInPolyTime.snd ePar (encMat E))))
  let sizeFn : ((ℕ × List (List (List (List E)))) × List (List E)) × ℕ → ℕ := fun p =>
    (encMat E p.1.2).length +
      p.1.1.2.length * (2 * (p.1.1.1 * (2 * Fintype.card E + 1)) + 1)
  have hw_len_pb : PolyBounded (fun p => (eIn p).length) (fun p => (encMat E p.1.2).length) :=
    PolyBounded.self.mono fun p => by
      simp only [eIn, ePar, length_encPair]
      omega
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    hw_len_pb.add
      (hD.polyBounded.mul
        (((PolyBounded.const 2).mul (hL.polyBounded.mul (.const _))).add (.const 1)))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (par : (ℕ × List (List (List (List E)))) × List (List E)) (acc : List (List E)) =>
      algMul par.1.1 par.1.2 par.2 acc)
    (ComputableInPolyTime.fst ePar encUnary) hn1 hw hstep
    (fun p t acc =>
      (t = 0 ∧ acc = p.1.2) ∨
        (acc.length = p.1.1.2.length ∧ ∀ r ∈ acc, r.length = p.1.1.1))
    (fun _ => Or.inl ⟨rfl, rfl⟩)
    (fun p _ _ _ _ => Or.inr ⟨length_algMul p.1.1.1 _ _ _, fun _ hr => length_mem_algMul hr⟩)
    (size := sizeFn) hsize
    (fun p _ acc _ hinv => by
      rcases hinv with ⟨_, rfl⟩ | ⟨hlen, hrows⟩
      · exact Nat.le_add_right _ _
      · have h1 := length_encMat_le E (W := p.1.1.1) (fun r hr => (hrows r hr).le)
        rw [hlen] at h1
        exact h1.trans (Nat.le_add_left _ _))).1
  convert hit using 1
  funext q
  rcases q with ⟨⟨⟨L, T⟩, w⟩, n⟩
  dsimp only
  cases n with
  | zero => rfl
  | succ k =>
    have hrec : ∀ m : ℕ, algPowPos L T w (m + 1) = (algMul L T w)^[m] w := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← ih]
        rfl
    simpa [Nat.succ_sub_one] using hrec k

/-- Polynomial-time computability of `psShiftRight`. -/
theorem computableInPolyTime_psShiftRight :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List E => psShiftRight p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair encUnary encUnary) (encVec E)
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × List E => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List E => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × List E => p.2) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hN)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le.comp'
        ((hs.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.listGetDWithInput (hf.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.snd _ _)
          (hs.comp' (ComputableInPolyTime.fst _ _))) 0)
      (.const 0))

end PolyAndAlgebraPolyTime

/-! ### 3. Point Enumeration and Denominator Recurrence in Polynomial Time -/

section PointsAndDenomsPolyTime

/-- Step function for bounded-size iteration of `gsPointsList`. -/
@[expose]
noncomputable def gsPointsStepCapped (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    (Q bound : ℕ) (st : ℕ × List (List E)) : ℕ × List (List E) :=
  let next := st.2.flatMap fun t => (gsFiberList E Q (t.getD st.1 0)).map fun b => t ++ [b]
  (st.1 + 1, if next.length ≤ bound then next else [])

theorem gsPointsStepCapped_bounds {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (Q bound : ℕ) (st : ℕ × List (List E)) (hrow : ∀ v ∈ st.2, v.length = st.1 + 1) :
    (gsPointsStepCapped E Q bound st).1 = st.1 + 1 ∧
      (gsPointsStepCapped E Q bound st).2.length ≤ bound ∧
      ∀ v ∈ (gsPointsStepCapped E Q bound st).2, v.length = st.1 + 2 := by
  dsimp only [gsPointsStepCapped]
  refine ⟨rfl, by split_ifs with hle <;> [exact hle; exact Nat.zero_le _], fun v hv => ?_⟩
  split_ifs at hv
  · simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨u, hu, _, _, rfl⟩ := hv; simp [hrow u hu]
  · cases hv

/-- Size-guarded version of `gsPointsList` agreeing with `gsPointsList E Q m` whenever
`1 < Q`, `Fintype.card E = Q ^ 2`, and `Q ^ m ≤ D`. -/
@[expose]
noncomputable def gsPointsListCapped (E : Type*) [Field E] [Fintype E] [DecidableEq E]
    (Q m D : ℕ) : List (List E) :=
  ((gsPointsStepCapped E Q (Q * Q * D))^[m] (0, (gsOmegaList E Q).map fun a => [a])).2

theorem gsPointsListCapped_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {m D : ℕ} (hD : Q ^ m ≤ D) :
    gsPointsListCapped E Q m D = gsPointsList E Q m := by
  have hinv : ∀ k : ℕ, k ≤ m →
      (gsPointsStepCapped E Q (Q * Q * D))^[k] (0, (gsOmegaList E Q).map fun a => [a]) =
        (k, gsPointsList E Q k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [gsPointsStepCapped]
      have hlen : (gsPointsList E Q (k + 1)).length = (Q - 1) * Q ^ (k + 2) :=
        length_gsPointsList hQ hcard (k + 1)
      have hpow : Q ^ (k + 1) ≤ D := (Nat.pow_le_pow_right (by omega) hk).trans hD
      have hle : (gsPointsList E Q (k + 1)).length ≤ Q * Q * D := by
        rw [hlen, show Q ^ (k + 2) = Q * Q ^ (k + 1) by rw [pow_succ']]
        have h1 : (Q - 1) * (Q * Q ^ (k + 1)) ≤ Q * (Q * Q ^ (k + 1)) :=
          Nat.mul_le_mul_right _ (Nat.sub_le Q 1)
        have h2 : Q * (Q * Q ^ (k + 1)) = Q * Q * Q ^ (k + 1) := by ring
        exact h1.trans (h2 ▸ Nat.mul_le_mul_left (Q * Q) hpow)
      change (k + 1, if (gsPointsList E Q (k + 1)).length ≤ Q * Q * D then
        gsPointsList E Q (k + 1) else []) = _
      rw [ite_eq_left hle]
  exact congrArg Prod.snd (hinv m le_rfl)

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of `gsPointsListCapped E Q` in unary `(m, D)`. -/
theorem computableInPolyTime_gsPointsListCapped (Q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => gsPointsListCapped E Q p.1 p.2)
      (encPair encUnary encUnary) (encMat E) := by
  let eIn := encPair encUnary encUnary
  let eSt := encPair encUnary (encMat E)
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hD : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hbound : ComputableInPolyTime (fun p : ℕ × ℕ => Q * Q * p.2) eIn encUnary :=
    ComputableInPolyTime.unary_mul' (.const (Q * Q)) hD
  have hfib : ComputableInPolyTime (gsFiberList E Q) (encE E) (encVec E) :=
    ComputableInPolyTime.of_finite _
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List (List E)) => gsPointsStepCapped E Q q.1 q.2)
      (encPair encUnary eSt) eSt := by
    let eQ := encPair encUnary eSt
    have hbd : ComputableInPolyTime (fun q : ℕ × (ℕ × List (List E)) => q.1) eQ encUnary :=
      ComputableInPolyTime.fst _ _
    have hk : ComputableInPolyTime (fun q : ℕ × (ℕ × List (List E)) => q.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hlst : ComputableInPolyTime (fun q : ℕ × (ℕ × List (List E)) => q.2.2) eQ (encMat E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    have hnext : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List (List E)) =>
          q.2.2.flatMap fun t => (gsFiberList E Q (t.getD q.2.1 0)).map fun b => t ++ [b])
        eQ (encMat E) := by
      refine ComputableInPolyTime.flatMapWithInput hlst ?_
      have ht_el : ComputableInPolyTime
          (fun r : (ℕ × (ℕ × List (List E))) × List E => r.2.getD r.1.2.1 0)
          (encPair eQ (encVec E)) (encE E) :=
        ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
          (hk.comp' (ComputableInPolyTime.fst _ _)) 0
      exact ComputableInPolyTime.mapWithInput (hfib.comp' ht_el)
        ((ComputableInPolyTime.listAppend (encE E)).comp'
          (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.cons (encE E)).comp'
              ((ComputableInPolyTime.snd _ _).prod (.const [])))))
    have hguard : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List (List E)) =>
          let next := q.2.2.flatMap fun t =>
            (gsFiberList E Q (t.getD q.2.1 0)).map fun b => t ++ [b]
          if next.length ≤ q.1 then next else [])
        eQ (encMat E) :=
      ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp'
          (((ComputableInPolyTime.length_list (encVec E)).comp' hnext).prod hbd))
        hnext (.const [])
    exact (ComputableInPolyTime.unary_add' hk (.const 1)).prod hguard
  let initPts : List (List E) := (gsOmegaList E Q).map fun a => [a]
  let c0 : ℕ := initPts.length
  let sizeFn : ℕ × ℕ → ℕ := fun p =>
    2 * p.1 + 1 +
      (c0 + Q * Q * p.2) * (2 * ((p.1 + 1) * (2 * Fintype.card E + 1)) + 1)
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    (((PolyBounded.const 2).mul hm.polyBounded).add (.const 1)).add
      (((PolyBounded.const c0).add ((PolyBounded.const (Q * Q)).mul hD.polyBounded)).mul
        (((PolyBounded.const 2).mul
          ((hm.polyBounded.add (.const 1)).mul (.const _))).add (.const 1)))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := gsPointsStepCapped E Q) hbound hm (.const (0, initPts)) hstep
    (fun p t st => st.1 = t ∧ st.2.length ≤ c0 + Q * Q * p.2 ∧
      ∀ v ∈ st.2, v.length = t + 1)
    (fun _ => ⟨rfl, Nat.le_add_right _ _, fun v hv => by
      simp only [initPts, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv; rfl⟩)
    (fun p t st _ ⟨h1, _, h3⟩ => by
      obtain ⟨hb1, hb2, hb3⟩ := gsPointsStepCapped_bounds Q (Q * Q * p.2) st (h1 ▸ h3)
      exact ⟨by omega, hb2.trans (Nat.le_add_left _ _), fun v hv => by rw [hb3 v hv, h1]⟩)
    (size := sizeFn) hsize
    (fun p t st ht ⟨h1, h2, h3⟩ => by
      have hmat := length_encMat_le E (W := p.1 + 1) (fun v hv => by rw [h3 v hv]; omega)
      have hmul : st.2.length * (2 * ((p.1 + 1) * (2 * Fintype.card E + 1)) + 1) ≤
          (c0 + Q * Q * p.2) * (2 * ((p.1 + 1) * (2 * Fintype.card E + 1)) + 1) :=
        Nat.mul_le_mul_right _ h2
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate, sizeFn]
      omega)).1
  exact (ComputableInPolyTime.snd encUnary (encMat E)).comp' hit

/-- Polynomial-time computability of `gsDenomListStep` for fixed `Q`. -/
theorem computableInPolyTime_gsDenomListStep (Q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × (List E × List E) => gsDenomListStep p.1 Q p.2)
      (encPair encUnary (encPair (encVec E) (encVec E))) (encPair (encVec E) (encVec E)) := by
  let eIn := encPair encUnary (encPair (encVec E) (encVec E))
  have hL : ComputableInPolyTime (fun p : ℕ × (List E × List E) => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun p : ℕ × (List E × List E) => p.2.1) eIn (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have he : ComputableInPolyTime (fun p : ℕ × (List E × List E) => p.2.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  have hpp := (computableInPolyTime_polyMulTrunc E).comp' ((hL.prod hp).prod hp)
  have hpNext := (computableInPolyTime_polyMulTrunc E).comp' ((hL.prod hpp).prod he)
  have hpQ1 := (computableInPolyTime_polyPowTrunc E).comp' ((hL.prod hp).prod (.const (Q - 1)))
  have heBase := (computableInPolyTime_polyMulTrunc E).comp' ((hL.prod hpQ1).prod he)
  have heNext := (computableInPolyTime_polyPowTrunc E).comp' ((hL.prod heBase).prod (.const Q))
  exact hpNext.prod heNext

end PointsAndDenomsPolyTime

/-- Helper step for `gsDenomList` iteration. -/
private def gsDenomIterStep {E : Type*} [Semiring E] (Q L : ℕ)
    (st : (List E × List E) × List (List E × List E)) :
    (List E × List E) × List (List E × List E) :=
  let nxt := gsDenomListStep L Q st.1
  (nxt, st.2 ++ [nxt])

section PointsAndDenomsPolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

private theorem computableInPolyTime_gsDenomIterStep (Q : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ × ((List E × List E) × List (List E × List E)) => gsDenomIterStep Q q.1 q.2)
      (encPair encUnary (encPair (encPair (encVec E) (encVec E))
        (encList (encPair (encVec E) (encVec E)))))
      (encPair (encPair (encVec E) (encVec E)) (encList (encPair (encVec E) (encVec E)))) := by
  let ePV := encPair (encVec E) (encVec E)
  let eSt := encPair ePV (encList ePV)
  let eQ := encPair encUnary eSt
  have hqL : ComputableInPolyTime
      (fun q : ℕ × ((List E × List E) × List (List E × List E)) => q.1) eQ encUnary :=
    ComputableInPolyTime.fst encUnary eSt
  have hlast : ComputableInPolyTime
      (fun q : ℕ × ((List E × List E) × List (List E × List E)) => q.2.1) eQ ePV :=
    (ComputableInPolyTime.fst ePV (encList ePV)).comp' (ComputableInPolyTime.snd encUnary eSt)
  have hlst : ComputableInPolyTime
      (fun q : ℕ × ((List E × List E) × List (List E × List E)) => q.2.2) eQ (encList ePV) :=
    (ComputableInPolyTime.snd ePV (encList ePV)).comp' (ComputableInPolyTime.snd encUnary eSt)
  have hnxt := (computableInPolyTime_gsDenomListStep E Q).comp' (hqL.prod hlast)
  have hsing := (ComputableInPolyTime.cons ePV).comp' (hnxt.prod (.const []))
  exact hnxt.prod ((ComputableInPolyTime.listAppend ePV).comp' (hlst.prod hsing))

/-- Polynomial-time computability of `gsDenomList E L Q m` in unary `(L, m)`. -/
theorem computableInPolyTime_gsDenomList (Q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => gsDenomList E p.1 Q p.2)
      (encPair encUnary encUnary) (encList (encPair (encVec E) (encVec E))) := by
  let eIn := encPair encUnary encUnary
  let ePV := encPair (encVec E) (encVec E)
  let eSt := encPair ePV (encList ePV)
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  let init0 (L : ℕ) : List E × List E :=
    (polyAdd L (polyMonomial E L (Q - 1)) (psOne L), polyMonomial E L Q)
  have hinit0 :=
    ((computableInPolyTime_polyAdd E).comp'
      ((hL.prod ((computableInPolyTime_polyMonomial E).comp' (hL.prod (.const (Q - 1))))).prod
        ((computableInPolyTime_psOne E).comp' hL))).prod
      ((computableInPolyTime_polyMonomial E).comp' (hL.prod (.const Q)))
  have hinit := hinit0.prod ((ComputableInPolyTime.cons ePV).comp' (hinit0.prod (.const [])))
  let pairBd (L : ℕ) : ℕ := 2 * (L * (2 * Fintype.card E + 1)) + 1 + L * (2 * Fintype.card E + 1)
  let sizeFn (p : ℕ × ℕ) : ℕ :=
    2 * pairBd p.1 + 1 + (p.2 + 1) * (2 * pairBd p.1 + 1)
  have hpair_pb : PolyBounded (fun p : ℕ × ℕ => (eIn p).length) (fun p => pairBd p.1) :=
    (((PolyBounded.const 2).mul (hL.polyBounded.mul (.const _))).add (.const 1)).add
      (hL.polyBounded.mul (.const _))
  have hsize : PolyBounded (fun p : ℕ × ℕ => (eIn p).length) sizeFn :=
    (((PolyBounded.const 2).mul hpair_pb).add (.const 1)).add
      ((hm.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul hpair_pb).add (.const 1)))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := gsDenomIterStep (E := E) Q) hL hm hinit (computableInPolyTime_gsDenomIterStep E Q)
    (fun p t st => st.1.1.length = p.1 ∧ st.1.2.length = p.1 ∧ st.2.length = t + 1 ∧
      ∀ pe ∈ st.2, pe.1.length = p.1 ∧ pe.2.length = p.1)
    (fun p => ⟨length_polyAdd p.1 _ _, length_polyMonomial E p.1 Q, rfl, fun pe hpe => by
      simp only [List.mem_singleton] at hpe; rw [hpe]
      exact ⟨length_polyAdd p.1 _ _, length_polyMonomial E p.1 Q⟩⟩)
    (fun p t st _ ⟨_, _, hlen, hall⟩ =>
      ⟨length_polyMulTrunc p.1 _ _, length_polyPowTrunc p.1 _ Q, by simp [gsDenomIterStep, hlen],
        fun pe hpe => by
          rcases List.mem_append.mp hpe with h1 | h2
          · exact hall pe h1
          · simp only [List.mem_singleton] at h2; rw [h2]
            exact ⟨length_polyMulTrunc p.1 _ _, length_polyPowTrunc p.1 _ Q⟩⟩)
    (size := sizeFn) hsize
    (fun p t st ht ⟨h1, h2, h3, hall⟩ => by
      have hpair_enc : ∀ pe : List E × List E, pe.1.length = p.1 → pe.2.length = p.1 →
          (ePV pe).length = pairBd p.1 := fun pe ha hb => by
        simp only [ePV, length_encPair, length_encVec, ha, hb, pairBd]
      have hlst_enc := length_encList_le (enc := ePV) (B := pairBd p.1)
        (fun pe hpe => (hpair_enc pe (hall pe hpe).1 (hall pe hpe).2).le)
      have hmul : st.2.length * (2 * pairBd p.1 + 1) ≤ (p.2 + 1) * (2 * pairBd p.1 + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hst1 := hpair_enc st.1 h1 h2
      simp only [ePV, length_encPair, length_encVec, h1, h2, sizeFn, pairBd] at hst1 hlst_enc hmul ⊢
      omega)).1
  have hsnd := (ComputableInPolyTime.snd ePV (encList ePV)).comp' hit
  refine computableInPolyTime_of_fun_eq hsnd fun q => ?_
  rcases q with ⟨L, m⟩
  dsimp only
  have hrec : ∀ k : ℕ,
      ((gsDenomIterStep (E := E) Q L)^[k] (init0 L, [init0 L])).2 = gsDenomList E L Q k ∧
      ((gsDenomIterStep (E := E) Q L)^[k] (init0 L, [init0 L])).1 =
        (gsDenomList E L Q k).getD k ([], []) ∧
      (gsDenomList E L Q k).length = k + 1 := by
    intro k
    induction k with
    | zero => simp [gsDenomList_zero, init0]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h2, h1, hlen⟩ := ih
      simp only [gsDenomIterStep, h1, h2, gsDenomList_succ]
      refine ⟨trivial, ?_, by simp [hlen]⟩
      simp [List.getD_eq_getElem?_getD, hlen]
  exact (hrec m).1.symm

end PointsAndDenomsPolyTime

end PaperLib.Computability
