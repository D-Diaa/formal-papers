module

public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
import PaperLib.Computability.Complexity.PromiseCSP.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# NP-Hardness of Promise CSPs via Bounded Coordinate Selections

This module proves under standard Lean axioms:

1. Membership of every finite-template $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ in `PromiseNP`.
2. The bounded-selection NP-hardness criterion of Barto–Bulín–Krokhin–Opršal (2021) for
   arbitrary parameters $K, L > 0$, proved unconditionally from `GapLabelCover` via the
   $(L + 1)$-layered adjacent-layer product reduction and finite-sum averaging.
3. The specialization to templates whose polymorphism minion maps homomorphically to a non-regular
   finite monoidal minion $\mathscr{M}_{M, a}$.

## Main definitions

- `PaperLib.Computability.PCSP.Minion.HasBoundedSelection` and `Minion.HasChainSelection`:
  the $(K, L)$-bounded and chain coordinate selection criteria on an abstract minion.

## Main results

- `PaperLib.Computability.PCSP.pcspProblem_mem_promiseNP`: every finite-template PCSP belongs to
  `PromiseNP`.
- `PaperLib.Computability.PCSP.npHard_of_chainSelection` and `npHard_of_boundedSelection`: if
  $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ satisfies the $(K, L)$-chain or bounded-selection
  criterion for $K, L > 0$, then $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is `PromiseProblem.NPHard`.
- `PaperLib.Computability.PCSP.npHard_of_minionHom_monoidalMinion_not_isRegular`: specialization to
  non-regular finite monoidal minions $\mathscr{M}_{M, a}$.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- A. Brandts, M. Wrochna, and S. Živný, *The complexity of promise SAT on non-Boolean domains*,
  ACM Trans. Comput. Theory 13(4), Article 26, 2021, doi:10.1145/3470867.
- A. Larrauri and S. Živný, *Solving promise equations over monoids and groups*, ACM Trans.
  Comput. Logic 26(1), Article 3, 2024, doi:10.1145/3698106.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Cslib.Logic Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Auxiliary finite-sum and fold helpers -/

private theorem foldl_sum_fin {m : ℕ} (f : Fin m → ℕ) :
    (List.finRange m).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin m, f j := by
  have haux : ∀ (l : List (Fin m)) (acc : ℕ),
      l.foldl (fun acc j => acc + f j) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [haux, Nat.zero_add]
  simpa [Finset.sum_map] using (Fin.sum_univ_def f).symm

/-! ### `PromiseNP` membership of finite-template PCSPs -/

private def colorOf (m : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
  (List.range m).foldl (fun acc c => if w.getD (u * m + c) false then c else acc) 0

private theorem colorOf_lt {m : ℕ} (hm : 0 < m) (w : List Bool) (u : ℕ) :
    colorOf m w u < m := by
  unfold colorOf
  suffices h : ∀ (l : List ℕ) (acc : ℕ), acc < m → (∀ c ∈ l, c < m) →
      l.foldl (fun acc c => if w.getD (u * m + c) false then c else acc) acc < m from
    h (List.range m) 0 hm (fun c hc => List.mem_range.mp hc)
  intro l acc hacc hl
  induction l generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    split_ifs
    · exact hl c List.mem_cons_self
    · exact hacc

private theorem colorOf_eq_of_unique {m : ℕ} (w : List Bool) (u c₀ : ℕ) (hc₀ : c₀ < m)
    (h1 : w.getD (u * m + c₀) false = true)
    (h2 : ∀ c < m, c ≠ c₀ → w.getD (u * m + c) false = false) :
    colorOf m w u = c₀ := by
  unfold colorOf
  have haux : ∀ (l : List ℕ) (acc : ℕ), (∀ c ∈ l, c < m) →
      (c₀ ∈ l → l.foldl (fun acc c => if w.getD (u * m + c) false then c else acc) acc = c₀) ∧
      (c₀ ∉ l → acc = c₀ →
        l.foldl (fun acc c => if w.getD (u * m + c) false then c else acc) acc = c₀) := by
    intro l
    induction l with
    | nil => intro acc _; exact ⟨fun h => by simp at h, fun _ ha => ha⟩
    | cons c cs ih =>
      intro acc hl
      have hcs : ∀ x ∈ cs, x < m := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      constructor
      · intro hmem
        simp only [List.foldl_cons]
        by_cases hcc : c = c₀
        · subst hcc; simp only [h1, ↓reduceIte]
          by_cases hm' : c ∈ cs
          · exact (ih c hcs).1 hm'
          · exact (ih c hcs).2 hm' rfl
        · simp only [h2 c (hl c List.mem_cons_self) hcc, Bool.false_eq_true, ↓reduceIte]
          exact (ih acc hcs).1 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hcc))
      · intro hnmem hacc
        simp only [List.foldl_cons]
        have hcc : c ≠ c₀ := fun h => hnmem (h ▸ List.mem_cons_self)
        simp only [h2 c (hl c List.mem_cons_self) hcc, Bool.false_eq_true, ↓reduceIte]
        exact (ih acc hcs).2 (fun hm => hnmem (List.mem_cons_of_mem _ hm)) hacc
  exact (haux (List.range m) 0 (fun c hc => List.mem_range.mp hc)).1 (List.mem_range.mpr hc₀)

private theorem computableInPolyTime_colorOf (m : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => colorOf m p.1 p.2)
      (encPair encBits encUnary) encUnary := by
  unfold colorOf
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := id) (list := fun _ => List.range m) (init := fun _ => 0)
    (step := fun (p : List Bool × ℕ) (acc c : ℕ) =>
      if p.1.getD (p.2 * m + c) false then c else acc)
    id' (const (List.range m)) (const 0) ?_ (fun _ _ acc => acc ≤ m) (fun _ => Nat.zero_le m) ?_
    (size := fun _ => m) (.const m) (fun _ _ acc _ hacc => by simpa [encUnary_apply] using hacc)).1
  · refine ite' (bitsGetDWithInput (by fun_prop) (by fun_prop) false) (by fun_prop) (by fun_prop)
  · intro _ _ acc c hpref hacc
    have hcm : c < m := List.mem_range.mp (hpref.subset (by simp))
    split_ifs <;> omega

/-- Every finite-template Promise CSP belongs to `PromiseNP`. -/
theorem pcspProblem_mem_promiseNP {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Finite B] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) :
    pcspProblem v A B hAB ∈ PromiseNP encStructure := by
  classical
  let := Fintype.ofFinite B
  rw [mem_PromiseNP_iff]
  by_cases hB : IsEmpty B
  · let V : EncodedStructure × List Bool → Bool := fun p =>
      v.checkShape p.1 && (p.1.1 == 0) && (List.finRange v.count).all fun i =>
        if h : v.arity i = 0 then
          !(p.1.2.getD i.val []).getD 0 false ||
            decide (RelMap (v.symbol i).2 (fun j => isEmptyElim (Fin.cast h j) :
              Fin (v.symbol i).1 → B))
        else true
    refine ⟨0, V, ?_, ?_, ?_⟩
    · dsimp [V]
      refine bool_and' (bool_and' (Vocabulary.computableInPolyTime_checkShape.comp
        (fst encStructure encBits)) (by fun_prop)) (allConst _ fun i _ => ?_)
      by_cases har : v.arity i = 0
      · simp only [har, dite_true]
        exact bool_or' (bool_not.comp (bitsGetDWithInput
          (listGetDWithInput ((snd encUnary (encList encBits)).comp (fst encStructure encBits))
            (const i.val) []) (const 0) false)) (const _)
      · simp only [har, dite_false]; exact const true
    · intro a ha
      rw [mem_yes_pcspProblem] at ha
      let := v.decode a
      rcases ha.2 with ⟨fA⟩; rcases hAB with ⟨g⟩
      let fB : Fin a.1 →[L] B := g.comp fA
      have ha0 : a.1 = 0 := by
        by_contra hne; exact hB.false (fB ⟨0, Nat.pos_of_ne_zero hne⟩)
      refine ⟨[], by simp, ?_⟩
      dsimp [V]
      rw [Bool.and_eq_true, Bool.and_eq_true, Vocabulary.checkShape_eq_true_iff, beq_iff_eq,
        List.all_eq_true]
      refine ⟨⟨ha.1, ha0⟩, fun i _ => ?_⟩
      by_cases har : v.arity i = 0
      · simp only [har, dite_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hget : (a.2.getD i.val []).getD 0 false = true
        · right
          have hrel : (v.decode a).RelMap (v.symbol i).2
              (fun j => Fin.elim0 (Fin.cast har j)) := by
            change (v.table a (v.symbol i)).getD (tupleIndex _) false = true
            have hidx : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
            have ht0 : tupleIndex (fun j : Fin (v.symbol i).1 =>
                (Fin.elim0 (Fin.cast har j) : Fin a.1)) = 0 := by
              rw [tupleIndex_apply]; apply Finset.sum_eq_zero; intro j _
              exact Fin.elim0 (Fin.cast har j)
            rw [Vocabulary.table, hidx, ht0]; exact hget
          have hmap := fB.map_rel (v.symbol i).2 _ hrel
          have hfun : (fun j : Fin (v.symbol i).1 => fB (Fin.elim0 (Fin.cast har j))) =
              (fun j => isEmptyElim (Fin.cast har j)) := by
            funext j; exact Fin.elim0 (Fin.cast har j)
          rwa [← hfun]
        · left; cases h : (a.2.getD i.val []).getD 0 false <;> simp_all
      · simp [har]
    · intro a ha w _
      rw [mem_no_pcspProblem] at ha
      let := v.decode a
      rw [Bool.eq_false_iff]; intro htrue; dsimp [V] at htrue
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at htrue
      rcases htrue with ⟨⟨_, ha0⟩, hall⟩
      refine ha.2.false
        { toFun := fun x => Fin.elim0 (ha0 ▸ x)
          map_fun' := fun f => isEmptyElim f
          map_rel' := fun {k} r x hx => ?_ }
      cases k with
      | zero =>
        let i : Fin v.count := v.symbol.symm ⟨0, r⟩
        have hsym : v.symbol i = ⟨0, r⟩ := Equiv.apply_symm_apply _ _
        have har : v.arity i = 0 := congrArg Sigma.fst hsym
        have hi := hall i (List.mem_finRange i)
        simp only [har, dite_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hi
        have hget : (a.2.getD i.val []).getD 0 false = true := by
          have ht0 : tupleIndex x = 0 := by
            rw [tupleIndex_apply]; apply Finset.sum_eq_zero; intro j _; exact Fin.elim0 j
          have h1 : (v.table a ⟨0, r⟩).getD (tupleIndex x) false = true := hx
          rw [Vocabulary.table, ht0] at h1; exact h1
        rcases hi with hfl | hrelB
        · rw [hget] at hfl; simp at hfl
        · have heq : ((fun x => Fin.elim0 (ha0 ▸ x)) ∘ x) = (isEmptyElim : Fin 0 → B) := by
            funext j; exact Fin.elim0 j
          rw [heq]
          have hcast : ∀ s : Σ n, L.Relations n, s = ⟨0, r⟩ →
              (∀ h : s.1 = 0, RelMap s.2 (fun j => (isEmptyElim (Fin.cast h j) : B)) →
                RelMap r (isEmptyElim : Fin 0 → B)) := by
            intro s hs; subst hs; intro _ hsr; exact hsr
          exact hcast (v.symbol i) hsym har hrelB
      | succ _ => exact Fin.elim0 (ha0 ▸ x 0)
  · rw [not_isEmpty_iff] at hB
    let m : ℕ := Fintype.card B
    have hm : 0 < m := Fintype.card_pos
    let eB : B ≃ Fin m := Fintype.equivFin B
    let tupleCode (a : EncodedStructure) (w : List Bool) (k : ℕ) (idx : ℕ) : ℕ :=
      (List.finRange k).foldl
        (fun acc j => acc + colorOf m w (idx / a.1 ^ j.val % a.1) * m ^ j.val) 0
    let evalRelCode (i : Fin v.count) (code : ℕ) : Bool :=
      (List.finRange (m ^ (v.symbol i).1)).any fun c =>
        (code == c.val) &&
          decide (RelMap (v.symbol i).2 (eB.symm ∘ finFunctionFinEquiv.symm c))
    let V : EncodedStructure × List Bool → Bool := fun p =>
      v.checkShape p.1 &&
        (List.finRange v.count).all fun i =>
          (List.range (p.1.1 ^ v.arity i)).all fun idx =>
            !(p.1.2.getD i.val []).getD idx false ||
              evalRelCode i (tupleCode p.1 p.2 (v.arity i) idx)
    refine ⟨Polynomial.C m * Polynomial.X, V, ?_, ?_, ?_⟩
    · dsimp [V]
      refine bool_and' (Vocabulary.computableInPolyTime_checkShape.comp
        (fst encStructure encBits)) (allConst _ fun i _ => ?_)
      have htab : ComputableInPolyTime (fun p : EncodedStructure × List Bool =>
          p.1.2.getD i.val []) (encPair encStructure encBits) encBits :=
        listGetDWithInput ((snd encUnary (encList encBits)).comp (fst encStructure encBits))
          (const i.val) []
      have hpow : ComputableInPolyTime (fun p : EncodedStructure × List Bool =>
          p.1.1 ^ v.arity i) (encPair encStructure encBits) encUnary :=
        (unary_pow (v.arity i)).comp ((fst encUnary (encList encBits)).comp
          (fst encStructure encBits))
      refine allWithInput (unary_range' hpow) ?_
      have hbit : ComputableInPolyTime (fun q : (EncodedStructure × List Bool) × ℕ =>
          !((q.1.1.2.getD i.val []).getD q.2 false))
          (encPair (encPair encStructure encBits) encUnary) encBool :=
        bool_not.comp (bitsGetDWithInput (htab.comp (fst _ _)) (snd _ _) false)
      have hcode : ComputableInPolyTime (fun q : (EncodedStructure × List Bool) × ℕ =>
          tupleCode q.1.1 q.1.2 (v.arity i) q.2)
          (encPair (encPair encStructure encBits) encUnary) encUnary := by
        dsimp [tupleCode]
        let encQ := encPair (encPair encStructure encBits) encUnary
        have hrev : ∀ (l : List (Fin (v.arity i)))
            (accFn : (EncodedStructure × List Bool) × ℕ → ℕ),
            ComputableInPolyTime accFn encQ encUnary →
            ComputableInPolyTime (fun q : (EncodedStructure × List Bool) × ℕ =>
              l.foldl (fun acc j =>
                acc + colorOf m q.1.2 (q.2 / q.1.1.1 ^ j.val % q.1.1.1) * m ^ j.val) (accFn q))
              encQ encUnary := by
          intro l
          induction l with
          | nil => intro accFn hacc; exact hacc
          | cons j js ih =>
            intro accFn hacc
            simp only [List.foldl_cons]
            refine ih _ (unary_add' hacc (unary_mul' ?_ (const (m ^ j.val))))
            have hdig : ComputableInPolyTime (fun q : (EncodedStructure × List Bool) × ℕ =>
                q.2 / q.1.1.1 ^ j.val % q.1.1.1) encQ encUnary :=
              unary_mod' (unary_div' (snd _ _) ((unary_pow j.val).comp
                ((fst encUnary (encList encBits)).comp ((fst encStructure encBits).comp
                  (fst _ _))))) ((fst encUnary (encList encBits)).comp
                ((fst encStructure encBits).comp (fst _ _)))
            exact (computableInPolyTime_colorOf m).comp
              (((snd encStructure encBits).comp (fst _ _)).prod hdig)
        exact hrev (List.finRange (v.arity i)) (fun _ => 0) (const 0)
      exact bool_or' hbit (anyConst _ fun c _ =>
        bool_and' (unary_beq hcode (const c.val)) (const _))
    · intro a ha
      rw [mem_yes_pcspProblem] at ha
      let := v.decode a
      rcases ha.2 with ⟨fA⟩; rcases hAB with ⟨g⟩
      let fB : Fin a.1 →[L] B := g.comp fA
      let Llen : ℕ := (encStructure a).length
      have ha_le : a.1 ≤ Llen := card_le_length_encStructure a
      let w : List Bool := (List.range (m * Llen)).map fun pos =>
        if hpos : pos / m < a.1 then decide ((eB (fB ⟨pos / m, hpos⟩)).val = pos % m) else false
      have hw_len : w.length = (Polynomial.C m * Polynomial.X).eval Llen := by
        simp [w, Polynomial.eval_mul, Polynomial.eval_X]
      have hcol : ∀ u : Fin a.1, colorOf m w u.val = (eB (fB u)).val := fun u => by
        apply colorOf_eq_of_unique w u.val (eB (fB u)).val (eB (fB u)).isLt
        · have hlt : u.val * m + (eB (fB u)).val < m * Llen := by
            have := (eB (fB u)).isLt
            calc u.val * m + (eB (fB u)).val < u.val * m + m := by omega
              _ = (u.val + 1) * m := by ring
              _ ≤ a.1 * m := Nat.mul_le_mul_right m u.isLt
              _ ≤ Llen * m := Nat.mul_le_mul_right m ha_le
              _ = m * Llen := Nat.mul_comm _ _
          rw [List.getD_eq_getElem _ _ (by simp [w, hlt]), List.getElem_map, List.getElem_range]
          have hdiv : (u.val * m + (eB (fB u)).val) / m = u.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm,
              Nat.div_eq_of_lt (eB (fB u)).isLt, Nat.zero_add]
          have hmod : (u.val * m + (eB (fB u)).val) % m = (eB (fB u)).val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eB (fB u)).isLt]
          simp [hdiv, hmod, u.isLt]
        · intro c hcm hcne
          have hlt : u.val * m + c < m * Llen := by
            calc u.val * m + c < u.val * m + m := by omega
              _ = (u.val + 1) * m := by ring
              _ ≤ a.1 * m := Nat.mul_le_mul_right m u.isLt
              _ ≤ Llen * m := Nat.mul_le_mul_right m ha_le
              _ = m * Llen := Nat.mul_comm _ _
          rw [List.getD_eq_getElem _ _ (by simp [w, hlt]), List.getElem_map, List.getElem_range]
          have hdiv : (u.val * m + c) / m = u.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hcm, Nat.zero_add]
          have hmod : (u.val * m + c) % m = c := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcm]
          simp [hdiv, hmod, u.isLt, Ne.symm hcne]
      refine ⟨w, hw_len, ?_⟩
      dsimp [V]
      rw [Bool.and_eq_true, Vocabulary.checkShape_eq_true_iff]
      refine ⟨ha.1, List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun idx hidx => ?_⟩
      have hidx_lt : idx < a.1 ^ v.arity i := List.mem_range.mp hidx
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hget : (a.2.getD i.val []).getD idx false = true
      · right
        let x : Fin (v.arity i) → Fin a.1 := finFunctionFinEquiv.symm ⟨idx, hidx_lt⟩
        have hrel : (v.decode a).RelMap (v.symbol i).2 x := by
          change (v.table a (v.symbol i)).getD (tupleIndex x) false = true
          have hidx' : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
          have htidx : tupleIndex x = idx := by
            dsimp [x]; simpa using tupleIndex_symm ⟨idx, hidx_lt⟩
          rw [Vocabulary.table, hidx', htidx]; exact hget
        have hmap := fB.map_rel (v.symbol i).2 x hrel
        let tB : Fin (v.symbol i).1 → Fin m := fun j => eB (fB (x j))
        have hcode_eq : tupleCode a w (v.arity i) idx = tupleIndex tB := by
          dsimp [tupleCode]
          rw [foldl_sum_fin, tupleIndex_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hxj : (x j).val = idx / a.1 ^ j.val % a.1 :=
            finFunctionFinEquiv_symm_apply_val ⟨idx, hidx_lt⟩ j
          rw [← hxj, hcol (x j)]
        dsimp [evalRelCode]; rw [List.any_eq_true]
        refine ⟨finFunctionFinEquiv tB, List.mem_finRange _, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨hcode_eq, ?_⟩
        have hcomp : (eB.symm ∘ finFunctionFinEquiv.symm (finFunctionFinEquiv tB) :
            Fin (v.symbol i).1 → B) = fun j => fB (x j) := by funext j; simp [tB]
        rw [hcomp]
        exact hmap
      · left; cases h : (a.2.getD i.val []).getD idx false <;> simp_all
    · intro a ha w _
      rw [mem_no_pcspProblem] at ha
      let := v.decode a
      rw [Bool.eq_false_iff]; intro htrue; dsimp [V] at htrue
      rw [Bool.and_eq_true, List.all_eq_true] at htrue
      rcases htrue with ⟨_, hall⟩
      let f : Fin a.1 → B := fun u => eB.symm ⟨colorOf m w u.val, colorOf_lt hm w u.val⟩
      refine ha.2.false
        { toFun := f
          map_fun' := fun g => isEmptyElim g
          map_rel' := fun {k} r x hx => ?_ }
      let i : Fin v.count := v.symbol.symm ⟨k, r⟩
      have hsym : v.symbol i = ⟨k, r⟩ := Equiv.apply_symm_apply _ _
      have har : v.arity i = k := congrArg Sigma.fst hsym
      let idx := tupleIndex x
      have hidx_lt : idx < a.1 ^ v.arity i := by rw [har]; exact tupleIndex_lt x
      have hi := List.all_eq_true.mp (hall i (List.mem_finRange i)) idx (List.mem_range.mpr hidx_lt)
      rw [Bool.or_eq_true, Bool.not_eq_true'] at hi
      have hget : (a.2.getD i.val []).getD idx false = true := hx
      rcases hi with hfl | heval
      · rw [hget] at hfl; simp at hfl
      · dsimp [evalRelCode] at heval; rw [List.any_eq_true] at heval
        rcases heval with ⟨c, _, hc⟩
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨hcode, hrelB⟩
        let tB : Fin (v.symbol i).1 → Fin m :=
          fun j => ⟨colorOf m w (idx / a.1 ^ j.val % a.1), colorOf_lt hm w _⟩
        have hcode_eq : tupleCode a w (v.arity i) idx = tupleIndex tB := by
          dsimp [tupleCode, Vocabulary.arity]; rw [foldl_sum_fin, tupleIndex_apply]
        have hc_eq : c = finFunctionFinEquiv tB := Fin.ext (hcode.symm.trans hcode_eq)
        rw [hc_eq, Equiv.symm_apply_apply] at hrelB
        have hcast : ∀ (s : Σ n, L.Relations n) (t : Fin s.1 → Fin m), s = ⟨k, r⟩ →
            RelMap s.2 (eB.symm ∘ t) →
            (∀ j : Fin s.1, (t j).val = colorOf m w (idx / a.1 ^ j.val % a.1)) →
            RelMap r (fun j => f (x j)) := by
          intro s t hs hrel ht; subst hs
          have hfun : eB.symm ∘ t = fun j => f (x j) := by
            funext j; dsimp [f]; congr 1; apply Fin.ext; rw [ht j]
            have hxj : (x j).val = idx / a.1 ^ j.val % a.1 := by
              have h1 := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv x) j
              simpa [idx, tupleIndex] using h1
            rw [hxj]
          rwa [← hfun]
        exact hcast (v.symbol i) tB hsym hrelB (fun _ => rfl)

/-! ### Bounded-selection hardness criterion (`[BBKO21]`) -/

/-- A minion `M` satisfies the **`(K, L)`-bounded coordinate selection condition** if its elements
can be partitioned into `L` classes (via `color : M.carrier n → Fin L`) with a coordinate selection
`sel p : Finset (Fin n)` of cardinality at most `K` such that every minor `M.minor π p = q`
between elements of the same color maps at least one selected coordinate of `p` into `sel q`. -/
def Minion.HasBoundedSelection (M : Minion) (K Lc : ℕ) : Prop :=
  ∃ (color : ∀ {n : ℕ} [NeZero n], M.carrier n → Fin Lc)
    (sel : ∀ {n : ℕ} [NeZero n], M.carrier n → Finset (Fin n)),
    (∀ {n : ℕ} [NeZero n] (p : M.carrier n), (sel p).card ≤ K) ∧
    (∀ {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m) (p : M.carrier n) (q : M.carrier m),
      color p = color q → M.minor π p = q → ∃ i ∈ sel p, π i ∈ sel q)

theorem Minion.hasBoundedSelection_iff (M : Minion) (K Lc : ℕ) :
    M.HasBoundedSelection K Lc ↔
      ∃ (color : ∀ {n : ℕ} [NeZero n], M.carrier n → Fin Lc)
        (sel : ∀ {n : ℕ} [NeZero n], M.carrier n → Finset (Fin n)),
        (∀ {n : ℕ} [NeZero n] (p : M.carrier n), (sel p).card ≤ K) ∧
        (∀ {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m) (p : M.carrier n) (q : M.carrier m),
          color p = color q → M.minor π p = q → ∃ i ∈ sel p, π i ∈ sel q) :=
  Iff.rfl

/-- Bounded coordinate selection pulls back along any minion homomorphism. -/
theorem MinionHom.hasBoundedSelection {M N : Minion} (ξ : MinionHom M N) {K Lc : ℕ}
    (h : N.HasBoundedSelection K Lc) : M.HasBoundedSelection K Lc := by
  rcases h with ⟨color, sel, hcard, hminor⟩
  refine ⟨fun p => color (ξ.toFun p), fun p => sel (ξ.toFun p), fun p => hcard (ξ.toFun p),
    fun π p q hcol hmin => ?_⟩
  exact hminor π (ξ.toFun p) (ξ.toFun q) hcol (by rw [← ξ.map_minor, hmin])

/-- Every non-regular element `a` of a finite monoid `M` gives a monoidal minion
$\mathscr{M}_{M, a}$ satisfying the `(|M|, 1)`-bounded selection condition. -/
theorem monoidalMinion_hasBoundedSelection_of_not_isRegular {M : Type*} [Monoid M] [Fintype M]
    {a : M} (ha : ¬ Monoid.IsRegular a) :
    (monoidalMinion a).HasBoundedSelection (Fintype.card M) 1 := by
  rcases monoidalMinion_relevantCoords_selection ha with ⟨I, hcard, hne, hpres⟩
  refine ⟨fun _ => 0, I, hcard, fun π p q _ hmin => ?_⟩
  rcases hne p with ⟨i, hi⟩
  exact ⟨i, hi, hmin ▸ hpres π p i hi⟩

/-- A minion `M` satisfies the **`(K, L)`-chain coordinate selection condition** if there exists a
coordinate selection `sel p : Finset (Fin n)` of cardinality at most `K` such that every functorial
`L`-chain of minors `p₀ → p₁ → ⋯ → p_L` has `j₁ < j₂` and `i ∈ sel (p j₁)` with
`π j₁ j₂ (le_of_lt hlt) i ∈ sel (p j₂)`. -/
@[expose] def Minion.HasChainSelection (M : Minion) (K Lc : ℕ) : Prop :=
  ∃ (sel : ∀ {n : ℕ} [NeZero n], M.carrier n → Finset (Fin n)),
    (∀ {n : ℕ} [NeZero n] (p : M.carrier n), (sel p).card ≤ K) ∧
    (∀ (arity : Fin (Lc + 1) → ℕ) [∀ j, NeZero (arity j)]
      (p : ∀ j : Fin (Lc + 1), M.carrier (arity j))
      (π : ∀ j₁ j₂ : Fin (Lc + 1), j₁ ≤ j₂ → Fin (arity j₁) → Fin (arity j₂)),
      (∀ j₁ j₂ (hle : j₁ ≤ j₂), M.minor (π j₁ j₂ hle) (p j₁) = p j₂) →
      (∀ j (x : Fin (arity j)), π j j le_rfl x = x) →
      (∀ j₁ j₂ j₃ (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (x : Fin (arity j₁)),
        π j₂ j₃ h₂₃ (π j₁ j₂ h₁₂ x) = π j₁ j₃ (h₁₂.trans h₂₃) x) →
      ∃ (j₁ j₂ : Fin (Lc + 1)) (hlt : j₁ < j₂),
        ∃ i ∈ sel (p j₁), π j₁ j₂ (le_of_lt hlt) i ∈ sel (p j₂))

/-- Bounded coordinate selection implies chain coordinate selection with the same parameters. -/
theorem Minion.HasBoundedSelection.hasChainSelection {M : Minion} {K Lc : ℕ}
    (h : M.HasBoundedSelection K Lc) : M.HasChainSelection K Lc := by
  rcases h with ⟨color, sel, hcard, hminor⟩
  refine ⟨sel, hcard, fun arity _ p π hmin _ _ => ?_⟩
  rcases Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (Lc + 1) => color (p j)) (by simp) with ⟨j₁, j₂, hne, hcol⟩
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hcol.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  rcases hminor (π j₁ j₂ (le_of_lt hlt)) (p j₁) (p j₂) hcol (hmin j₁ j₂ (le_of_lt hlt)) with
    ⟨i, hi, hj⟩
  exact ⟨j₁, j₂, hlt, i, hi, hj⟩

private theorem nonempty_of_hasChainSelection {L : FirstOrder.Language.{0, 0}}
    {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    {K Lc : ℕ} (hsel : (polymorphismMinion (L := L) A B).HasChainSelection K Lc) :
    Nonempty A := by
  by_contra hA; rw [not_nonempty_iff] at hA
  rcases hsel with ⟨sel, hcard, hchain⟩; rcases hAB with ⟨fAB⟩
  let u : ∀ (n : ℕ) [NeZero n], Polymorphism (L := L) A B n := fun n _ =>
    { toFun := fun x => isEmptyElim (x ⟨0, NeZero.pos n⟩)
      map_rel := fun {k} r M hM => by
        cases k with
        | zero =>
          have hA0 : RelMap r (isEmptyElim : Fin 0 → A) := by
            have heq : (fun i : Fin 0 => M i ⟨0, NeZero.pos n⟩) = (isEmptyElim : Fin 0 → A) :=
              funext fun i => Fin.elim0 i
            rw [← heq]; exact hM ⟨0, NeZero.pos n⟩
          have hB0 := fAB.map_rel r (isEmptyElim : Fin 0 → A) hA0
          have heq' : (fun i : Fin 0 => (isEmptyElim (M i ⟨0, NeZero.pos n⟩) : B)) =
              fun i => fAB (isEmptyElim i) := funext fun i => Fin.elim0 i
          rwa [heq']
        | succ _ => exact isEmptyElim (M 0 ⟨0, NeZero.pos n⟩) }
  have huniq : ∀ {n m : ℕ} [NeZero n] [NeZero m] (π : Fin n → Fin m),
      (polymorphismMinion (L := L) A B).minor π (u n) = u m := fun _ =>
    Polymorphism.ext (funext fun x => isEmptyElim (x ⟨0, NeZero.pos _⟩))
  have hlt : (sel (u (K + 1))).card < K + 1 := (hcard (u (K + 1))).trans_lt (Nat.lt_succ_self K)
  have hex : ∃ j₀ : Fin (K + 1), j₀ ∉ sel (u (K + 1)) := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hlt; omega
  rcases hex with ⟨j₀, hj₀⟩
  let π : ∀ j₁ j₂ : Fin (Lc + 1), j₁ ≤ j₂ → Fin (K + 1) → Fin (K + 1) :=
    fun j₁ j₂ _ => if j₁ = j₂ then id else fun _ => j₀
  rcases hchain (fun _ => K + 1) (fun _ => u (K + 1)) π (fun _ _ _ => huniq _)
      (fun _ _ => by simp [π])
      (fun j₁ j₂ j₃ h₁₂ h₂₃ x => by
        by_cases h1 : j₁ = j₂ <;> by_cases h2 : j₂ = j₃
        · subst h1 h2; simp [π]
        · subst h1; simp [π, h2]
        · subst h2; simp [π, h1]
        · have h13 : j₁ ≠ j₃ := ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne h₁₂ h1) h₂₃)
          simp [π, h1, h2, h13]) with ⟨j₁, j₂, hlt', _, _, hmem⟩
  simp only [π, hlt'.ne, ↓reduceIte] at hmem; exact hj₀ hmem

private abbrev LCBeta (kLC : ℕ) : Type :=
  Fin kLC → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))

private abbrev LCGamma (kLC : ℕ) : Type :=
  Fin kLC → Bool × (Fin 6 → Bool)

private abbrev LayerLabel (Lc : ℕ) (β γ : Type) (j : Fin (Lc + 1)) : Type :=
  (Fin j.val → γ) × (Fin (Lc - j.val) → β)

/-- **Chain-selection NP-hardness theorem** (Brandts–Wrochna–Živný 2021 / Barto–Bulín–Krokhin–Opršal
2021): if $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ admits a $(K, L)$-chain coordinate selection for
constants $K, L > 0$, then $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is `PromiseProblem.NPHard`. -/
theorem npHard_of_chainSelection {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Finite A] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) {K Lc : ℕ} (hK : 0 < K) (hLc : 0 < Lc)
    (hsel : (polymorphismMinion (L := L) A B).HasChainSelection K Lc) :
    PromiseProblem.NPHard encStructure (pcspProblem v A B hAB) := by
  classical
  let := Fintype.ofFinite A
  have hA : Nonempty A := nonempty_of_hasChainSelection hAB hsel
  rcases hsel with ⟨sel, hcard, hchain⟩
  let δ : ℝ := 1 / (2 * (K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one (by positivity)]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hL1 : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
    have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hL2 : (1 : ℝ) ≤ ((Lc : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  rcases exists_GapLabelCover_npHard hδ hδ1 with ⟨kLC, hkLC, hLC_hard⟩
  let encC : (LCBeta kLC → LCGamma kLC) ↪ List Bool :=
    encPi (encPi (encPair encBool (encPi encBool)))
  let β₀ : LCBeta kLC := fun _ => ((false, fun _ => false), (false, fun _ => false))
  let γ₀ : LCGamma kLC := fun _ => (false, fun _ => false)
  let instL : ∀ j : Fin (Lc + 1), Fintype (LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j) :=
    fun _ => inferInstance
  let nLab (j : Fin (Lc + 1)) : ℕ := @Fintype.card _ (instL j)
  have hNeZ : ∀ j : Fin (Lc + 1), NeZero (nLab j) := fun j =>
    ⟨(@Fintype.card_pos_iff _ (instL j)).mpr ⟨(fun _ => γ₀, fun _ => β₀)⟩ |>.ne'⟩
  obtain ⟨eL⟩ : Nonempty (∀ j : Fin (Lc + 1),
      LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j ≃ Fin (nLab j)) :=
    ⟨fun j => @Fintype.equivFin _ (instL j)⟩
  let instLA : ∀ j : Fin (Lc + 1), Fintype (LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A) :=
    fun _ => inferInstance
  let dFun (j : Fin (Lc + 1)) : ℕ := @Fintype.card _ (instLA j)
  obtain ⟨eLA⟩ : Nonempty (∀ j : Fin (Lc + 1),
      (LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A) ≃ Fin (dFun j)) :=
    ⟨fun j => @Fintype.equivFin _ (instLA j)⟩
  let Dtot : ℕ := ∑ j : Fin (Lc + 1), dFun j
  let offset (j : Fin (Lc + 1)) : ℕ := ∑ j' ∈ Finset.univ.filter (· < j), dFun j'
  have hDtot_pos : 0 < Dtot :=
    ((@Fintype.card_pos_iff _ (instLA 0)).mpr ⟨fun _ => hA.some⟩).trans_le
      (Finset.single_le_sum (f := dFun) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (Lc + 1))))
  have hoff_lt : ∀ j : Fin (Lc + 1), offset j + dFun j ≤ Dtot := fun j => by
    have hdisj : Disjoint (Finset.univ.filter (· < j)) {j} := by
      rw [Finset.disjoint_singleton_right]; simp
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := dFun)
      (Finset.subset_univ (Finset.univ.filter (· < j) ∪ {j})) (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_union hdisj, Finset.sum_singleton] at this
  let projAdj (j : Fin Lc) (c : LCBeta kLC → LCGamma kLC)
      (x : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j.castSucc) :
      LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j.succ :=
    (fun i => if hi : i.val < j.val then x.1 ⟨i.val, hi⟩
       else c (x.2 ⟨0, by have := j.isLt; simp only [Fin.val_castSucc]; omega⟩),
     fun i => x.2 ⟨i.val + 1, by
       have := j.isLt; have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega⟩)
  let projMulti (j₁ j₂ : Fin (Lc + 1)) (h : j₁ ≤ j₂) (cs : Fin Lc → LCBeta kLC → LCGamma kLC)
      (x : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j₁) :
      LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j₂ :=
    (fun i => if hi : i.val < j₁.val then x.1 ⟨i.val, hi⟩
       else cs ⟨i.val, by omega⟩ (x.2 ⟨i.val - j₁.val, by omega⟩),
     fun i => x.2 ⟨i.val + (j₂.val - j₁.val), by omega⟩)
  have hproj_refl : ∀ (j : Fin (Lc + 1)) (h : j ≤ j) (cs : Fin Lc → LCBeta kLC → LCGamma kLC)
      (x : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j),
      projMulti j j h cs x = x := fun j h cs x =>
    Prod.ext (funext fun i => by simp only [projMulti, i.isLt, dite_true])
      (funext fun i => by simp [projMulti])
  have hproj_step : ∀ (j : Fin Lc) (j₁ : Fin (Lc + 1)) (h : j₁ ≤ j.castSucc)
      (cs : Fin Lc → LCBeta kLC → LCGamma kLC)
      (x : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j₁),
      projAdj j (cs j) (projMulti j₁ j.castSucc h cs x) =
        projMulti j₁ j.succ (h.trans (Nat.le_succ _)) cs x := fun j j₁ h cs x => by
    apply Prod.ext
    · funext i; dsimp only [projAdj, projMulti]
      by_cases hi1 : i.val < j.val
      · simp only [hi1, dite_true]
      · simp only [hi1, dite_false]
        have hi2 : ¬ (i.val < j₁.val) := by
          have := h; simp only [Fin.le_iff_val_le_val, Fin.val_castSucc] at this; omega
        simp only [hi2, dite_false]
        have hij : i.val = j.val := by have := i.isLt; simp only [Fin.val_succ] at this; omega
        have hjfin : (⟨i.val, by omega⟩ : Fin Lc) = j := Fin.ext hij
        have hidx : (⟨0 + (j.castSucc.val - j₁.val), by
            simp only [Fin.val_castSucc]; omega⟩ : Fin (Lc - j₁.val)) =
            ⟨i.val - j₁.val, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc]; omega)
        rw [hjfin, hidx]
    · funext i; dsimp only [projAdj, projMulti]
      exact congrArg x.2 (Fin.ext (by
        have := h; simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at *
        omega))
  have hproj_comp : ∀ (j₁ j₂ j₃ : Fin (Lc + 1)) (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃)
      (cs : Fin Lc → LCBeta kLC → LCGamma kLC)
      (x : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j₁),
      projMulti j₂ j₃ h₂₃ cs (projMulti j₁ j₂ h₁₂ cs x) =
        projMulti j₁ j₃ (h₁₂.trans h₂₃) cs x := fun j₁ j₂ j₃ h₁₂ h₂₃ cs x => by
    have h12' : j₁.val ≤ j₂.val := h₁₂; have h23' : j₂.val ≤ j₃.val := h₂₃
    refine Prod.ext (funext fun i => ?_) (funext fun i => congrArg x.2 (Fin.ext (by dsimp; omega)))
    dsimp only [projMulti]
    by_cases hi2 : i.val < j₂.val
    · simp only [hi2, dite_true]
    · have hi1 : ¬ (i.val < j₁.val) := by omega
      simp only [hi2, hi1, dite_false]
      exact congrArg (cs _) (congrArg x.2 (Fin.ext (by dsimp; omega)))
  let vertBound (g : Graph (LCBeta kLC → LCGamma kLC)) : ℕ :=
    g.edges.foldl (fun acc e => max acc (max e.src e.dst + 1)) (max g.vertices 1)
  have hN_endpoints : ∀ g, 0 < vertBound g ∧
      ∀ e ∈ g.edges, e.src < vertBound g ∧ e.dst < vertBound g := fun g => by
    suffices h : ∀ (es : List (Edge (LCBeta kLC → LCGamma kLC))) (init : ℕ),
        init ≤ es.foldl (fun acc e => max acc (max e.src e.dst + 1)) init ∧
        ∀ d ∈ es, d.src < es.foldl (fun acc e => max acc (max e.src e.dst + 1)) init ∧
          d.dst < es.foldl (fun acc e => max acc (max e.src e.dst + 1)) init by
      have hg := h g.edges (max g.vertices 1)
      exact ⟨(Nat.lt_of_lt_of_le (by positivity) (le_max_right _ _)).trans_le hg.1, hg.2⟩
    intro es
    induction es with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons d ds ih =>
      intro init; simp only [List.foldl_cons]
      have hds := ih (max init (max d.src d.dst + 1))
      refine ⟨(le_max_left _ _).trans hds.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h1 : x.src + 1 ≤ max init (max x.src x.dst + 1) :=
          (Nat.succ_le_succ (le_max_left _ _)).trans (le_max_right _ _)
        have h2 : x.dst + 1 ≤ max init (max x.src x.dst + 1) :=
          (Nat.succ_le_succ (le_max_right _ _)).trans (le_max_right _ _)
        exact ⟨by omega, by omega⟩
      · exact hds.2 x hx'
  have hN_pos : ∀ g, 0 < vertBound g := fun g => (hN_endpoints g).1
  have hN_src : ∀ g (e : Edge (LCBeta kLC → LCGamma kLC)), e ∈ g.edges → e.src < vertBound g :=
    fun g e he => ((hN_endpoints g).2 e he).1
  have hN_dst : ∀ g (e : Edge (LCBeta kLC → LCGamma kLC)), e ∈ g.edges → e.dst < vertBound g :=
    fun g e he => ((hN_endpoints g).2 e he).2
  let V0 (g : Graph (LCBeta kLC → LCGamma kLC)) : ℕ := vertBound g ^ Lc * Dtot
  let vid (g : Graph (LCBeta kLC → LCGamma kLC)) (j : Fin (Lc + 1)) (t : ℕ)
      (α : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A) : ℕ :=
    t * Dtot + offset j + (eLA j α).val
  have hvid_lt : ∀ g j t α, t < vertBound g ^ Lc → vid g j t α < V0 g := fun g j t α ht => by
    dsimp [vid, V0]
    have := (eLA j α).isLt; have := hoff_lt j
    have h3 : (t + 1) * Dtot ≤ vertBound g ^ Lc * Dtot := Nat.mul_le_mul_right Dtot ht
    calc t * Dtot + offset j + (eLA j α).val < t * Dtot + (offset j + dFun j) := by omega
      _ ≤ t * Dtot + Dtot := by omega
      _ = (t + 1) * Dtot := by ring
      _ ≤ vertBound g ^ Lc * Dtot := h3
  have hvid_inj : ∀ g {j₁ j₂ t₁ t₂ α₁ α₂},
      vid g j₁ t₁ α₁ = vid g j₂ t₂ α₂ → j₁ = j₂ ∧ t₁ = t₂ ∧ HEq α₁ α₂ := by
    intro g j₁ j₂ t₁ t₂ α₁ α₂ hEq
    dsimp [vid] at hEq
    have hlt1 : offset j₁ + (eLA j₁ α₁).val < Dtot := by
      have := (eLA j₁ α₁).isLt; have := hoff_lt j₁; omega
    have hlt2 : offset j₂ + (eLA j₂ α₂).val < Dtot := by
      have := (eLA j₂ α₂).isLt; have := hoff_lt j₂; omega
    have ht : t₁ = t₂ := by
      have hd1 : (t₁ * Dtot + (offset j₁ + (eLA j₁ α₁).val)) / Dtot = t₁ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hDtot_pos, Nat.div_eq_of_lt hlt1, Nat.zero_add]
      have hd2 : (t₂ * Dtot + (offset j₂ + (eLA j₂ α₂).val)) / Dtot = t₂ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hDtot_pos, Nat.div_eq_of_lt hlt2, Nat.zero_add]
      have hEq' : t₁ * Dtot + (offset j₁ + (eLA j₁ α₁).val) =
          t₂ * Dtot + (offset j₂ + (eLA j₂ α₂).val) := by omega
      rw [← hd1, ← hd2, hEq']
    subst ht
    have hr : offset j₁ + (eLA j₁ α₁).val = offset j₂ + (eLA j₂ α₂).val := by omega
    have hj : j₁ = j₂ := by
      by_contra hne
      have hlt_ord : ∀ a b : Fin (Lc + 1), a < b → offset a + dFun a ≤ offset b := fun a b hab => by
        have hdisj : Disjoint (Finset.univ.filter (· < a)) {a} := by
          rw [Finset.disjoint_singleton_right]; simp
        have hsub : Finset.univ.filter (· < a) ∪ {a} ⊆ Finset.univ.filter (· < b) := by
          intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx1).2.trans hab⟩
          · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := dFun) hsub (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_union hdisj, Finset.sum_singleton] at this
      rcases lt_or_gt_of_ne hne with hab | hba
      · have := hlt_ord j₁ j₂ hab; have := (eLA j₁ α₁).isLt; omega
      · have := hlt_ord j₂ j₁ hba; have := (eLA j₂ α₂).isLt; omega
    subst hj
    exact ⟨rfl, rfl, heq_of_eq ((eLA j₁).injective (Fin.ext (by omega)))⟩
  let pairsOf (g : Graph (LCBeta kLC → LCGamma kLC)) : List (ℕ × ℕ) :=
    let N := vertBound g
    (List.finRange Lc).flatMap fun j =>
      g.edges.flatMap fun e =>
        ((List.range (N ^ Lc)).filter fun t => t / N ^ j.val % N == e.src).flatMap fun t =>
          let t' := t - e.src * N ^ j.val + e.dst * N ^ j.val
          (List.finRange (dFun j.succ)).map fun αIdx =>
            let α := (eLA j.succ).symm αIdx
            (vid g j.castSucc t (α ∘ projAdj j e.constraint), vid g j.succ t' α)
  let validMats (i : Fin v.count) (j : Fin (Lc + 1)) :
      List (Fin (v.arity i) → LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A) :=
    ((List.finRange (dFun j ^ v.arity i)).map fun idx s =>
      (eLA j).symm (finFunctionFinEquiv.symm idx s)).filter fun M =>
        decide (∀ ℓ : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j,
          RelMap (v.symbol i).2 (fun s => M s ℓ))
  let relTuples (g : Graph (LCBeta kLC → LCGamma kLC)) (rep : List ℕ) (i : Fin v.count) : List ℕ :=
    let N := vertBound g
    let V := V0 g
    (List.finRange (Lc + 1)).flatMap fun j =>
      (validMats i j).flatMap fun M =>
        (List.range (N ^ Lc)).map fun t =>
          (List.finRange (v.arity i)).foldl
            (fun acc s => acc + rep.getD (vid g j t (M s)) V * V ^ s.val) 0
  let reduce (g : Graph (LCBeta kLC → LCGamma kLC)) : EncodedStructure :=
    let V := V0 g
    let rep := repList V (pairsOf g)
    (V, (List.finRange v.count).map fun i =>
      let tups := relTuples g rep i
      (List.range (V ^ v.arity i)).map fun idx => tups.any fun y => y == idx)
  have htuple_update : ∀ {N : ℕ} (z : Fin Lc → Fin N) (j : Fin Lc) (d : Fin N),
      tupleIndex z / N ^ j.val % N = (z j).val ∧
      tupleIndex z - (z j).val * N ^ j.val + d.val * N ^ j.val =
        tupleIndex (Function.update z j d) := fun {N} z j d => by
    constructor
    · have h1 := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv z) j
      simpa [tupleIndex] using h1.symm
    · rw [tupleIndex_apply, tupleIndex_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, (Function.update z j d i).val * N ^ i.val =
          ∑ i ∈ Finset.univ.erase j, (z i).val * N ^ i.val :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [Function.update_self, hrest]; omega
  refine hLC_hard.trans ⟨reduce, ?_, ?_, ?_⟩
  · -- 1. Polynomial-time computability of `reduce`
    have hvertBound : ComputableInPolyTime vertBound (Graph.encoding encC) encUnary := by
      have hmem_le : ∀ (g : Graph (LCBeta kLC → LCGamma kLC))
          (e : Edge (LCBeta kLC → LCGamma kLC)), e ∈ g.edges →
          e.src + 1 ≤ (Graph.encoding encC g).length ∧
          e.dst + 1 ≤ (Graph.encoding encC g).length := by
        intro g e he
        have hlist_le : ∀ (es : List (Edge (LCBeta kLC → LCGamma kLC))), e ∈ es →
            (Edge.encoding encC e).length ≤ (encList (Edge.encoding encC) es).length := by
          intro es; induction es with
          | nil => intro h; simp at h
          | cons d ds ih =>
            intro h; simp only [encList_cons, List.length_append, length_frame]
            rcases List.mem_cons.mp h with rfl | h'
            · omega
            · exact (ih h').trans (by omega)
        have hed := hlist_le g.edges he
        have hgraph : (encList (Edge.encoding encC) g.edges).length ≤
            (Graph.encoding encC g).length := by
          change _ ≤ (encPair encUnary (encList (Edge.encoding encC)) (g.vertices, g.edges)).length
          simp only [length_encPair]; omega
        have he_len : (Edge.encoding encC e).length =
            2 * e.src + 1 + (2 * e.dst + 1 + (encC e.constraint).length) := by
          change (encPair encUnary (encPair encUnary encC) (e.src, e.dst, e.constraint)).length = _
          simp [encUnary_apply]
        omega
      refine (foldl_spec (encA := Edge.encoding encC) (list := fun g => g.edges)
        (init := fun g => max g.vertices 1) (step := fun acc e => max acc (max e.src e.dst + 1))
        (Graph.isPolyTime_edges id')
        (unary_max' (left := Graph.vertices) (Graph.isPolyTime_vertices id') (const 1))
        (unary_max' (fst encUnary _) (unary_add' (unary_max' (Edge.isPolyTime_src (snd encUnary _))
          (Edge.isPolyTime_dst (snd encUnary _))) (const 1)))
        (fun g _ acc => acc ≤ (Graph.encoding encC g).length + 1)
        (fun g => by
          have hg : g.vertices ≤ (Graph.encoding encC g).length := by
            change g.vertices ≤
              (encPair encUnary (encList (Edge.encoding encC)) (g.vertices, g.edges)).length
            simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
          omega)
        (fun g _ _ e hpref _ => by have := hmem_le g e (hpref.subset (by simp)); omega)
        (size := fun g => (Graph.encoding encC g).length + 1) (PolyBounded.self.add (.const 1))
        (fun _ _ _ _ hacc => by simpa [encUnary_apply] using hacc)).1
    have hV0 : ComputableInPolyTime V0 (Graph.encoding encC) encUnary :=
      unary_mul' ((unary_pow Lc).comp hvertBound) (const Dtot)
    have hvid_pt : ∀ (j : Fin (Lc + 1)) {γIn : Type} {encIn : γIn ↪ List Bool}
        {tFn cFn : γIn → ℕ},
        ComputableInPolyTime tFn encIn encUnary → ComputableInPolyTime cFn encIn encUnary →
        ComputableInPolyTime (fun x => tFn x * Dtot + offset j + cFn x) encIn encUnary :=
      fun j _ _ _ _ ht hc => unary_add' (unary_add' (unary_mul' ht (const Dtot)) (const _)) hc
    have hpairs : ComputableInPolyTime pairsOf (Graph.encoding encC)
        (encList (encPair encUnary encUnary)) := by
      dsimp [pairsOf]
      refine flatMapConst (List.finRange Lc) fun j _ =>
        flatMapWithInput (Graph.isPolyTime_edges id') ?_
      have hpowJ : ComputableInPolyTime
          (fun p : Graph (LCBeta kLC → LCGamma kLC) × Edge (LCBeta kLC → LCGamma kLC) =>
            vertBound p.1 ^ j.val) (encPair (Graph.encoding encC) (Edge.encoding encC)) encUnary :=
        (unary_pow j.val).comp (hvertBound.comp (fst _ _))
      have hN1 : ComputableInPolyTime
          (fun p : Graph (LCBeta kLC → LCGamma kLC) × Edge (LCBeta kLC → LCGamma kLC) =>
            vertBound p.1)
          (encPair (Graph.encoding encC) (Edge.encoding encC)) encUnary :=
        hvertBound.comp (fst _ _)
      have hrange : ComputableInPolyTime
          (fun p : Graph (LCBeta kLC → LCGamma kLC) × Edge (LCBeta kLC → LCGamma kLC) =>
            (List.range (vertBound p.1 ^ Lc)).filter fun t =>
              t / vertBound p.1 ^ j.val % vertBound p.1 == p.2.src)
          (encPair (Graph.encoding encC) (Edge.encoding encC)) (encList encUnary) :=
        filterWithInput (unary_range' ((unary_pow Lc).comp hN1))
          (unary_beq (unary_mod' (unary_div' (snd _ _) (hpowJ.comp (fst _ _)))
            (hN1.comp (fst _ _))) (Edge.isPolyTime_src ((snd _ _).comp (fst _ _))))
      refine flatMapWithInput hrange (mapConst (List.finRange (dFun j.succ)) fun αIdx _ => ?_)
      let α := (eLA j.succ).symm αIdx
      have ht' : ComputableInPolyTime
          (fun q : (Graph (LCBeta kLC → LCGamma kLC) × Edge (LCBeta kLC → LCGamma kLC)) × ℕ =>
            q.2 - q.1.2.src * vertBound q.1.1 ^ j.val + q.1.2.dst * vertBound q.1.1 ^ j.val)
          (encPair (encPair (Graph.encoding encC) (Edge.encoding encC)) encUnary) encUnary :=
        unary_add'
          (unary_sub' (snd _ _) (unary_mul'
            (Edge.isPolyTime_src ((snd _ _).comp (fst _ _))) (hpowJ.comp (fst _ _))))
          (unary_mul' (Edge.isPolyTime_dst ((snd _ _).comp (fst _ _))) (hpowJ.comp (fst _ _)))
      have hcL : ComputableInPolyTime
          (fun q : (Graph (LCBeta kLC → LCGamma kLC) × Edge (LCBeta kLC → LCGamma kLC)) × ℕ =>
            (eLA j.castSucc (α ∘ projAdj j q.1.2.constraint)).val)
          (encPair (encPair (Graph.encoding encC) (Edge.encoding encC)) encUnary) encUnary :=
        (of_finite (fun c : LCBeta kLC → LCGamma kLC =>
          (eLA j.castSucc (α ∘ projAdj j c)).val)).comp
          (Edge.isPolyTime_constraint ((snd _ _).comp (fst _ _)))
      exact (hvid_pt j.castSucc (snd _ _) hcL).prod (hvid_pt j.succ ht' (const (eLA j.succ α).val))
    have hrep : ComputableInPolyTime (fun g => repList (V0 g) (pairsOf g))
        (Graph.encoding encC) (encList encUnary) :=
      computableInPolyTime_repList.comp (hV0.prod hpairs)
    have hrelTups : ∀ i : Fin v.count, ComputableInPolyTime
        (fun g => relTuples g (repList (V0 g) (pairsOf g)) i)
        (Graph.encoding encC) (encList encUnary) := fun i => by
      dsimp [relTuples]
      refine flatMapConst (List.finRange (Lc + 1)) fun j _ =>
        flatMapConst (validMats i j) fun M _ =>
          mapWithInput (unary_range' ((unary_pow Lc).comp hvertBound)) ?_
      have hfold_pt : ∀ (l : List (Fin (v.arity i)))
          (accFn : Graph (LCBeta kLC → LCGamma kLC) × ℕ → ℕ),
          ComputableInPolyTime accFn (encPair (Graph.encoding encC) encUnary) encUnary →
          ComputableInPolyTime (fun q : Graph (LCBeta kLC → LCGamma kLC) × ℕ =>
            l.foldl (fun acc s => acc +
              (repList (V0 q.1) (pairsOf q.1)).getD (vid q.1 j q.2 (M s)) (V0 q.1) *
                (V0 q.1) ^ s.val) (accFn q))
            (encPair (Graph.encoding encC) encUnary) encUnary := by
        intro l
        induction l with
        | nil => intro accFn hacc; exact hacc
        | cons s ss ih =>
          intro accFn hacc; simp only [List.foldl_cons]
          have hget : ComputableInPolyTime (fun q : Graph (LCBeta kLC → LCGamma kLC) × ℕ =>
              (repList (V0 q.1) (pairsOf q.1)).getD (vid q.1 j q.2 (M s)) (V0 q.1))
              (encPair (Graph.encoding encC) encUnary) encUnary := by
            have heq : (fun q : Graph (LCBeta kLC → LCGamma kLC) × ℕ =>
                (repList (V0 q.1) (pairsOf q.1)).getD (vid q.1 j q.2 (M s)) (V0 q.1)) =
                fun q => if decide (vid q.1 j q.2 (M s) < (repList (V0 q.1) (pairsOf q.1)).length)
                  then (repList (V0 q.1) (pairsOf q.1)).getD (vid q.1 j q.2 (M s)) 0
                  else V0 q.1 := funext fun q => getD_nat_eq_ite _ _ _
            rw [heq]
            have hvid_s : ComputableInPolyTime
                (fun q : Graph (LCBeta kLC → LCGamma kLC) × ℕ => vid q.1 j q.2 (M s))
                (encPair (Graph.encoding encC) encUnary) encUnary :=
              hvid_pt j (snd _ _) (const (eLA j (M s)).val)
            exact ite' (unary_lt.comp (hvid_s.prod ((length_list encUnary).comp
              (hrep.comp (fst _ _))))) (listGetDWithInput (hrep.comp (fst _ _)) hvid_s 0)
              (hV0.comp (fst _ _))
          exact ih _ (unary_add' hacc (unary_mul' hget ((unary_pow s.val).comp
            (hV0.comp (fst _ _)))))
      exact hfold_pt (List.finRange (v.arity i)) (fun _ => 0) (const 0)
    exact hV0.prod (mapConst (List.finRange v.count) fun i _ =>
      (bits_encList_polyTime encBool).2.comp (mapWithInput
        (unary_range' ((unary_pow (v.arity i)).comp hV0))
        (anyWithInput ((hrelTups i).comp (fst _ _))
          (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))))))
  · -- 2. Completeness: `g ∈ yes → reduce g ∈ yes`
    intro g hg
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hg
    have hsat := (ConstraintGraph.unsatVal_eq_zero_iff _).mp
      (le_antisymm (by linarith) (ConstraintGraph.unsatVal_nonneg _))
    rcases (satisfiable_toGraph_projectionEval_iff g).mp hsat with ⟨ℓ, r, hlr⟩
    rw [mem_yes_pcspProblem]
    have hwf : v.WellFormed (reduce g) := ⟨by simp [reduce], fun i => by
      dsimp [reduce]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      simp [Vocabulary.arity]⟩
    refine ⟨hwf, ?_⟩
    let := v.decode (reduce g)
    let N := vertBound g; let V := V0 g; let rep := repList V (pairsOf g)
    let sigma (j : Fin (Lc + 1)) (z : Fin Lc → Fin N) :
        LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j :=
      (fun i => r (z ⟨i.val, by omega⟩).val, fun i => ℓ (z ⟨j.val + i.val, by omega⟩).val)
    rcases hA with ⟨a₀⟩
    let fVal (u : ℕ) : A :=
      if h : ∃ (j : Fin (Lc + 1)) (t : Fin (N ^ Lc))
          (α : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A),
          vid g j t.val α = u then
        h.choose_spec.choose_spec.choose (sigma h.choose
          (finFunctionFinEquiv.symm h.choose_spec.choose))
      else a₀
    have hfVal_vid : ∀ (j : Fin (Lc + 1)) (t : Fin (N ^ Lc))
        (α : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A),
        fVal (vid g j t.val α) = α (sigma j (finFunctionFinEquiv.symm t)) := fun j t α => by
      have huniq : ∀ (j₁ : Fin (Lc + 1)) (t₁ : Fin (N ^ Lc))
          (α₁ : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j₁ → A),
          vid g j₁ t₁.val α₁ = vid g j t.val α →
          α₁ (sigma j₁ (finFunctionFinEquiv.symm t₁)) =
            α (sigma j (finFunctionFinEquiv.symm t)) := by
        intro j₁ t₁ α₁ hEq
        rcases hvid_inj g hEq with ⟨hj, ht, hα⟩
        subst hj
        rw [Fin.ext ht, eq_of_heq hα]
      have hex : ∃ (j' : Fin (Lc + 1)) (t' : Fin (N ^ Lc))
          (α' : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j' → A),
          vid g j' t'.val α' = vid g j t.val α := ⟨j, t, α, rfl⟩
      dsimp [fVal]; simp only [hex, dite_true]
      exact huniq hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
        hex.choose_spec.choose_spec.choose_spec
    have hfVal_eqv : ∀ u w, Relation.EqvGen (EdgeAdj V (pairsOf g)) u w → fVal u = fVal w := by
      intro u w h
      induction h with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel x y hxy =>
        have hmem_pair : ∀ p ∈ pairsOf g, fVal p.1 = fVal p.2 := by
          intro p hp; dsimp [pairsOf] at hp
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
            List.mem_range, beq_iff_eq, List.mem_map] at hp
          rcases hp with ⟨j, e, he, t, ⟨ht_lt, htd⟩, αIdx, rfl⟩
          let z : Fin Lc → Fin N := finFunctionFinEquiv.symm ⟨t, ht_lt⟩
          have hzj : (z j).val = e.src := by
            dsimp [z]; rw [finFunctionFinEquiv_symm_apply_val ⟨t, ht_lt⟩ j]; exact htd
          let z' : Fin Lc → Fin N := Function.update z j ⟨e.dst, hN_dst g e he⟩
          have ht'_eq : t - e.src * N ^ j.val + e.dst * N ^ j.val = tupleIndex z' := by
            have htu := (htuple_update z j ⟨e.dst, hN_dst g e he⟩).2
            rw [hzj] at htu
            have ht_eq : tupleIndex z = t := by dsimp [z]; simpa using tupleIndex_symm ⟨t, ht_lt⟩
            rwa [ht_eq] at htu
          have hsig : projAdj j e.constraint (sigma j.castSucc z) = sigma j.succ z' := by
            apply Prod.ext
            · funext i; dsimp only [projAdj, sigma, z']
              by_cases hi : i.val < j.val
              · simp only [hi, dite_true]
                have hne : (⟨i.val, by omega⟩ : Fin Lc) ≠ j := fun hEq => by
                  have := congrArg Fin.val hEq; dsimp at this; omega
                rw [Function.update_of_ne hne]
              · simp only [hi, dite_false]
                have hij : i.val = j.val := by
                  have := i.isLt; simp only [Fin.val_succ] at this; omega
                have hfin : (⟨j.castSucc.val + 0, by simp only [Fin.val_castSucc]; omega⟩ :
                    Fin Lc) = j := Fin.ext (by simp only [Fin.val_castSucc]; omega)
                have hfin' : (⟨i.val, by omega⟩ : Fin Lc) = j := Fin.ext hij
                rw [hfin, hfin', Function.update_self, hzj]; exact hlr e he
            · funext i; dsimp only [projAdj, sigma, z']
              have hne : (⟨j.castSucc.val + (i.val + 1), by
                  have := j.isLt; have := i.isLt
                  simp only [Fin.val_castSucc, Fin.val_succ] at *; omega⟩ :
                  Fin Lc) ≠ j := fun hEq => by
                have := congrArg Fin.val hEq; simp only [Fin.val_castSucc] at this; omega
              have hfin : (⟨j.succ.val + i.val, by
                  have := j.isLt; have := i.isLt; simp only [Fin.val_succ] at *; omega⟩ :
                  Fin Lc) = ⟨j.castSucc.val + (i.val + 1), by
                    have := j.isLt; have := i.isLt
                    simp only [Fin.val_castSucc, Fin.val_succ] at *; omega⟩ :=
                Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
              rw [hfin, Function.update_of_ne hne]
          have h1 := hfVal_vid j.castSucc ⟨t, ht_lt⟩
            ((eLA j.succ).symm αIdx ∘ projAdj j e.constraint)
          have h2 := hfVal_vid j.succ ⟨tupleIndex z', tupleIndex_lt z'⟩ ((eLA j.succ).symm αIdx)
          rw [ht'_eq]
          change fVal (vid g j.castSucc t _) = fVal (vid g j.succ (tupleIndex z') _)
          rw [h1, h2]; dsimp [Function.comp_def, z]
          have hsz' : finFunctionFinEquiv.symm ⟨tupleIndex z', tupleIndex_lt z'⟩ = z' := by
            have hfin : (⟨tupleIndex z', tupleIndex_lt z'⟩ : Fin (N ^ Lc)) =
                finFunctionFinEquiv z' := rfl
            rw [hfin, Equiv.symm_apply_apply]
          rw [hsz', hsig]
        rcases hxy.2.2 with h1 | h2
        · exact hmem_pair (x, y) h1
        · exact (hmem_pair (y, x) h2).symm
    refine ⟨{
      toFun := fun x => fVal x.val
      map_fun' := fun g' => isEmptyElim g'
      map_rel' := fun {m} rel x hx => ?_
    }⟩
    let i : Fin v.count := v.symbol.symm ⟨m, rel⟩
    have hsym : v.symbol i = ⟨m, rel⟩ := Equiv.apply_symm_apply _ _
    have har : v.arity i = m := congrArg Sigma.fst hsym
    have hget : ((reduce g).2.getD i.val []).getD (tupleIndex x) false = true := hx
    dsimp [reduce] at hget
    have hi_lt : i.val < ((List.finRange v.count).map fun i =>
        let tups := relTuples g rep i
        (List.range (V ^ v.arity i)).map fun idx => tups.any fun y => y == idx).length := by
      rw [List.length_map, List.length_finRange]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi_lt, List.getElem_map, List.getElem_finRange] at hget
    have hlt : tupleIndex x < V ^ v.arity i := by rw [har]; exact tupleIndex_lt x
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
      List.any_eq_true] at hget
    rcases hget with ⟨y, hy, hyx⟩; rw [beq_iff_eq] at hyx
    dsimp [relTuples] at hy
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨j, M, hM, t, ht_lt, hfold_eq⟩
    have hMrel : ∀ ℓ : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j,
        RelMap (v.symbol i).2 (fun s => M s ℓ) :=
      of_decide_eq_true (List.mem_filter.mp hM).2
    let x' : Fin (v.arity i) → Fin V := fun s =>
      ⟨rep.getD (vid g j t (M s)) V, repList_getD_lt (hvid_lt g j t (M s) ht_lt)⟩
    have hx_eq_fun : x ∘ Fin.cast har = x' := tupleIndex_injective (by
      rw [tupleIndex_comp_cast har x, ← hyx, ← hfold_eq, foldl_sum_fin]
      exact (tupleIndex_apply x').symm)
    have hx_eq : ∀ s : Fin (v.arity i), x (Fin.cast har s) = x' s := fun s => congrFun hx_eq_fun s
    have hfx : ∀ s : Fin (v.arity i),
        fVal (x (Fin.cast har s)).val = M s (sigma j (finFunctionFinEquiv.symm ⟨t, ht_lt⟩)) := by
      intro s; rw [hx_eq s]; dsimp [x']
      rw [← hfVal_eqv _ _ (repList_getD_eqvGen (hvid_lt g j t (M s) ht_lt)),
        hfVal_vid j ⟨t, ht_lt⟩ (M s)]
    have hcast : ∀ (s : Σ n, L.Relations n)
        (Ms : Fin s.1 → LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A),
        s = ⟨m, rel⟩ →
        (∀ h : s.1 = m,
          (∀ ℓ : LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j, RelMap s.2 (fun r' => Ms r' ℓ)) →
          (∀ r' : Fin s.1, fVal (x (Fin.cast h r')).val =
            Ms r' (sigma j (finFunctionFinEquiv.symm ⟨t, ht_lt⟩))) →
          RelMap rel (fun r' => fVal (x r').val)) := by
      intro s Ms hs; subst hs; intro _ hM' hfx'
      rw [show (fun r' : Fin m => fVal (x r').val) = _ from funext fun r' => hfx' r']
      exact hM' _
    exact hcast (v.symbol i) M hsym har hMrel hfx
  · -- 3. Soundness: `g ∈ no → reduce g ∈ no`
    intro g hg
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
    rw [mem_no_pcspProblem]
    have hwf : v.WellFormed (reduce g) := ⟨by simp [reduce], fun i => by
      dsimp [reduce]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      simp [Vocabulary.arity]⟩
    refine ⟨hwf, ⟨fun h => ?_⟩⟩
    let := v.decode (reduce g)
    let N := vertBound g; let V := V0 g; let rep := repList V (pairsOf g)
    have hE_pos : 0 < g.edges.length := by
      by_contra h0
      have hE0 : g.edges.length = 0 := by omega
      have : IsEmpty (Fin g.edges.length) := by rw [hE0]; infer_instance
      have hu0 := ConstraintGraph.unsatVal_of_isEmpty (g.toGraph projectionEval)
      linarith [hg.1, hg.2]
    let p (j : Fin (Lc + 1)) (z : Fin Lc → Fin N) : Polymorphism (L := L) A B (nLab j) :=
      { toFun := fun α => h ⟨rep.getD (vid g j (tupleIndex z) (α ∘ eL j)) V,
          repList_getD_lt (hvid_lt g j (tupleIndex z) (α ∘ eL j) (tupleIndex_lt z))⟩
        map_rel := fun {m} rel M hM => by
          let i : Fin v.count := v.symbol.symm ⟨m, rel⟩
          have hsym : v.symbol i = ⟨m, rel⟩ := Equiv.apply_symm_apply _ _
          have har : v.arity i = m := congrArg Sigma.fst hsym
          let M' : Fin (v.arity i) → LayerLabel Lc (LCBeta kLC) (LCGamma kLC) j → A :=
            fun s ℓ => M (Fin.cast har s) (eL j ℓ)
          have hM' : M' ∈ validMats i j := by
            dsimp [validMats]; rw [List.mem_filter, List.mem_map]
            refine ⟨⟨finFunctionFinEquiv (fun s => eLA j (M' s)), List.mem_finRange _, ?_⟩,
              decide_eq_true ?_⟩
            · funext s; simp
            · intro ℓ
              have hcast : ∀ s : Σ n, L.Relations n, s = ⟨m, rel⟩ →
                  (∀ h : s.1 = m, RelMap s.2 (fun r' => M (Fin.cast h r') (eL j ℓ))) := by
                intro s hs; subst hs; intro _; exact hM (eL j ℓ)
              exact hcast (v.symbol i) hsym har
          let x : Fin m → Fin V := fun s =>
            ⟨rep.getD (vid g j (tupleIndex z) (M s ∘ eL j)) V,
             repList_getD_lt (hvid_lt g j (tupleIndex z) _ (tupleIndex_lt z))⟩
          have hx_rel : (v.decode (reduce g)).RelMap rel x := by
            change ((reduce g).2.getD i.val []).getD (tupleIndex x) false = true
            dsimp [reduce]
            have hi_lt : i.val < ((List.finRange v.count).map fun i =>
                let tups := relTuples g rep i
                (List.range (V ^ v.arity i)).map fun idx => tups.any fun y => y == idx).length := by
              rw [List.length_map, List.length_finRange]; exact i.isLt
            rw [List.getD_eq_getElem _ _ hi_lt, List.getElem_map, List.getElem_finRange]
            have hlt : tupleIndex x < V ^ v.arity i := by rw [har]; exact tupleIndex_lt x
            rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
              List.any_eq_true]
            refine ⟨tupleIndex x, ?_, beq_self_eq_true _⟩
            dsimp [relTuples]
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range]
            refine ⟨j, M', hM', tupleIndex z, tupleIndex_lt z, ?_⟩
            change (List.finRange (v.arity i)).foldl
              (fun acc s => acc + ((x ∘ Fin.cast har) s).val * V ^ s.val) 0 = tupleIndex x
            rw [foldl_sum_fin, ← tupleIndex_apply, tupleIndex_comp_cast har x]
          exact h.map_rel rel x hx_rel }
    have hminor_adj : ∀ (j : Fin Lc) (e : Edge (LCBeta kLC → LCGamma kLC)) (he : e ∈ g.edges)
        (z : Fin Lc → Fin N) (hz : (z j).val = e.src),
        (polymorphismMinion (L := L) A B).minor
          (fun a => eL j.succ (projAdj j e.constraint ((eL j.castSucc).symm a)))
          (p j.castSucc z) =
        p j.succ (Function.update z j ⟨e.dst, hN_dst g e he⟩) := by
      intro j e he z hz
      apply Polymorphism.ext; funext α
      simp only [polymorphismMinion_minor_toFun, p]; congr 1; apply Fin.ext; dsimp only
      let z' := Function.update z j ⟨e.dst, hN_dst g e he⟩
      have htu := htuple_update z j ⟨e.dst, hN_dst g e he⟩
      have ht_lt : tupleIndex z < N ^ Lc := tupleIndex_lt z
      have ht'_eq : tupleIndex z - e.src * N ^ j.val + e.dst * N ^ j.val = tupleIndex z' := by
        rw [← hz]; exact htu.2
      have hpair_mem :
          (vid g j.castSucc (tupleIndex z) (α ∘ eL j.succ ∘ projAdj j e.constraint),
           vid g j.succ (tupleIndex z') (α ∘ eL j.succ)) ∈ pairsOf g := by
        dsimp [pairsOf]
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
          List.mem_range, beq_iff_eq, List.mem_map]
        refine ⟨j, e, he, tupleIndex z, ⟨ht_lt, by rw [htu.1, hz]⟩, eLA j.succ (α ∘ eL j.succ), ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext rfl (congrArg (fun t => vid g j.succ t _) ht'_eq)
      have hfunc : (fun a => α (eL j.succ (projAdj j e.constraint ((eL j.castSucc).symm a)))) ∘
          eL j.castSucc = α ∘ eL j.succ ∘ projAdj j e.constraint := by funext ℓ; simp
      rw [hfunc]
      exact (repList_getD_eq_iff (hvid_lt g j.castSucc (tupleIndex z) _ ht_lt)
        (hvid_lt g j.succ (tupleIndex z') _ (tupleIndex_lt z'))).mpr
        (Relation.EqvGen.rel _ _ ⟨hvid_lt g _ _ _ ht_lt, hvid_lt g _ _ _ (tupleIndex_lt z'),
          Or.inl hpair_mem⟩)
    let zE (E : Fin Lc → Fin g.edges.length) (j : Fin (Lc + 1)) : Fin Lc → Fin N := fun i =>
      if i.val < j.val then ⟨(g.edges.get (E i)).dst, hN_dst g _ (List.get_mem _ _)⟩
      else ⟨(g.edges.get (E i)).src, hN_src g _ (List.get_mem _ _)⟩
    have hminor_multi : ∀ (E : Fin Lc → Fin g.edges.length) (j₁ j₂ : Fin (Lc + 1)) (hle : j₁ ≤ j₂),
        (polymorphismMinion (L := L) A B).minor
          (fun a => eL j₂ (projMulti j₁ j₂ hle (fun i => (g.edges.get (E i)).constraint)
            ((eL j₁).symm a)))
          (p j₁ (zE E j₁)) = p j₂ (zE E j₂) := by
      intro E j₁ j₂ hle
      have haux : ∀ (d : ℕ) (j₂ : Fin (Lc + 1)) (hle : j₁ ≤ j₂), j₂.val - j₁.val = d →
          (polymorphismMinion (L := L) A B).minor
            (fun a => eL j₂ (projMulti j₁ j₂ hle (fun i => (g.edges.get (E i)).constraint)
              ((eL j₁).symm a)))
            (p j₁ (zE E j₁)) = p j₂ (zE E j₂) := by
        intro d; induction d with
        | zero =>
          intro j₂ hle hd
          have hj : j₂ = j₁ := Fin.ext (by have := Fin.le_iff_val_le_val.mp hle; omega)
          subst j₂
          let := hNeZ j₁
          have hid : (fun a => eL j₁ (projMulti j₁ j₁ hle
              (fun i => (g.edges.get (E i)).constraint) ((eL j₁).symm a))) = id := by
            funext a
            exact (congrArg (eL j₁) (hproj_refl j₁ hle (fun i => (g.edges.get (E i)).constraint)
              ((eL j₁).symm a))).trans (Equiv.apply_symm_apply (eL j₁) a)
          rw [hid]
          exact (polymorphismMinion (L := L) A B).minor_id (p j₁ (zE E j₁))
        | succ d ih =>
          intro j₂ hle hd
          have hj2_pos : 0 < j₂.val := by have := Fin.le_iff_val_le_val.mp hle; omega
          let j : Fin Lc := ⟨j₂.val - 1, by omega⟩
          have hj_succ : j.succ = j₂ := Fin.ext (by dsimp [j]; omega)
          have hle' : j₁ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by
            have := Fin.le_iff_val_le_val.mp hle; dsimp [j]; omega)
          have hih := ih j.castSucc hle' (by have := Fin.le_iff_val_le_val.mp hle; dsimp [j]; omega)
          have hadj := hminor_adj j (g.edges.get (E j)) (List.get_mem _ _) (zE E j.castSucc)
            (by dsimp [zE]; simp)
          have hupd : Function.update (zE E j.castSucc) j
              ⟨(g.edges.get (E j)).dst, hN_dst g _ (List.get_mem _ _)⟩ = zE E j.succ := by
            funext i; by_cases hij : i = j
            · subst hij; dsimp [zE]; simp
            · rw [Function.update_of_ne hij]
              have hne : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
              dsimp [zE]
              have hiff : (i.val < j.val) ↔ (i.val < j.val + 1) := by omega
              by_cases h1 : i.val < j.val
              · simp only [h1, hiff.mp h1, ↓reduceIte]
              · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
          rw [hupd] at hadj
          have hcomp :
              (fun a => eL j.succ (projMulti j₁ j.succ (hle'.trans (Nat.le_succ _))
                (fun i => (g.edges.get (E i)).constraint) ((eL j₁).symm a))) =
              (fun a => eL j.succ (projAdj j (g.edges.get (E j)).constraint
                ((eL j.castSucc).symm a))) ∘
              (fun a => eL j.castSucc (projMulti j₁ j.castSucc hle'
                (fun i => (g.edges.get (E i)).constraint) ((eL j₁).symm a))) := by
            funext a; dsimp [Function.comp_def]; rw [Equiv.symm_apply_apply]
            exact congrArg (eL j.succ)
              (hproj_step j j₁ hle' (fun i => (g.edges.get (E i)).constraint) _).symm
          have hgoal : (polymorphismMinion (L := L) A B).minor
              (fun a => eL j.succ (projMulti j₁ j.succ (hle'.trans (Nat.le_succ _))
                (fun i => (g.edges.get (E i)).constraint) ((eL j₁).symm a)))
              (p j₁ (zE E j₁)) = p j.succ (zE E j.succ) := by
            let := hNeZ j₁; let := hNeZ j.castSucc; let := hNeZ j.succ
            rw [hcomp]
            exact ((polymorphismMinion (L := L) A B).minor_comp _ _ (p j₁ (zE E j₁))).symm.trans
              (by rw [hih, hadj])
          have hEq : ∀ (k : Fin (Lc + 1)) (hk : j.succ = k) (hle'' : j₁ ≤ k),
              (polymorphismMinion (L := L) A B).minor
                (fun a => eL k (projMulti j₁ k hle'' (fun i => (g.edges.get (E i)).constraint)
                  ((eL j₁).symm a)))
                (p j₁ (zE E j₁)) = p k (zE E k) := by
            intro k hk; subst hk; intro _; exact hgoal
          exact hEq j₂ hj_succ hle
      exact haux (j₂.val - j₁.val) j₂ hle rfl
    -- Step 1: Averaging over `(j₁, j₂)`
    let good (j₁ j₂ : Fin (Lc + 1)) (E : Fin Lc → Fin g.edges.length) : Prop :=
      ∃ hlt : j₁ < j₂,
        ∃ a ∈ sel (p j₁ (zE E j₁)), ∃ b ∈ sel (p j₂ (zE E j₂)),
          (g.edges.get (E ⟨j₁.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₂.isLt)⟩)).constraint
            (((eL j₁).symm a).2 ⟨0, by have := Fin.lt_def.mp hlt; omega⟩) =
          ((eL j₂).symm b).1 ⟨j₁.val, hlt⟩
    have hex_good : ∀ E : Fin Lc → Fin g.edges.length, ∃ j₁ j₂ : Fin (Lc + 1), good j₁ j₂ E := by
      intro E
      let πE : ∀ j₁ j₂ : Fin (Lc + 1), j₁ ≤ j₂ → Fin (nLab j₁) → Fin (nLab j₂) :=
        fun j₁ j₂ hle a =>
          eL j₂ (projMulti j₁ j₂ hle (fun i => (g.edges.get (E i)).constraint) ((eL j₁).symm a))
      rcases hchain nLab (fun j => p j (zE E j)) πE (fun j₁ j₂ hle => hminor_multi E j₁ j₂ hle)
          (fun j a => by simp [πE, hproj_refl])
          (fun j₁ j₂ j₃ h₁₂ h₂₃ a => by simp [πE, hproj_comp]) with ⟨j₁, j₂, hlt, a, ha, hb⟩
      refine ⟨j₁, j₂, hlt, a, ha, _, hb, ?_⟩
      simp only [πE, Equiv.symm_apply_apply, projMulti, lt_irrefl, dite_false, Nat.sub_self]
    have hsum1 : g.edges.length ^ Lc ≤
        ∑ j₁ : Fin (Lc + 1), ∑ j₂ : Fin (Lc + 1),
          (Finset.univ.filter fun E => good j₁ j₂ E).card := by
      calc g.edges.length ^ Lc
          = ∑ _E : Fin Lc → Fin g.edges.length, (1 : ℕ) := by simp
        _ ≤ ∑ E : Fin Lc → Fin g.edges.length,
              ∑ j₁ : Fin (Lc + 1), ∑ j₂ : Fin (Lc + 1), if good j₁ j₂ E then 1 else 0 := by
            refine Finset.sum_le_sum fun E _ => ?_
            rcases hex_good E with ⟨j₁, j₂, hgood⟩
            have h1 := Finset.single_le_sum (f := fun j₂' => if good j₁ j₂' E then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₂)
            have h2 := Finset.single_le_sum
              (f := fun j₁' => ∑ j₂' : Fin (Lc + 1), if good j₁' j₂' E then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁)
            simp only [hgood, ite_true] at h1; exact h1.trans h2
        _ = ∑ j₁ : Fin (Lc + 1), ∑ j₂ : Fin (Lc + 1),
              (Finset.univ.filter fun E => good j₁ j₂ E).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j₂ _ => by simp [Finset.sum_boole]
    have hex_pair : ∃ j₁ j₂ : Fin (Lc + 1),
        g.edges.length ^ Lc ≤ (Lc + 1) ^ 2 * (Finset.univ.filter fun E => good j₁ j₂ E).card := by
      by_contra hall; push Not at hall
      have hlt_sum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (Lc + 1)))
        fun j₁ _ => Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j₂ _ => hall j₁ j₂
      simp_rw [← Finset.mul_sum] at hlt_sum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
      nlinarith
    rcases hex_pair with ⟨j₁, j₂, hpair⟩
    have hj12 : j₁ < j₂ := by
      by_contra hnot
      have hempty : (Finset.univ.filter fun E => good j₁ j₂ E) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun E _ h => hnot h.1
      rw [hempty, Finset.card_empty, mul_zero] at hpair
      have : 0 < g.edges.length ^ Lc := Nat.pow_pos hE_pos; omega
    -- Step 2: Fix coordinates of `E` other than `i₀ = j₁`
    let i₀ : Fin Lc := ⟨j₁.val, by have := Fin.lt_def.mp hj12; omega⟩
    let e₀ : Fin g.edges.length := ⟨0, hE_pos⟩
    let projRest (E : Fin Lc → Fin g.edges.length) : Fin Lc → Fin g.edges.length :=
      Function.update E i₀ e₀
    let restImg : Finset (Fin Lc → Fin g.edges.length) := Finset.univ.image projRest
    have hfib_card : ∀ E₀ ∈ restImg,
        (Finset.univ.filter fun E => projRest E = E₀).card = g.edges.length := by
      intro E₀ hE₀; rcases Finset.mem_image.mp hE₀ with ⟨E', _, rfl⟩
      have hbij : Finset.univ.filter (fun E => projRest E = projRest E') =
          Finset.univ.image (fun e : Fin g.edges.length => Function.update E' i₀ e) := by
        ext E; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hEq; refine ⟨E i₀, funext fun i => ?_⟩
          by_cases hi : i = i₀
          · subst hi; simp
          · rw [Function.update_of_ne hi]
            simpa [projRest, Function.update_of_ne hi] using (congrFun hEq i).symm
        · rintro ⟨e, rfl⟩; funext i; by_cases hi : i = i₀ <;> simp [projRest, hi]
      rw [hbij, Finset.card_image_of_injective _ fun e₁ e₂ hEq => by
        simpa using congrFun hEq i₀]
      simp
    have hrestImg_mul : restImg.card * g.edges.length = g.edges.length ^ Lc := by
      have h1 : (Finset.univ : Finset (Fin Lc → Fin g.edges.length)).card =
          ∑ E₀ ∈ restImg, (Finset.univ.filter fun E => projRest E = E₀).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (fun E _ => Finset.mem_image_of_mem projRest (Finset.mem_univ E))]
        exact Finset.sum_congr rfl fun E₀ _ => (Finset.card_eq_sum_ones _).symm
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul] at h1
      simpa using h1.symm
    have hsum2 : (Finset.univ.filter fun E => good j₁ j₂ E).card =
        ∑ E₀ ∈ restImg, (Finset.univ.filter fun e : Fin g.edges.length =>
          good j₁ j₂ (Function.update E₀ i₀ e)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (fun E _ => Finset.mem_image_of_mem projRest (Finset.mem_univ E))]
      refine Finset.sum_congr rfl fun E₀ hE₀ => ?_
      rcases Finset.mem_image.mp hE₀ with ⟨E', _, rfl⟩
      have hbij : (Finset.univ.filter fun E => good j₁ j₂ E).filter
            (fun E => projRest E = projRest E') =
          (Finset.univ.filter fun e => good j₁ j₂ (Function.update (projRest E') i₀ e)).image
            (fun e => Function.update (projRest E') i₀ e) := by
        ext E; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hgE, hpE⟩
          have hEq : Function.update (projRest E') i₀ (E i₀) = E := by
            funext i; by_cases hi : i = i₀
            · subst hi; simp
            · rw [Function.update_of_ne hi]
              simpa [projRest, hi] using (congrFun hpE i).symm
          exact ⟨E i₀, hEq.symm ▸ hgE, hEq⟩
        · rintro ⟨e, hge, rfl⟩
          exact ⟨hge, funext fun i => by by_cases hi : i = i₀ <;> simp [projRest, hi]⟩
      rw [← Finset.card_eq_sum_ones, hbij, Finset.card_image_of_injective _ fun e₁ e₂ hEq => by
        simpa using congrFun hEq i₀]
    have hex_E0 : ∃ E₀ ∈ restImg,
        g.edges.length ≤ (Lc + 1) ^ 2 * (Finset.univ.filter fun e : Fin g.edges.length =>
          good j₁ j₂ (Function.update E₀ i₀ e)).card := by
      by_contra hall; push Not at hall
      have hlt_sum := Finset.sum_lt_sum_of_nonempty
        ⟨projRest (fun _ => e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ hall
      rw [← Finset.mul_sum, ← hsum2, Finset.sum_const, smul_eq_mul] at hlt_sum
      have hlt_mul : (Lc + 1) ^ 2 * (Finset.univ.filter fun E => good j₁ j₂ E).card *
          g.edges.length < restImg.card * g.edges.length * g.edges.length := by nlinarith
      rw [hrestImg_mul] at hlt_mul
      have := Nat.mul_le_mul_right g.edges.length hpair; omega
    rcases hex_E0 with ⟨E₀, _, hE0_bound⟩
    -- Step 3: Build `K^2` candidate labellings and average over `Fin K × Fin K`
    let zL (u : ℕ) : Fin Lc → Fin N := fun i =>
      if i = i₀ then if hu : u < N then ⟨u, hu⟩ else ⟨0, hN_pos g⟩ else zE E₀ j₁ i
    let zR (w : ℕ) : Fin Lc → Fin N := fun i =>
      if i = i₀ then if hw : w < N then ⟨w, hw⟩ else ⟨0, hN_pos g⟩ else zE E₀ j₂ i
    have hzL_eq : ∀ e : Fin g.edges.length,
        zE (Function.update E₀ i₀ e) j₁ = zL (g.edges.get e).src := fun e => by
      funext i; dsimp only [zE, zL]; by_cases hi : i = i₀
      · subst hi; have hnot : ¬ (i₀.val < j₁.val) := by dsimp [i₀]; omega
        simp only [ite_true, hnot, ite_false, Function.update_self]
        split_ifs with h
        · rfl
        · exact False.elim (h (hN_src g _ (List.get_mem _ _)))
      · simp only [hi, ite_false, Function.update_of_ne hi]
    have hzR_eq : ∀ e : Fin g.edges.length,
        zE (Function.update E₀ i₀ e) j₂ = zR (g.edges.get e).dst := fun e => by
      funext i; dsimp only [zE, zR]; by_cases hi : i = i₀
      · subst hi; have hlt_i0 : i₀.val < j₂.val := hj12
        simp only [ite_true, hlt_i0, Function.update_self]
        split_ifs with h
        · rfl
        · exact False.elim (h (hN_dst g _ (List.get_mem _ _)))
      · simp only [hi, ite_false, Function.update_of_ne hi]
    let fL (r : Fin K) (u : ℕ) : LCBeta kLC :=
      let := hNeZ j₁
      let a := (sel (p j₁ (zL u))).toList.getD r.val (eL j₁ (fun _ => γ₀, fun _ => β₀))
      ((eL j₁).symm a).2 ⟨0, by have := Fin.lt_def.mp hj12; omega⟩
    let fR (s : Fin K) (w : ℕ) : LCGamma kLC :=
      let := hNeZ j₂
      let b := (sel (p j₂ (zR w))).toList.getD s.val (eL j₂ (fun _ => γ₀, fun _ => β₀))
      ((eL j₂).symm b).1 ⟨j₁.val, hj12⟩
    have hsat_exists : ∀ e : Fin g.edges.length, good j₁ j₂ (Function.update E₀ i₀ e) →
        ∃ (r s : Fin K),
          (g.edges.get e).constraint (fL r (g.edges.get e).src) = fR s (g.edges.get e).dst := by
      intro e ⟨_, a, ha, b, hb, hEq⟩
      rw [hzL_eq e] at ha; rw [hzR_eq e] at hb
      let := hNeZ j₁; let := hNeZ j₂
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha) with ⟨r, hr, hra⟩
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hb) with ⟨s, hs, hsb⟩
      have hrK : r < K := (Finset.length_toList _ ▸ hr).trans_le (hcard _)
      have hsK : s < K := (Finset.length_toList _ ▸ hs).trans_le (hcard _)
      refine ⟨⟨r, hrK⟩, ⟨s, hsK⟩, ?_⟩
      dsimp only [fL, fR]
      rw [List.getD_eq_getElem _ _ hr, hra, List.getD_eq_getElem _ _ hs, hsb]
      simpa [i₀] using hEq
    let satE (r s : Fin K) : Finset (Fin g.edges.length) :=
      Finset.univ.filter fun e => (g.edges.get e).constraint (fL r (g.edges.get e).src) =
        fR s (g.edges.get e).dst
    have hsum3 : (Finset.univ.filter fun e : Fin g.edges.length =>
          good j₁ j₂ (Function.update E₀ i₀ e)).card ≤
        ∑ r : Fin K, ∑ s : Fin K, (satE r s).card := by
      calc (Finset.univ.filter fun e : Fin g.edges.length =>
            good j₁ j₂ (Function.update E₀ i₀ e)).card
          = ∑ _e ∈ Finset.univ.filter (fun e => good j₁ j₂ (Function.update E₀ i₀ e)), (1 : ℕ) := by
            simp
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e => good j₁ j₂ (Function.update E₀ i₀ e)),
              ∑ r : Fin K, ∑ s : Fin K, if e ∈ satE r s then 1 else 0 := by
            refine Finset.sum_le_sum fun e he => ?_
            rcases hsat_exists e (Finset.mem_filter.mp he).2 with ⟨r, s, hrs⟩
            have hmem : e ∈ satE r s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩
            have h1 := Finset.single_le_sum (f := fun s' => if e ∈ satE r s' then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
            have h2 := Finset.single_le_sum
              (f := fun r' => ∑ s' : Fin K, if e ∈ satE r' s' then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            simp only [hmem, ↓reduceIte] at h1; exact h1.trans h2
        _ ≤ ∑ e : Fin g.edges.length, ∑ r : Fin K, ∑ s : Fin K, if e ∈ satE r s then 1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
        _ = ∑ r : Fin K, ∑ s : Fin K, (satE r s).card := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => by simp
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have hex_rs : ∃ r s : Fin K, g.edges.length ≤ K ^ 2 * (Lc + 1) ^ 2 * (satE r s).card := by
      by_contra hall; push Not at hall
      have hlt_sum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin K))
        fun r _ => Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hall r s
      simp_rw [← Finset.mul_sum] at hlt_sum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
      have h1 : g.edges.length ≤ (Lc + 1) ^ 2 * ∑ r : Fin K, ∑ s : Fin K, (satE r s).card :=
        hE0_bound.trans (Nat.mul_le_mul_left _ hsum3)
      have h2 : K * (K * g.edges.length) = K ^ 2 * g.edges.length := by ring
      nlinarith
    rcases hex_rs with ⟨r, s, hrs⟩
    let σ : ℕ → LCBeta kLC × LCGamma kLC := fun u => (fL r u, fR s u)
    have hsat_compl : (satE r s).card + ((g.toGraph projectionEval).unsatEdges σ).card =
        g.edges.length := by
      have hdisj : Disjoint (satE r s) ((g.toGraph projectionEval).unsatEdges σ) :=
        Finset.disjoint_left.mpr fun e he1 he2 =>
          (ConstraintGraph.mem_unsatEdges.mp he2)
            ((satisfies_toGraph_projectionEval_iff g σ e).mpr (Finset.mem_filter.mp he1).2)
      have hunion : satE r s ∪ ((g.toGraph projectionEval).unsatEdges σ) = Finset.univ := by
        ext e; simp only [satE, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff, iff_true]
        exact em _
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
    have hfrac : 1 / ((K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2) ≤
        1 - (g.toGraph projectionEval).unsatFrac σ := by
      have hE_real : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hE_pos
      have hden_pos : (0 : ℝ) < (K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2 := by positivity
      have hsat_real : (g.edges.length : ℝ) ≤ (K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2 *
          ((satE r s).card : ℝ) := by exact_mod_cast hrs
      have hcompl_real : ((satE r s).card : ℝ) =
          (g.edges.length : ℝ) - (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) := by
        have : ((satE r s).card : ℝ) +
            (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) = (g.edges.length : ℝ) := by
          exact_mod_cast hsat_compl
        linarith
      rw [ConstraintGraph.unsatFrac, Fintype.card_fin, one_sub_div hE_real.ne', ← hcompl_real,
        div_le_div_iff₀ hden_pos hE_real, one_mul]; linarith
    have hval_le := ConstraintGraph.unsatVal_le (g.toGraph projectionEval) σ
    have hgt : δ < 1 - (g.toGraph projectionEval).unsatVal := by
      have h1 : δ < 1 / ((K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2) := by
        have hden : (0 : ℝ) < (K : ℝ) ^ 2 * ((Lc : ℝ) + 1) ^ 2 := by positivity
        dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) hden]; linarith
      linarith
    linarith [hg.1]

/-- **Bounded-selection NP-hardness theorem** (Barto–Bulín–Krokhin–Opršal 2021): if
$\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ admits a $(K, L)$-bounded coordinate selection for
constants $K, L > 0$, then $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is `PromiseProblem.NPHard`. -/
theorem npHard_of_boundedSelection {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Finite A] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) {K Lc : ℕ} (hK : 0 < K) (hLc : 0 < Lc)
    (hsel : (polymorphismMinion (L := L) A B).HasBoundedSelection K Lc) :
    PromiseProblem.NPHard encStructure (pcspProblem v A B hAB) :=
  npHard_of_chainSelection v A B hAB hK hLc hsel.hasChainSelection

/-- If $\mathrm{Pol}(\mathbf{A}, \mathbf{B})$ maps homomorphically to the monoidal minion
$\mathscr{M}_{M, a}$ of a non-regular element $a$ in a finite monoid $M$, then
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ is `PromiseProblem.NPHard`. -/
theorem npHard_of_minionHom_monoidalMinion_not_isRegular
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A B : Type) [Finite A] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) {M : Type*} [Monoid M] [Finite M] {a : M}
    (ha : ¬ Monoid.IsRegular a)
    (ξ : MinionHom (polymorphismMinion (L := L) A B) (monoidalMinion a)) :
    PromiseProblem.NPHard encStructure (pcspProblem v A B hAB) := by
  let := Fintype.ofFinite M
  exact npHard_of_boundedSelection v A B hAB Fintype.card_pos Nat.one_pos
    (ξ.hasBoundedSelection (monoidalMinion_hasBoundedSelection_of_not_isRegular ha))
end PCSP
end Computability
end PaperLib
