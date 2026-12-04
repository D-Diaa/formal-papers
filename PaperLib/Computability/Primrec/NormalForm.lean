module

public import Mathlib.Computability.Ackermann
public import Mathlib.Computability.RE

import TauCeti.Computability.RE

/-!
# Kleene's Normal Form Theorem, Computably Enumerable Projections, and Growth Domination

This module develops Kleene's unary computation predicate `Nat.KleeneT` and output-extraction
function `Nat.kleeneU`, establishes uniqueness and soundness/completeness of least-fuel
computation witnesses, proves Kleene's Normal Form Theorem for partial recursive functions and
total computable functions (both in partial `Nat.rfind` form and in total `Nat.find` value form),
characterizes computably enumerable predicates `REPred` on arbitrary `Primcodable` carriers as
existential projections of decidable binary primitive recursive relations, and establishes the
eventual strict domination criterion `Nat.EventuallyDominatesPrimrec` for separating total
computable functions (such as shifted and truncated Ackermann--Péter diagonals) from the unary
primitive recursive class.

## Main declarations

- `Nat.kleeneU`, `Nat.kleeneU_def`, `Nat.kleeneU_apply`, `Nat.kleeneU_pair`, `Nat.kleeneU_zero`:
  Kleene's output-extraction function $U(w) := \pi_2(w)$ and its evaluation rules.
- `Nat.KleeneT`, `Nat.kleeneT_iff`, `Nat.kleeneT_pair_iff`,
  `Nat.kleeneT_succ_pair_iff`, `Nat.instDecidableKleeneT`, `Nat.instDecidablePredKleeneT`,
  `Nat.not_kleeneT_zero_pair`, `Nat.not_kleeneT_zero`, `Nat.kleeneT_encode_zero`,
  `Nat.exists_kleeneT`, `Nat.exists_not_kleeneT`: Kleene's unary computation predicate
  $T_1(e, x, w)$, its decidability instances, zero-fuel exclusions, and non-vacuity witnesses.
- `Primrec.nat_kleeneU`, `Primrec.nat_kleeneT`, `Primrec.nat_kleeneT_rel`,
  `Primrec.nat_kleeneT_apply`: primitive recursiveness of `Nat.kleeneU` and `Nat.KleeneT`.
- `Nat.KleeneT.unique`, `Nat.KleeneT.mem_eval`, `Nat.mem_eval_ofNat_iff_kleeneT`,
  `Nat.dom_eval_ofNat_iff_exists_kleeneT`, `Nat.dom_eval_ofNat_iff_existsUnique_kleeneT`:
  uniqueness, soundness, and completeness of Kleene computation witnesses.
- `Nat.eval_ofNat_eq_kleeneU_rfind`, `Nat.eval_ofNat_eq_some_kleeneU_find`,
  `Nat.partrec_iff_exists_index_kleeneNormalForm`,
  `Nat.partrec_iff_exists_primrecRel_kleeneNormalForm`,
  `Nat.partrec_iff_exists_primrec₂_kleeneNormalForm`,
  `Nat.partrec_iff_exists_primrecRel_mem_kleeneNormalForm`,
  `Nat.computable_iff_exists_index_kleeneNormalForm`,
  `Nat.computable_iff_exists_index_kleeneU_find`,
  `Nat.computable_iff_exists_primrecRel_kleeneNormalForm`,
  `Nat.computable_iff_exists_primrec₂_kleeneNormalForm`,
  `Nat.computable_iff_exists_primrecRel_kleeneU_find`: Kleene's Normal Form Theorem for partial
  recursive and total computable functions on `ℕ`.
- `rePred_iff_exists_primrecRel`, `rePred_iff_exists_primrec₂_bool`: primitive recursive
  existential projection characterizations of `REPred` on any `[Primcodable α]`.
- `Nat.EventuallyDominatesPrimrec`, `Nat.eventuallyDominatesPrimrec_iff`,
  `Nat.EventuallyDominatesPrimrec.not_primrec`, `Nat.not_eventuallyDominatesPrimrec_of_primrec`,
  `Nat.EventuallyDominatesPrimrec.comp_add_right`, `Nat.EventuallyDominatesPrimrec.sub_const`,
  `Nat.EventuallyDominatesPrimrec.not_primrec_add_right`,
  `Nat.EventuallyDominatesPrimrec.not_primrec_sub_const`, `Nat.computable_ack_diag`,
  `Nat.eventuallyDominatesPrimrec_ack_diag`, `Nat.computable_ack_diag_shift`,
  `Nat.not_primrec_ack_diag_shift`, `Nat.computable_ack_diag_sub`,
  `Nat.not_primrec_ack_diag_sub`, `Nat.exists_eventuallyDominatesPrimrec`,
  `Nat.exists_not_eventuallyDominatesPrimrec`: eventual strict domination over unary primitive
  recursive functions and shifted/truncated Ackermann diagonal separations.
-/

public section

/-! ### Kleene's computation predicate $T_1$ and output extractor $U$ -/

namespace Nat

/-- Kleene's output-extraction function $U(w) := \pi_2(w)$, returning the right projection of a
paired computation witness $w = \langle s, y \rangle$. -/
def kleeneU (w : ℕ) : ℕ :=
  w.unpair.2

/-- Explicit function-level formula for `Nat.kleeneU`. -/
theorem kleeneU_def : kleeneU = fun w ↦ w.unpair.2 :=
  (rfl)

/-- Pointwise evaluation of `Nat.kleeneU` via `Nat.unpair`. -/
@[grind =]
theorem kleeneU_apply (w : ℕ) : kleeneU w = w.unpair.2 :=
  (rfl)

/-- Applying `Nat.kleeneU` to an encoded pair `Nat.pair s y` extracts the output `y`. -/
@[simp, grind =]
theorem kleeneU_pair (s y : ℕ) : kleeneU (Nat.pair s y) = y := by
  simp [kleeneU]

/-- Applying `Nat.kleeneU` at `0` yields `0`. -/
@[simp, grind =]
theorem kleeneU_zero : kleeneU 0 = 0 := by
  simp [kleeneU]

/-- Kleene's unary computation predicate $T_1(e, x, w)$, asserting that $w = \langle s, y \rangle$
records the least fuel bound $s = \pi_1(w)$ at which the $e$-th partial recursive program code
`Denumerable.ofNat Nat.Partrec.Code e` halts on input $x$, paired with its output
$y = \pi_2(w)$. -/
def KleeneT (e x w : ℕ) : Prop :=
  Nat.Partrec.Code.evaln w.unpair.1 (Denumerable.ofNat Nat.Partrec.Code e) x =
      some w.unpair.2 ∧
    ∀ t < w.unpair.1,
      Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) x = none

/-- Unfolding characterization of `Nat.KleeneT` in terms of `w.unpair`. -/
@[grind =]
theorem kleeneT_iff {e x w : ℕ} :
    KleeneT e x w ↔
      Nat.Partrec.Code.evaln w.unpair.1 (Denumerable.ofNat Nat.Partrec.Code e) x =
          some w.unpair.2 ∧
        ∀ t < w.unpair.1,
          Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) x = none :=
  Iff.rfl

/-- Characterization of `Nat.KleeneT` on an explicit pair `Nat.pair s y`. -/
@[grind =]
theorem kleeneT_pair_iff {e x s y : ℕ} :
    KleeneT e x (Nat.pair s y) ↔
      Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) x = some y ∧
        ∀ t < s, Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) x = none := by
  simp [KleeneT]

/-- Characterization of `Nat.KleeneT` on a positive-fuel pair `Nat.pair (s + 1) y`. -/
@[simp, grind =]
theorem kleeneT_succ_pair_iff {e x s y : ℕ} :
    KleeneT e x (Nat.pair (s + 1) y) ↔
      Nat.Partrec.Code.evaln (s + 1) (Denumerable.ofNat Nat.Partrec.Code e) x = some y ∧
        ∀ t < s + 1,
          Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) x = none := by
  simp [KleeneT]

/-- Decidability of Kleene's computation predicate `Nat.KleeneT e x w`. -/
instance instDecidableKleeneT (e x w : ℕ) : Decidable (KleeneT e x w) :=
  decidable_of_iff' _ kleeneT_iff

/-- Decidability of Kleene's computation predicate viewed as a predicate on `ℕ × ℕ × ℕ`. -/
instance instDecidablePredKleeneT :
    DecidablePred fun p : ℕ × ℕ × ℕ ↦ KleeneT p.1 p.2.1 p.2.2 :=
  fun p ↦ instDecidableKleeneT p.1 p.2.1 p.2.2

/-- At fuel `0`, step-bounded evaluation always returns `none`, so `Nat.pair 0 y` is never a valid
computation witness for `Nat.KleeneT`. -/
@[simp]
theorem not_kleeneT_zero_pair (e x y : ℕ) : ¬ KleeneT e x (Nat.pair 0 y) := by
  simp [kleeneT_pair_iff, Nat.Partrec.Code.evaln]

/-- The witness `0 = Nat.pair 0 0` never satisfies `Nat.KleeneT`. -/
@[simp]
theorem not_kleeneT_zero (e x : ℕ) : ¬ KleeneT e x 0 := by
  simp [KleeneT, Nat.Partrec.Code.evaln]

/-- Explicit computation witness for the constant-zero code `Nat.Partrec.Code.zero` on input `0`:
it halts at least fuel `1` with output `0`, so `Nat.KleeneT` holds at `Nat.pair 1 0`. -/
theorem kleeneT_encode_zero :
    KleeneT (Encodable.encode Nat.Partrec.Code.zero) 0 (Nat.pair 1 0) := by
  simp only [kleeneT_succ_pair_iff, Nat.zero_add, Denumerable.ofNat_encode]
  refine ⟨by simp [Nat.Partrec.Code.evaln], fun t ht ↦ ?_⟩
  obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
  simp [Nat.Partrec.Code.evaln]

/-- Non-vacuity witness: there exist `(e, x, w)` on the infinite carrier `ℕ` satisfying
`Nat.KleeneT e x w`. -/
theorem exists_kleeneT : ∃ e x w : ℕ, KleeneT e x w :=
  ⟨Encodable.encode Nat.Partrec.Code.zero, 0, Nat.pair 1 0, kleeneT_encode_zero⟩

/-- Non-tautology witness: there exist `(e, x, w)` on `ℕ` falsifying `Nat.KleeneT e x w`. -/
theorem exists_not_kleeneT : ∃ e x w : ℕ, ¬ KleeneT e x w :=
  ⟨0, 0, 0, not_kleeneT_zero 0 0⟩

end Nat

/-! ### Primitive recursiveness of `Nat.kleeneU` and `Nat.KleeneT` -/

/-- Kleene's output-extraction function `Nat.kleeneU` is primitive recursive. -/
theorem Primrec.nat_kleeneU : Primrec Nat.kleeneU :=
  Primrec.snd.comp Primrec.unpair

/-- Kleene's ternary computation predicate `Nat.KleeneT` is a decidable primitive recursive
predicate on `ℕ × ℕ × ℕ`. -/
theorem Primrec.nat_kleeneT :
    PrimrecPred fun p : ℕ × ℕ × ℕ ↦ Nat.KleeneT p.1 p.2.1 p.2.2 := by
  have heval :
      Primrec fun p : ℕ × (ℕ × ℕ) ↦
        Nat.Partrec.Code.evaln p.1 (Denumerable.ofNat Nat.Partrec.Code p.2.1) p.2.2 :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.fst.pair ((Primrec.ofNat Nat.Partrec.Code).comp
        (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd))
  have hs : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hex : Primrec fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hfirst :
      PrimrecPred fun p : ℕ × ℕ × ℕ ↦
        Nat.Partrec.Code.evaln p.2.2.unpair.1
          (Denumerable.ofNat Nat.Partrec.Code p.1) p.2.1 = some p.2.2.unpair.2 :=
    Primrec.eq.comp (heval.comp (hs.pair hex)) (Primrec.option_some.comp hy)
  have hnoneRel :
      PrimrecRel fun (t : ℕ) (q : ℕ × ℕ) ↦
        Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code q.1) q.2 = none :=
    Primrec.eq.comp heval (Primrec.const none)
  have hforall :
      PrimrecPred fun p : ℕ × ℕ × ℕ ↦
        ∀ t < p.2.2.unpair.1,
          Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code p.1) p.2.1 = none :=
    (hnoneRel.forall_mem_list.comp (Primrec.list_range.comp hs) hex).of_eq fun p ↦ by simp
  exact hfirst.and hforall

/-- Kleene's computation predicate `Nat.KleeneT` viewed as a binary relation between `(e, x)` and
the witness `w` is primitive recursive. -/
theorem Primrec.nat_kleeneT_rel :
    PrimrecRel fun (p : ℕ × ℕ) (w : ℕ) ↦ Nat.KleeneT p.1 p.2 w :=
  Primrec.nat_kleeneT.comp
    ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

/-- For each fixed Gödel index `e : ℕ`, the binary relation `(x, w) ↦ Nat.KleeneT e x w` is
primitive recursive. -/
theorem Primrec.nat_kleeneT_apply (e : ℕ) :
    PrimrecRel fun x w ↦ Nat.KleeneT e x w :=
  Primrec.nat_kleeneT.comp ((Primrec.const e).pair Primrec.id)

/-! ### Witness uniqueness and Kleene's Normal Form Theorem -/

namespace Nat

/-- Computation witnesses for `Nat.KleeneT` are unique: for fixed Gödel index `e` and input `x`,
at most one `w : ℕ` satisfies `Nat.KleeneT e x w`. -/
theorem KleeneT.unique {e x w₁ w₂ : ℕ} (h₁ : KleeneT e x w₁) (h₂ : KleeneT e x w₂) :
    w₁ = w₂ := by
  obtain ⟨he₁, hm₁⟩ := kleeneT_iff.1 h₁
  obtain ⟨he₂, hm₂⟩ := kleeneT_iff.1 h₂
  have hs : w₁.unpair.1 = w₂.unpair.1 := by
    rcases lt_trichotomy w₁.unpair.1 w₂.unpair.1 with hlt | heq | hgt
    · rw [hm₂ _ hlt] at he₁
      cases he₁
    · exact heq
    · rw [hm₁ _ hgt] at he₂
      cases he₂
  have hy : w₁.unpair.2 = w₂.unpair.2 := by
    rw [hs] at he₁
    exact Option.some.inj (he₁.symm.trans he₂)
  rw [← Nat.pair_unpair w₁, ← Nat.pair_unpair w₂, hs, hy]

/-- Soundness of computation witnesses: if `Nat.KleeneT e x w` holds, then the $e$-th partial
recursive code on input `x` evaluates to `Nat.kleeneU w`. -/
theorem KleeneT.mem_eval {e x w : ℕ} (h : KleeneT e x w) :
    kleeneU w ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x :=
  Nat.Partrec.Code.evaln_sound h.1

/-- Soundness and completeness of `Nat.KleeneT` and `Nat.kleeneU`: the $e$-th partial recursive
code outputs `y` on input `x` if and only if there exists a computation witness `w` with
`Nat.KleeneT e x w` and `Nat.kleeneU w = y`. -/
theorem mem_eval_ofNat_iff_kleeneT {e x y : ℕ} :
    y ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x ↔
      ∃ w, KleeneT e x w ∧ kleeneU w = y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hex :
        ∃ s, (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) x).isSome := by
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hy
      exact ⟨s, Option.isSome_iff_exists.2 ⟨y, hs⟩⟩
    let s₀ := Nat.find hex
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
    have hy₀_mem : y₀ ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x :=
      Nat.Partrec.Code.evaln_sound hy₀
    obtain rfl : y₀ = y := Part.mem_unique hy₀_mem hy
    refine ⟨Nat.pair s₀ y₀, ?_, kleeneU_pair s₀ y₀⟩
    rw [KleeneT, Nat.unpair_pair]
    refine ⟨hy₀, fun t ht ↦ ?_⟩
    have hnot := Nat.find_min hex ht
    cases h : Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code e) x with
    | none => rfl
    | some z => simp [h] at hnot
  · rintro ⟨w, hw, rfl⟩
    exact hw.mem_eval

/-- Halting of the $e$-th partial recursive code on input `x` is equivalent to existence of a
Kleene computation witness `w`. -/
theorem dom_eval_ofNat_iff_exists_kleeneT {e x : ℕ} :
    ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom ↔ ∃ w, KleeneT e x w := by
  rw [Part.dom_iff_mem]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨kleeneU w, hw.mem_eval⟩⟩
  obtain ⟨w, hw, -⟩ := mem_eval_ofNat_iff_kleeneT.1 hy
  exact ⟨w, hw⟩

/-- Halting of the $e$-th partial recursive code on input `x` is equivalent to unique existence
of a Kleene computation witness `w`. -/
theorem dom_eval_ofNat_iff_existsUnique_kleeneT {e x : ℕ} :
    ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom ↔ ∃! w, KleeneT e x w := by
  rw [dom_eval_ofNat_iff_exists_kleeneT]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw, fun w' hw' ↦ hw'.unique hw⟩, fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩⟩

private theorem mem_rfind_some_bool {p : ℕ → Bool} {w : ℕ} :
    w ∈ Nat.rfind (fun v ↦ Part.some (p v)) ↔ p w = true ∧ ∀ m < w, p m = false := by
  refine (Nat.mem_rfind (p := fun v ↦ Part.some (p v)) (n := w)).trans ?_
  simp only [Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩

private theorem mem_rfind_some_decide {P : ℕ → Prop} [DecidablePred P] {w : ℕ} :
    w ∈ Nat.rfind (fun v ↦ Part.some (decide (P v))) ↔ P w ∧ ∀ m < w, ¬ P m := by
  simpa using mem_rfind_some_bool (p := fun v ↦ decide (P v)) (w := w)

/-- **Kleene's Normal Form Theorem (index evaluation form)**: for every Gödel index `e : ℕ` and
input `x : ℕ`, the partial recursive evaluation `(Denumerable.ofNat Nat.Partrec.Code e).eval x`
equals `U(μ w. T₁(e, x, w))` as a `Part ℕ` value. -/
theorem eval_ofNat_eq_kleeneU_rfind (e x : ℕ) :
    (Denumerable.ofNat Nat.Partrec.Code e).eval x =
      (Nat.rfind fun w ↦ Part.some (decide (KleeneT e x w))).map kleeneU := by
  refine Part.ext fun y ↦ ?_
  rw [mem_eval_ofNat_iff_kleeneT, Part.mem_map_iff]
  refine ⟨fun ⟨w, hw, hu⟩ ↦
      ⟨w, mem_rfind_some_decide.2 ⟨hw, fun m hm h' ↦ hm.ne (h'.unique hw)⟩, hu⟩,
    fun ⟨w, hw, hu⟩ ↦ ⟨w, (mem_rfind_some_decide.1 hw).1, hu⟩⟩

/-- When a computation witness exists (`h : ∃ w, KleeneT e x w`), the $e$-th partial recursive
code on input `x` evaluates to `Part.some (kleeneU (Nat.find h))`. -/
theorem eval_ofNat_eq_some_kleeneU_find (e x : ℕ) (h : ∃ w, KleeneT e x w) :
    (Denumerable.ofNat Nat.Partrec.Code e).eval x = Part.some (kleeneU (Nat.find h)) :=
  Part.eq_some_iff.2 (Nat.find_spec h).mem_eval

private theorem partrec_kleeneU_rfind_of_primrec₂ {r : ℕ → ℕ → Bool} (hr : Primrec₂ r) :
    Nat.Partrec fun x ↦ (Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU :=
  _root_.Partrec.nat_iff.1 <|
    (_root_.Partrec.rfind hr.to_comp.partrec₂).map
      (_root_.Primrec.nat_kleeneU.to_comp.comp Computable.snd).to₂

/-- **Kleene's Normal Form Theorem for partial recursive functions (Gödel-index form)**: a partial
function `f : ℕ →. ℕ` is partial recursive if and only if there exists an index `e : ℕ` such that
`f x = (Nat.rfind fun w ↦ Part.some (decide (KleeneT e x w))).map kleeneU` for all `x : ℕ`. -/
theorem partrec_iff_exists_index_kleeneNormalForm {f : ℕ →. ℕ} :
    Nat.Partrec f ↔
      ∃ e : ℕ, ∀ x : ℕ,
        f x = (Nat.rfind fun w ↦ Part.some (decide (KleeneT e x w))).map kleeneU := by
  refine ⟨fun hf ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.1 hf
    refine ⟨Encodable.encode c, fun x ↦ ?_⟩
    simpa using eval_ofNat_eq_kleeneU_rfind (Encodable.encode c) x
  · exact (partrec_kleeneU_rfind_of_primrec₂ (_root_.Primrec.nat_kleeneT_apply e).decide).of_eq
      fun x ↦ (he x).symm

/-- **Kleene's Normal Form Theorem for partial recursive functions (`PrimrecRel` form)**: a partial
function `f : ℕ →. ℕ` is partial recursive if and only if there exists a decidable binary primitive
recursive relation `R : ℕ → ℕ → Prop` such that `f x = U(μ w. R(x, w))` for all `x : ℕ`. -/
theorem partrec_iff_exists_primrecRel_kleeneNormalForm {f : ℕ →. ℕ} :
    Nat.Partrec f ↔
      ∃ (R : ℕ → ℕ → Prop) (inst : DecidableRel R), PrimrecRel R ∧
        ∀ x : ℕ,
          f x = (Nat.rfind fun w ↦ Part.some (@decide (R x w) (inst x w))).map kleeneU := by
  refine ⟨fun hf ↦ ?_, fun ⟨R, inst, hR, hRf⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := partrec_iff_exists_index_kleeneNormalForm.1 hf
    exact ⟨KleeneT e, inferInstance, _root_.Primrec.nat_kleeneT_apply e, he⟩
  · have hr : Primrec₂ fun x w ↦ @decide (R x w) (inst x w) := by
      let _ := inst
      exact hR.decide
    exact (partrec_kleeneU_rfind_of_primrec₂ hr).of_eq fun x ↦ (hRf x).symm

/-- **Kleene's Normal Form Theorem for partial recursive functions (Boolean `Primrec₂` form)**: a
partial function `f : ℕ →. ℕ` is partial recursive if and only if there exists a binary primitive
recursive Boolean test `r : ℕ → ℕ → Bool` such that
`f x = (Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU` for all `x : ℕ`. -/
theorem partrec_iff_exists_primrec₂_kleeneNormalForm {f : ℕ →. ℕ} :
    Nat.Partrec f ↔
      ∃ r : ℕ → ℕ → Bool, Primrec₂ r ∧
        ∀ x : ℕ, f x = (Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU := by
  refine ⟨fun hf ↦ ?_, fun ⟨r, hr, hrf⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := partrec_iff_exists_index_kleeneNormalForm.1 hf
    exact ⟨fun x w ↦ decide (KleeneT e x w), (_root_.Primrec.nat_kleeneT_apply e).decide, he⟩
  · exact (partrec_kleeneU_rfind_of_primrec₂ hr).of_eq fun x ↦ (hrf x).symm

/-- **Kleene's Normal Form Theorem for partial recursive functions (graph/least-witness form)**:
`f : ℕ →. ℕ` is partial recursive if and only if there exists a primitive recursive binary relation
`R : ℕ → ℕ → Prop` such that `y ∈ f x` holds precisely when `y` is extracted by `Nat.kleeneU` from
the least `w` satisfying `R x w`. -/
theorem partrec_iff_exists_primrecRel_mem_kleeneNormalForm {f : ℕ →. ℕ} :
    Nat.Partrec f ↔
      ∃ R : ℕ → ℕ → Prop, PrimrecRel R ∧
        ∀ x y : ℕ, y ∈ f x ↔ ∃ w : ℕ, R x w ∧ (∀ v < w, ¬ R x v) ∧ kleeneU w = y := by
  rw [partrec_iff_exists_primrec₂_kleeneNormalForm]
  refine ⟨fun ⟨r, hr, hrf⟩ ↦ ?_, fun ⟨R, hR, hRf⟩ ↦ ?_⟩
  · refine ⟨fun x w ↦ r x w = true,
      (_root_.Primrec.eq.comp hr (_root_.Primrec.const true)).primrecRel, fun x y ↦ ?_⟩
    rw [hrf x, Part.mem_map_iff]
    simp only [mem_rfind_some_bool, Bool.not_eq_true]
    exact ⟨fun ⟨w, ⟨hw1, hw2⟩, hu⟩ ↦ ⟨w, hw1, hw2, hu⟩,
      fun ⟨w, hw1, hw2, hu⟩ ↦ ⟨w, ⟨hw1, hw2⟩, hu⟩⟩
  · classical
    refine ⟨fun x w ↦ decide (R x w), hR.decide, fun x ↦ Part.ext fun y ↦ ?_⟩
    rw [hRf x y, Part.mem_map_iff]
    simp only [mem_rfind_some_decide]
    exact ⟨fun ⟨w, hw1, hw2, hu⟩ ↦ ⟨w, ⟨hw1, hw2⟩, hu⟩,
      fun ⟨w, ⟨hw1, hw2⟩, hu⟩ ↦ ⟨w, hw1, hw2, hu⟩⟩

/-- **Kleene's Normal Form Theorem for total computable functions (Gödel-index `Nat.rfind` form)**:
`g : ℕ → ℕ` is computable if and only if there exists an index `e : ℕ` such that
`∀ x, ∃ w, KleeneT e x w` and `U(μ w. T₁(e, x, w)) = Part.some (g x)` for all `x : ℕ`. -/
theorem computable_iff_exists_index_kleeneNormalForm {g : ℕ → ℕ} :
    Computable g ↔
      ∃ e : ℕ, (∀ x : ℕ, ∃ w : ℕ, KleeneT e x w) ∧
        ∀ x : ℕ,
          (Nat.rfind fun w ↦ Part.some (decide (KleeneT e x w))).map kleeneU =
            Part.some (g x) := by
  rw [Computable, _root_.Partrec.nat_iff, partrec_iff_exists_index_kleeneNormalForm]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, fun x ↦ ?_, fun x ↦ (he x).symm⟩,
    fun ⟨e, _, he⟩ ↦ ⟨e, fun x ↦ (he x).symm⟩⟩
  have hmem : g x ∈ (Nat.rfind fun w ↦ Part.some (decide (KleeneT e x w))).map kleeneU := by
    rw [← he x]
    exact Part.mem_some (g x)
  obtain ⟨w, hw, -⟩ := (Part.mem_map_iff kleeneU).1 hmem
  exact ⟨w, (mem_rfind_some_decide.1 hw).1⟩

/-- **Kleene's Normal Form Theorem for total computable functions (Gödel-index `Nat.find` form)**:
`g : ℕ → ℕ` is computable if and only if there exist an index `e : ℕ` and a total witness proof
`h : ∀ x, ∃ w, KleeneT e x w` such that `g x = kleeneU (Nat.find (h x))` for all `x : ℕ`. -/
theorem computable_iff_exists_index_kleeneU_find {g : ℕ → ℕ} :
    Computable g ↔
      ∃ (e : ℕ) (h : ∀ x : ℕ, ∃ w : ℕ, KleeneT e x w),
        ∀ x : ℕ, g x = kleeneU (Nat.find (h x)) := by
  rw [computable_iff_exists_index_kleeneNormalForm]
  refine ⟨fun ⟨e, hex, he⟩ ↦ ⟨e, hex, fun x ↦ ?_⟩, fun ⟨e, hex, he⟩ ↦ ⟨e, hex, fun x ↦ ?_⟩⟩
  · have h1 := eval_ofNat_eq_kleeneU_rfind e x
    have h2 := eval_ofNat_eq_some_kleeneU_find e x (hex x)
    exact Part.some_injective ((he x).symm.trans (h1.symm.trans h2))
  · rw [← eval_ofNat_eq_kleeneU_rfind, eval_ofNat_eq_some_kleeneU_find e x (hex x), he x]

/-- **Kleene's Normal Form Theorem for total computable functions (`PrimrecRel` `Nat.rfind` form)**:
`g : ℕ → ℕ` is computable if and only if there exists a decidable binary primitive recursive
relation `R : ℕ → ℕ → Prop` with `∀ x, ∃ w, R x w` and `U(μ w. R(x, w)) = Part.some (g x)` for all
`x : ℕ`. -/
theorem computable_iff_exists_primrecRel_kleeneNormalForm {g : ℕ → ℕ} :
    Computable g ↔
      ∃ (R : ℕ → ℕ → Prop) (inst : DecidableRel R),
        PrimrecRel R ∧ (∀ x : ℕ, ∃ w : ℕ, R x w) ∧
          ∀ x : ℕ,
            (Nat.rfind fun w ↦ Part.some (@decide (R x w) (inst x w))).map kleeneU =
              Part.some (g x) := by
  rw [Computable, _root_.Partrec.nat_iff, partrec_iff_exists_primrecRel_kleeneNormalForm]
  refine ⟨fun ⟨R, inst, hR, he⟩ ↦ ⟨R, inst, hR, fun x ↦ ?_, fun x ↦ (he x).symm⟩,
    fun ⟨R, inst, hR, _, he⟩ ↦ ⟨R, inst, hR, fun x ↦ (he x).symm⟩⟩
  let _ := inst
  have hmem :
      g x ∈ (Nat.rfind fun w ↦ Part.some (@decide (R x w) (inst x w))).map kleeneU := by
    rw [← he x]
    exact Part.mem_some (g x)
  obtain ⟨w, hw, -⟩ := (Part.mem_map_iff kleeneU).1 hmem
  exact ⟨w, (mem_rfind_some_decide.1 hw).1⟩

/-- **Kleene's Normal Form Theorem for total computable functions (Boolean `Primrec₂` form)**:
`g : ℕ → ℕ` is computable if and only if there exists a binary primitive recursive Boolean test
`r : ℕ → ℕ → Bool` with `∀ x, ∃ w, r x w = true` and
`(Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU = Part.some (g x)` for all `x : ℕ`. -/
theorem computable_iff_exists_primrec₂_kleeneNormalForm {g : ℕ → ℕ} :
    Computable g ↔
      ∃ r : ℕ → ℕ → Bool, Primrec₂ r ∧ (∀ x : ℕ, ∃ w : ℕ, r x w = true) ∧
        ∀ x : ℕ, (Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU = Part.some (g x) := by
  rw [Computable, _root_.Partrec.nat_iff, partrec_iff_exists_primrec₂_kleeneNormalForm]
  refine ⟨fun ⟨r, hr, he⟩ ↦ ⟨r, hr, fun x ↦ ?_, fun x ↦ (he x).symm⟩,
    fun ⟨r, hr, _, he⟩ ↦ ⟨r, hr, fun x ↦ (he x).symm⟩⟩
  have hmem : g x ∈ (Nat.rfind fun w ↦ Part.some (r x w)).map kleeneU := by
    rw [← he x]
    exact Part.mem_some (g x)
  obtain ⟨w, hw, -⟩ := (Part.mem_map_iff kleeneU).1 hmem
  exact ⟨w, (mem_rfind_some_bool.1 hw).1⟩

/-- **Kleene's Normal Form Theorem for total computable functions (`PrimrecRel` `Nat.find` form)**:
`g : ℕ → ℕ` is computable if and only if there exist a decidable binary primitive recursive
relation `R : ℕ → ℕ → Prop` and a witness family `h : ∀ x, ∃ w, R x w` such that
`g x = kleeneU (Nat.find (h x))` for all `x : ℕ`. -/
theorem computable_iff_exists_primrecRel_kleeneU_find {g : ℕ → ℕ} :
    Computable g ↔
      ∃ (R : ℕ → ℕ → Prop) (inst : DecidableRel R) (h : ∀ x : ℕ, ∃ w : ℕ, R x w),
        PrimrecRel R ∧ ∀ x : ℕ, g x = kleeneU (@Nat.find (R x) (inst x) (h x)) := by
  refine ⟨fun hg ↦ ?_, fun ⟨R, inst, hex, hR, hgR⟩ ↦ ?_⟩
  · obtain ⟨e, hex, he⟩ := computable_iff_exists_index_kleeneU_find.1 hg
    exact ⟨KleeneT e, inferInstance, hex, _root_.Primrec.nat_kleeneT_apply e, he⟩
  · let _ := inst
    have hfind : Computable fun x ↦ @Nat.find (R x) (inst x) (hex x) :=
      Computable.find hR.computablePred hex
    exact (_root_.Primrec.nat_kleeneU.to_comp.comp hfind).of_eq fun x ↦ (hgR x).symm

end Nat

/-! ### Primitive recursive existential projection characterization of `REPred` -/

/-- A predicate `P : α → Prop` on any primitive-recursively encoded carrier `[Primcodable α]` is
computably enumerable (`REPred P`) if and only if it is the existential `ℕ`-projection of a
decidable binary primitive recursive relation `R : α → ℕ → Prop`. -/
theorem rePred_iff_exists_primrecRel {α : Type*} [Primcodable α] {P : α → Prop} :
    REPred P ↔ ∃ R : α → ℕ → Prop, PrimrecRel R ∧ ∀ a, P a ↔ ∃ w : ℕ, R a w := by
  refine ⟨fun hP ↦ ?_, fun ⟨R, hR, hRP⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hP
    let e := Encodable.encode c
    refine ⟨fun a w ↦ Nat.KleeneT e (Encodable.encode a) w,
      (Primrec.nat_kleeneT_apply e).comp (Primrec.encode.comp Primrec.fst) Primrec.snd,
      fun a ↦ ?_⟩
    rw [← Nat.dom_eval_ofNat_iff_exists_kleeneT, Denumerable.ofNat_encode]
    have hdom := congrArg Part.Dom (congrFun hc (Encodable.encode a))
    simpa [Encodable.encodek, Part.assert] using hdom.symm
  · exact (ComputablePred.rePred_exists hR.computablePred).of_eq fun a ↦ (hRP a).symm

/-- Boolean variant of the primitive recursive projection characterization: `REPred P` holds on
`[Primcodable α]` if and only if there exists a binary primitive recursive Boolean matrix
`r : α → ℕ → Bool` such that `P a ↔ ∃ w : ℕ, r a w = true` for all `a : α`. -/
theorem rePred_iff_exists_primrec₂_bool {α : Type*} [Primcodable α] {P : α → Prop} :
    REPred P ↔ ∃ r : α → ℕ → Bool, Primrec₂ r ∧ ∀ a, P a ↔ ∃ w : ℕ, r a w = true := by
  rw [rePred_iff_exists_primrecRel]
  refine ⟨fun ⟨R, hR, hRP⟩ ↦ ?_, fun ⟨r, hr, hrP⟩ ↦ ?_⟩
  · classical
    exact ⟨fun a w ↦ decide (R a w), hR.decide, fun a ↦ by simpa using hRP a⟩
  · exact ⟨fun a w ↦ r a w = true,
      (Primrec.eq.comp hr (Primrec.const true)).primrecRel, hrP⟩

/-! ### Eventual growth domination and Ackermann diagonal separations -/

namespace Nat

/-- A unary function `F : ℕ → ℕ` *eventually strictly dominates* every unary primitive recursive
function if for each `g : ℕ → ℕ` with `Primrec g`, there exists a threshold `N : ℕ` such that
`g n < F n` for all `n ≥ N`. -/
def EventuallyDominatesPrimrec (F : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, _root_.Primrec g → ∃ N : ℕ, ∀ n ≥ N, g n < F n

/-- Unfolding characterization of `Nat.EventuallyDominatesPrimrec`. -/
@[simp, grind =]
theorem eventuallyDominatesPrimrec_iff {F : ℕ → ℕ} :
    EventuallyDominatesPrimrec F ↔
      ∀ g : ℕ → ℕ, _root_.Primrec g → ∃ N : ℕ, ∀ n ≥ N, g n < F n :=
  Iff.rfl

/-- Any function `F : ℕ → ℕ` that eventually strictly dominates every unary primitive recursive
function is not primitive recursive. -/
theorem EventuallyDominatesPrimrec.not_primrec {F : ℕ → ℕ}
    (hF : EventuallyDominatesPrimrec F) : ¬ _root_.Primrec F := by
  intro hprim
  obtain ⟨N, hN⟩ := hF F hprim
  exact (lt_irrefl (F N)) (hN N le_rfl)

/-- No unary primitive recursive function eventually strictly dominates all unary primitive
recursive functions. -/
theorem not_eventuallyDominatesPrimrec_of_primrec {F : ℕ → ℕ} (hF : _root_.Primrec F) :
    ¬ EventuallyDominatesPrimrec F :=
  fun h ↦ h.not_primrec hF

/-- Argument shifting `n ↦ F (n + k)` preserves eventual strict domination over all unary
primitive recursive functions for every `k : ℕ`. -/
theorem EventuallyDominatesPrimrec.comp_add_right {F : ℕ → ℕ}
    (hF : EventuallyDominatesPrimrec F) (k : ℕ) :
    EventuallyDominatesPrimrec (fun n ↦ F (n + k)) := by
  intro g hg
  have hg₁ : _root_.Primrec fun m ↦ g (m - k) :=
    hg.comp (_root_.Primrec.nat_sub.comp _root_.Primrec.id (_root_.Primrec.const k))
  obtain ⟨N₁, hN₁⟩ := hF _ hg₁
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hlt := hN₁ (n + k) (Nat.le_add_right_of_le hn)
  simpa [Nat.add_sub_cancel] using hlt

/-- Value truncation `n ↦ F n - k` under natural subtraction preserves eventual strict domination
over all unary primitive recursive functions for every `k : ℕ`. -/
theorem EventuallyDominatesPrimrec.sub_const {F : ℕ → ℕ}
    (hF : EventuallyDominatesPrimrec F) (k : ℕ) :
    EventuallyDominatesPrimrec (fun n ↦ F n - k) := by
  intro g hg
  have hg₂ : _root_.Primrec fun n ↦ g n + k :=
    _root_.Primrec.nat_add.comp hg (_root_.Primrec.const k)
  obtain ⟨N₂, hN₂⟩ := hF _ hg₂
  refine ⟨N₂, fun n hn ↦ ?_⟩
  have hlt : g n + k < F n := hN₂ n hn
  lia

/-- If `F` eventually strictly dominates all unary primitive recursive functions, then for every
`k : ℕ`, the shifted function `n ↦ F (n + k)` is not primitive recursive. -/
theorem EventuallyDominatesPrimrec.not_primrec_add_right {F : ℕ → ℕ}
    (hF : EventuallyDominatesPrimrec F) (k : ℕ) :
    ¬ _root_.Primrec (fun n ↦ F (n + k)) :=
  (hF.comp_add_right k).not_primrec

/-- If `F` eventually strictly dominates all unary primitive recursive functions, then for every
`k : ℕ`, the truncated function `n ↦ F n - k` is not primitive recursive. -/
theorem EventuallyDominatesPrimrec.not_primrec_sub_const {F : ℕ → ℕ}
    (hF : EventuallyDominatesPrimrec F) (k : ℕ) :
    ¬ _root_.Primrec (fun n ↦ F n - k) :=
  (hF.sub_const k).not_primrec

/-- The diagonal Ackermann--Péter function `n ↦ ack n n` is total computable. -/
theorem computable_ack_diag : Computable (fun n ↦ ack n n) :=
  computable₂_ack.comp Computable.id Computable.id

/-- The diagonal Ackermann--Péter function `n ↦ ack n n` eventually strictly dominates every unary
primitive recursive function. -/
theorem eventuallyDominatesPrimrec_ack_diag :
    EventuallyDominatesPrimrec (fun n ↦ ack n n) := by
  intro g hg
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec (_root_.Primrec.nat_iff.1 hg)
  exact ⟨m, fun n hn ↦ (hm n).trans_le (ack_mono_left n hn)⟩

/-- For every `k : ℕ`, the argument-shifted diagonal Ackermann--Péter function
`n ↦ ack (n + k) (n + k)` is total computable. -/
theorem computable_ack_diag_shift (k : ℕ) :
    Computable (fun n ↦ ack (n + k) (n + k)) := by
  have hshift : Computable fun n ↦ n + k :=
    (_root_.Primrec.nat_add.comp _root_.Primrec.id (_root_.Primrec.const k)).to_comp
  exact computable₂_ack.comp hshift hshift

/-- For every `k : ℕ`, the argument-shifted diagonal Ackermann--Péter function
`n ↦ ack (n + k) (n + k)` is not primitive recursive. -/
theorem not_primrec_ack_diag_shift (k : ℕ) :
    ¬ _root_.Primrec (fun n ↦ ack (n + k) (n + k)) :=
  eventuallyDominatesPrimrec_ack_diag.not_primrec_add_right k

/-- For every `k : ℕ`, the value-truncated diagonal Ackermann--Péter function
`n ↦ ack n n - k` is total computable. -/
theorem computable_ack_diag_sub (k : ℕ) :
    Computable (fun n ↦ ack n n - k) :=
  _root_.Primrec.nat_sub.to_comp.comp computable_ack_diag (Computable.const k)

/-- For every `k : ℕ`, the value-truncated diagonal Ackermann--Péter function
`n ↦ ack n n - k` is not primitive recursive. -/
theorem not_primrec_ack_diag_sub (k : ℕ) :
    ¬ _root_.Primrec (fun n ↦ ack n n - k) :=
  eventuallyDominatesPrimrec_ack_diag.not_primrec_sub_const k

/-- Non-vacuity witness: there exists a total computable function `F : ℕ → ℕ` satisfying
`Nat.EventuallyDominatesPrimrec F`. -/
theorem exists_eventuallyDominatesPrimrec :
    ∃ F : ℕ → ℕ, Computable F ∧ EventuallyDominatesPrimrec F :=
  ⟨fun n ↦ ack n n, computable_ack_diag, eventuallyDominatesPrimrec_ack_diag⟩

/-- Non-tautology witness: there exists a primitive recursive function `F : ℕ → ℕ` failing
`Nat.EventuallyDominatesPrimrec F` (for instance `Nat.succ` is not dominated by `id`). -/
theorem exists_not_eventuallyDominatesPrimrec :
    ∃ F : ℕ → ℕ, _root_.Primrec F ∧ ¬ EventuallyDominatesPrimrec F :=
  ⟨id, _root_.Primrec.id, not_eventuallyDominatesPrimrec_of_primrec _root_.Primrec.id⟩

end Nat
