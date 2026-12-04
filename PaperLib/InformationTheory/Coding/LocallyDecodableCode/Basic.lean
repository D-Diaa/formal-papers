module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locally Decodable and Relaxed Locally Decodable Codes

This module develops $q$-query locally decodable codes (LDCs), non-adaptive local decoders, weak
and strong relaxed locally decodable codes (RLDCs), the Katz--Trevisan adaptive-to-non-adaptive
reduction for binary $2$-query decoders, unique-decoding radius equivalences, distance lower
bounds, and full instantiation on the binary Hadamard code.

## Main definitions

* `PaperLib.relHammingDist`: normalized relative Hamming distance on finite coordinate domains.
* `PaperLib.LocalDecoder`, `PaperLib.NonAdaptiveLocalDecoder`, `PaperLib.TwoQueryDecoder`,
  `PaperLib.NonAdaptiveTwoQueryDecoder`: $q$-query and explicit $2$-query adaptive and
  non-adaptive randomized local decoders as probability-mass trees.
* `PaperLib.HasDecodersLDC`, `PaperLib.IsLDC`, `PaperLib.IsNonAdaptiveLDC`,
  `PaperLib.IsNonAdaptiveTwoQueryLDC`: locally decodable code predicates.
* `PaperLib.IsWeakRLDC`, `PaperLib.IsStrongRLDC`, `PaperLib.IsWeakRLDCWithUnique`: weak, strong,
  and unique-ball relaxed locally decodable code predicates.
* `PaperLib.hadamardCode`: the binary Hadamard code.

## Main results

* `PaperLib.TwoQueryDecoder.toReal_evalPMF_toNonAdaptive`,
  `PaperLib.IsLDC.isNonAdaptiveTwoQueryLDC_half_add_div_two`: the Katz--Trevisan binary
  $2$-query adaptive-to-non-adaptive reduction
  $\Pr[D'(y) = b] = \frac{1}{2}\Pr[D(y) = b] + \frac{1}{4}$.
* `PaperLib.isWeakRLDCWithUnique_iff_of_two_mul_lt_minDist`: equivalence between weak RLDCs and
  unique-ball weak RLDCs when the relative minimum distance exceeds $2\delta$.
* `PaperLib.IsLDC.two_mul_natFloor_lt_hammingDist`, `PaperLib.IsLDC.two_mul_lt_relHammingDist`:
  minimum-distance lower bounds for binary LDCs.
* `PaperLib.isLDC_hadamardCode`, `PaperLib.isWeakRLDC_hadamardCode`,
  `PaperLib.isStrongRLDC_hadamardCode`, `PaperLib.isWeakRLDCWithUnique_hadamardCode`:
  binary Hadamard code instantiation at $q = 2$, $\alpha = 1 - 2\delta$, $\rho = 1$.

## References

* J. Katz and L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*, STOC 2000, pp. 80--86.
* E. Ben-Sasson, O. Goldreich, P. Harsha, M. Sudan, and S. Vadhan, *Robust PCPs of proximity,
  shorter PCPs, and applications to coding*, SIAM J. Comput. 36 (2006), no. 4, 889--974.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib

/-! ### Relative Hamming distance -/

section RelHammingDist

variable {κ A : Type*} [Fintype κ] [DecidableEq A]

/-- The **relative Hamming distance** between two words `x y : κ → A` on a finite coordinate
domain `κ`, defined as `(hammingDist x y : ℝ) / (Fintype.card κ : ℝ)`. -/
noncomputable def relHammingDist (x y : κ → A) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card κ : ℝ)

/-- Unfolding formula for `PaperLib.relHammingDist`. -/
theorem relHammingDist_def (x y : κ → A) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card κ : ℝ) :=
  by rfl

/-- The relative Hamming distance from a word to itself is `0`. -/
@[simp]
theorem relHammingDist_self (x : κ → A) : relHammingDist x x = 0 := by simp [relHammingDist]

/-- Relative Hamming distance is nonnegative. -/
theorem relHammingDist_nonneg (x y : κ → A) : 0 ≤ relHammingDist x y := by
  unfold relHammingDist; positivity

/-- Relative Hamming distance is symmetric. -/
theorem relHammingDist_comm (x y : κ → A) : relHammingDist x y = relHammingDist y x := by
  simp only [relHammingDist, hammingDist_comm]

/-- Relative Hamming distance is at most `1`. -/
theorem relHammingDist_le_one (x y : κ → A) : relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · simp [h0]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (hammingDist_le_card_fintype (x := x) (y := y)))
      (Nat.cast_nonneg _)

/-- Relative Hamming distance satisfies the triangle inequality. -/
theorem relHammingDist_triangle (x y z : κ → A) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  unfold relHammingDist
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle x y z)
    (Nat.cast_nonneg _)

/-- On a nonempty finite coordinate type, `relHammingDist x y = 0` iff `x = y`. -/
theorem relHammingDist_eq_zero_iff (hκ : 0 < Fintype.card κ) {x y : κ → A} :
    relHammingDist x y = 0 ↔ x = y := by
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hκ
  simp [relHammingDist, hpos.ne']

/-- On a nonempty finite coordinate type, `0 < relHammingDist x y` iff `x ≠ y`. -/
theorem relHammingDist_pos_iff (hκ : 0 < Fintype.card κ) {x y : κ → A} :
    0 < relHammingDist x y ↔ x ≠ y := by
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hκ
  simp [relHammingDist, hpos]

/-- Characterization of `relHammingDist x y ≤ δ` on nonempty finite coordinate domains. -/
theorem relHammingDist_le_iff_hammingDist_le (hκ : 0 < Fintype.card κ) {x y : κ → A} {δ : ℝ} :
    relHammingDist x y ≤ δ ↔ (hammingDist x y : ℝ) ≤ δ * (Fintype.card κ : ℝ) :=
  div_le_iff₀ (Nat.cast_pos.mpr hκ)

/-- Characterization of `δ ≤ relHammingDist x y` on nonempty finite coordinate domains. -/
theorem le_relHammingDist_iff_le_hammingDist (hκ : 0 < Fintype.card κ) {x y : κ → A} {δ : ℝ} :
    δ ≤ relHammingDist x y ↔ δ * (Fintype.card κ : ℝ) ≤ (hammingDist x y : ℝ) :=
  le_div_iff₀ (Nat.cast_pos.mpr hκ)

/-- Characterization of `δ < relHammingDist x y` on nonempty finite coordinate domains. -/
theorem lt_relHammingDist_iff_lt_hammingDist (hκ : 0 < Fintype.card κ) {x y : κ → A} {δ : ℝ} :
    δ < relHammingDist x y ↔ δ * (Fintype.card κ : ℝ) < (hammingDist x y : ℝ) :=
  lt_div_iff₀ (Nat.cast_pos.mpr hκ)

/-- Relabelling coordinates along an equivalence preserves `relHammingDist`. -/
theorem relHammingDist_comp {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) (x y : κ → A) :
    relHammingDist (x ∘ e) (y ∘ e) = relHammingDist x y := by
  have hcomp : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
    simp only [hammingDist]
    exact Finset.card_bij (fun k _ ↦ e k)
      (fun k hk ↦ by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hk)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩)
  simp only [relHammingDist, hcomp, Fintype.card_congr e]

end RelHammingDist

/-! ### General `q`-query adaptive and non-adaptive randomized local decoders -/

section LocalDecoderSection

/-- A `q`-query adaptive randomized local decoder querying coordinates of `κ`, observing
alphabet symbols in `A`, and producing an output in `Γ`. At each step, `o : Option κ` is
sampled (`none` denotes an unused dummy query), and execution may stop early via `done`. -/
inductive LocalDecoder (κ A Γ : Type*) : ℕ → Type _ where
  /-- Terminate immediately with output distribution `out`. -/
  | done {q : ℕ} (out : PMF Γ) : LocalDecoder κ A Γ q
  /-- Sample a query `o : Option κ` from `queryDist` and continue adaptively. -/
  | step {q : ℕ} (queryDist : PMF (Option κ))
      (next : Option κ → A → LocalDecoder κ A Γ q) : LocalDecoder κ A Γ (q + 1)

namespace LocalDecoder

/-- Evaluate a `LocalDecoder` on an oracle word `y : κ → A`. -/
noncomputable def evalPMF {κ A Γ : Type*} [Inhabited A] :
    {q : ℕ} → LocalDecoder κ A Γ q → (κ → A) → PMF Γ
  | _, .done out, _ => out
  | _, .step qd next, y => qd.bind fun o ↦ (next o (o.elim default y)).evalPMF y

/-- Evaluation of a `done` decoder returns its output distribution directly. -/
@[simp]
theorem evalPMF_done {κ A Γ : Type*} [Inhabited A] {q : ℕ} (out : PMF Γ) (y : κ → A) :
    (LocalDecoder.done (κ := κ) (A := A) (q := q) out).evalPMF y = out :=
  by rfl

/-- Evaluation of a `step` decoder binds `queryDist` with the continuation evaluated on `y`. -/
@[simp]
theorem evalPMF_step {κ A Γ : Type*} [Inhabited A] {q : ℕ} (qd : PMF (Option κ))
    (next : Option κ → A → LocalDecoder κ A Γ q) (y : κ → A) :
    (LocalDecoder.step qd next).evalPMF y =
      qd.bind fun o ↦ (next o (o.elim default y)).evalPMF y :=
  by rfl

/-- Embed a `q`-query local decoder into any query budget `q' ≥ q`. -/
noncomputable def castLe {κ A Γ : Type*} :
    {q q' : ℕ} → LocalDecoder κ A Γ q → q ≤ q' → LocalDecoder κ A Γ q'
  | _, _, .done out, _ => .done out
  | _, 0, .step _ _, h => absurd h (Nat.not_succ_le_zero _)
  | _, _ + 1, .step qd next, h =>
    .step qd fun o a ↦ (next o a).castLe (Nat.le_of_succ_le_succ h)

/-- Increasing the query budget via `castLe` preserves the output distribution. -/
@[simp]
theorem evalPMF_castLe {κ A Γ : Type*} [Inhabited A] {q q' : ℕ}
    (d : LocalDecoder κ A Γ q) (h : q ≤ q') (y : κ → A) :
    (d.castLe h).evalPMF y = d.evalPMF y := by
  induction d generalizing q' with
  | done out => cases q' <;> rfl
  | step qd next ih =>
    cases q' with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ q' =>
      simp only [castLe, evalPMF_step]
      exact congrArg qd.bind (funext fun o ↦ ih o (o.elim default y) (Nat.le_of_succ_le_succ h))

/-- Post-compose the output distribution of a `LocalDecoder` along `f : Γ → Γ'`. -/
noncomputable def map {κ A Γ Γ' : Type*} (f : Γ → Γ') :
    {q : ℕ} → LocalDecoder κ A Γ q → LocalDecoder κ A Γ' q
  | _, .done out => .done (out.map f)
  | _, .step qd next => .step qd fun o a ↦ (next o a).map f

/-- Post-composing a `LocalDecoder` along `f` maps its evaluated `PMF` by `PMF.map f`. -/
@[simp]
theorem evalPMF_map {κ A Γ Γ' : Type*} [Inhabited A] (f : Γ → Γ') {q : ℕ}
    (d : LocalDecoder κ A Γ q) (y : κ → A) :
    (d.map f).evalPMF y = (d.evalPMF y).map f := by
  induction d with
  | done out => rfl
  | step qd next ih =>
    simp only [map, evalPMF_step, PMF.map_bind]
    exact congrArg qd.bind (funext fun o ↦ ih o (o.elim default y))

end LocalDecoder

/-- A non-adaptive `q`-query randomized decoder sampling a joint query tuple
`qs : Fin q → Option κ` from `queryDist` independently of oracle answers. -/
structure NonAdaptiveLocalDecoder (κ A Γ : Type*) (q : ℕ) where
  /-- Joint distribution over `q` query positions in `Option κ`. -/
  queryDist : PMF (Fin q → Option κ)
  /-- Output distribution given the query tuple and observed oracle answers. -/
  outputDist : (Fin q → Option κ) → (Fin q → A) → PMF Γ

namespace NonAdaptiveLocalDecoder

/-- Evaluate a `NonAdaptiveLocalDecoder` on an oracle word `y : κ → A`. -/
noncomputable def evalPMF {κ A Γ : Type*} {q : ℕ} [Inhabited A]
    (d : NonAdaptiveLocalDecoder κ A Γ q) (y : κ → A) : PMF Γ :=
  d.queryDist.bind fun qs ↦ d.outputDist qs (fun j ↦ (qs j).elim default y)

/-- Unfolding formula for `NonAdaptiveLocalDecoder.evalPMF`. -/
theorem evalPMF_def {κ A Γ : Type*} {q : ℕ} [Inhabited A]
    (d : NonAdaptiveLocalDecoder κ A Γ q) (y : κ → A) :
    d.evalPMF y =
      d.queryDist.bind fun qs ↦ d.outputDist qs (fun j ↦ (qs j).elim default y) :=
  by rfl

private noncomputable def headEquivTail (κ : Type*) (m : ℕ) :
    (Fin (m + 1) → Option κ) ≃ Option κ × (Fin m → Option κ) where
  toFun qs := (qs 0, Fin.tail qs)
  invFun p := Fin.cons (α := fun _ ↦ Option κ) p.1 p.2
  left_inv qs := Fin.cons_self_tail qs
  right_inv p := by
    ext
    · rfl
    · simp

/-- Marginal probability of the first query coordinate under `P : PMF (Fin (m + 1) → Option κ)`. -/
theorem map_zero_apply {κ : Type*} {m : ℕ} (P : PMF (Fin (m + 1) → Option κ))
    (q₀ : Option κ) :
    P.map (fun qs ↦ qs 0) q₀ =
      ∑' t : Fin m → Option κ, P (Fin.cons (α := fun _ ↦ Option κ) q₀ t) := by
  rw [PMF.map_apply, ← (headEquivTail κ m).symm.tsum_eq, tsum_prod']
  refine (tsum_eq_single q₀ ?_).trans (tsum_congr fun t ↦ ?_)
  · intro q₀' hq₀'
    refine tsum_eq_zero_iff.mpr fun t ↦ ?_
    split_ifs with h
    · exact absurd h.symm hq₀'
    · rfl
  · split_ifs with h
    · rfl
    · exact absurd rfl h

/-- Condition a non-adaptive `(m + 1)`-query decoder on its first query `q₀` and observed answer
`a₀`, yielding a non-adaptive `m`-query decoder. -/
noncomputable def tail {κ A Γ : Type*} {m : ℕ}
    (d : NonAdaptiveLocalDecoder κ A Γ (m + 1)) (q₀ : Option κ) (a₀ : A) :
    NonAdaptiveLocalDecoder κ A Γ m where
  queryDist :=
    if h0 : d.queryDist.map (fun qs ↦ qs 0) q₀ = 0 then
      PMF.pure (fun _ ↦ none)
    else
      PMF.normalize (fun t ↦ d.queryDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t))
        (by rwa [← map_zero_apply])
        (by
          rw [← map_zero_apply]
          exact (d.queryDist.map (fun qs ↦ qs 0)).apply_ne_top q₀)
  outputDist t ans :=
    d.outputDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t) (Fin.cons (α := fun _ ↦ A) a₀ ans)

private lemma mul_tail_queryDist_apply {κ A Γ : Type*} {m : ℕ}
    (d : NonAdaptiveLocalDecoder κ A Γ (m + 1)) (q₀ : Option κ) (a₀ : A)
    (t : Fin m → Option κ) :
    d.queryDist.map (fun qs ↦ qs 0) q₀ * (d.tail q₀ a₀).queryDist t =
      d.queryDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t) := by
  by_cases h0 : d.queryDist.map (fun qs ↦ qs 0) q₀ = 0
  · have hle : d.queryDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t) ≤
        ∑' t', d.queryDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t') :=
      le_tsum (f := fun t' ↦ d.queryDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t')) t
    rw [← map_zero_apply, h0, nonpos_iff_eq_zero] at hle
    simp [tail, h0, hle]
  · simp only [tail, dite_eq_right h0, PMF.normalize_apply]
    rw [← map_zero_apply, mul_left_comm, ENNReal.mul_inv_cancel, mul_one]
    · exact h0
    · exact (d.queryDist.map (fun qs ↦ qs 0)).apply_ne_top q₀

/-- Convert a non-adaptive `q`-query decoder into an adaptive `LocalDecoder κ A Γ q` with
identical output distribution on every word `y : κ → A`. -/
noncomputable def toLocalDecoder {κ A Γ : Type*} :
    {q : ℕ} → NonAdaptiveLocalDecoder κ A Γ q → LocalDecoder κ A Γ q
  | 0, d => .done (d.queryDist.bind fun qs ↦ d.outputDist qs Fin.elim0)
  | _ + 1, d => .step (d.queryDist.map (fun qs ↦ qs 0)) fun q₀ a₀ ↦ (d.tail q₀ a₀).toLocalDecoder

/-- `NonAdaptiveLocalDecoder.toLocalDecoder` preserves the evaluated output `PMF`. -/
@[simp]
theorem evalPMF_toLocalDecoder {κ A Γ : Type*} {q : ℕ} [Inhabited A]
    (d : NonAdaptiveLocalDecoder κ A Γ q) (y : κ → A) :
    d.toLocalDecoder.evalPMF y = d.evalPMF y := by
  induction q with
  | zero =>
    simp only [toLocalDecoder, LocalDecoder.evalPMF_done, evalPMF]
    refine congrArg d.queryDist.bind (funext fun qs ↦ ?_)
    exact congrArg (d.outputDist qs) (funext fun j ↦ j.elim0)
  | succ m ih =>
    ext b
    simp only [toLocalDecoder, LocalDecoder.evalPMF_step, PMF.bind_apply]
    have hih (q₀ : Option κ) :
        ((d.tail q₀ (q₀.elim default y)).toLocalDecoder.evalPMF y) b =
          ∑' t : Fin m → Option κ, (d.tail q₀ (q₀.elim default y)).queryDist t *
            d.outputDist (Fin.cons (α := fun _ ↦ Option κ) q₀ t)
              (fun j ↦ (Fin.cons (α := fun _ ↦ Option κ) q₀ t j).elim default y) b := by
      rw [ih, evalPMF, PMF.bind_apply]
      refine tsum_congr fun t ↦ ?_
      have hans :
          Fin.cons (α := fun _ ↦ A) (q₀.elim default y) (fun j ↦ (t j).elim default y) =
            fun j ↦ (Fin.cons (α := fun _ ↦ Option κ) q₀ t j).elim default y :=
        funext fun j ↦ Fin.cases (by simp) (by simp) j
      simp only [tail, hans]
    simp_rw [hih, ← ENNReal.tsum_mul_left, ← mul_assoc, mul_tail_queryDist_apply]
    rw [← (tsum_prod' (f := fun p : Option κ × (Fin m → Option κ) ↦
      d.queryDist (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2) *
        d.outputDist (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2)
          (fun j ↦ (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2 j).elim default y) b)),
      evalPMF, PMF.bind_apply]
    have hsum :
        (∑' p : Option κ × (Fin m → Option κ),
            d.queryDist (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2) *
              d.outputDist (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2)
                (fun j ↦ (Fin.cons (α := fun _ ↦ Option κ) p.1 p.2 j).elim default y) b) =
          ∑' a : Fin (m + 1) → Option κ,
            d.queryDist a * d.outputDist a (fun j ↦ (a j).elim default y) b :=
      (headEquivTail κ m).symm.tsum_eq
        (fun a ↦ d.queryDist a * d.outputDist a (fun j ↦ (a j).elim default y) b)
    exact hsum

end NonAdaptiveLocalDecoder

end LocalDecoderSection

/-! ### Explicit `2`-query decoders and the Katz--Trevisan reduction -/

section TwoQuery

/-- An explicit `2`-query adaptive randomized local decoder, parameterized by a first-query
distribution, an adaptive second-query distribution, and an output distribution. -/
structure TwoQueryDecoder (κ A Γ : Type*) where
  /-- Distribution of the first query in `Option κ`. -/
  firstDist : PMF (Option κ)
  /-- Adaptive distribution of the second query given the first query and answer. -/
  secondDist : Option κ → A → PMF (Option κ)
  /-- Distribution of the output given both queries and both oracle answers. -/
  outputDist : Option κ → A → Option κ → A → PMF Γ

namespace TwoQueryDecoder

/-- Evaluate a `TwoQueryDecoder` on an oracle word `y : κ → A`. -/
noncomputable def evalPMF {κ A Γ : Type*} [Inhabited A]
    (d : TwoQueryDecoder κ A Γ) (y : κ → A) : PMF Γ :=
  d.firstDist.bind fun q₁ ↦
    let a₁ := q₁.elim default y
    (d.secondDist q₁ a₁).bind fun q₂ ↦
      let a₂ := q₂.elim default y
      d.outputDist q₁ a₁ q₂ a₂

/-- Unfolding formula for `TwoQueryDecoder.evalPMF`. -/
theorem evalPMF_def {κ A Γ : Type*} [Inhabited A]
    (d : TwoQueryDecoder κ A Γ) (y : κ → A) :
    d.evalPMF y =
      d.firstDist.bind fun q₁ ↦
        (d.secondDist q₁ (q₁.elim default y)).bind fun q₂ ↦
          d.outputDist q₁ (q₁.elim default y) q₂ (q₂.elim default y) :=
  by rfl

/-- Convert a `TwoQueryDecoder` into a `LocalDecoder κ A Γ 2`. -/
noncomputable def toLocalDecoder {κ A Γ : Type*}
    (d : TwoQueryDecoder κ A Γ) : LocalDecoder κ A Γ 2 :=
  .step d.firstDist fun q₁ a₁ ↦
    .step (d.secondDist q₁ a₁) fun q₂ a₂ ↦
      .done (d.outputDist q₁ a₁ q₂ a₂)

/-- `TwoQueryDecoder.toLocalDecoder` preserves the evaluated output `PMF`. -/
@[simp]
theorem evalPMF_toLocalDecoder {κ A Γ : Type*} [Inhabited A]
    (d : TwoQueryDecoder κ A Γ) (y : κ → A) :
    d.toLocalDecoder.evalPMF y = d.evalPMF y :=
  by rfl

end TwoQueryDecoder

/-- Convert an arbitrary `2`-query `LocalDecoder κ A Γ 2` (including trees that terminate early via
`done`) into a `TwoQueryDecoder κ A Γ` with identical output distribution. -/
noncomputable def LocalDecoder.toTwoQuery {κ A Γ : Type*} :
    LocalDecoder κ A Γ 2 → TwoQueryDecoder κ A Γ
  | .done out =>
    { firstDist := PMF.pure none
      secondDist := fun _ _ ↦ PMF.pure none
      outputDist := fun _ _ _ _ ↦ out }
  | .step qd₁ next₁ =>
    { firstDist := qd₁
      secondDist := fun q₁ a₁ ↦
        match next₁ q₁ a₁ with
        | .done _ => PMF.pure none
        | .step qd₂ _ => qd₂
      outputDist := fun q₁ a₁ q₂ a₂ ↦
        match next₁ q₁ a₁ with
        | .done out => out
        | .step _ next₂ =>
          match next₂ q₂ a₂ with
          | .done out => out }

/-- `LocalDecoder.toTwoQuery` preserves the evaluated output `PMF` on every word `y : κ → A`. -/
@[simp]
theorem LocalDecoder.evalPMF_toTwoQuery {κ A Γ : Type*} [Inhabited A]
    (d : LocalDecoder κ A Γ 2) (y : κ → A) :
    d.toTwoQuery.evalPMF y = d.evalPMF y := by
  cases d with
  | done out =>
    simp [LocalDecoder.toTwoQuery, TwoQueryDecoder.evalPMF]
  | step qd₁ next₁ =>
    simp only [LocalDecoder.toTwoQuery, TwoQueryDecoder.evalPMF, LocalDecoder.evalPMF_step]
    refine congrArg qd₁.bind (funext fun q₁ ↦ ?_)
    cases hnext : next₁ q₁ (q₁.elim default y) with
    | done out => simp
    | step qd₂ next₂ =>
      simp only [LocalDecoder.evalPMF_step]
      refine congrArg qd₂.bind (funext fun q₂ ↦ ?_)
      cases hzero : next₂ q₂ (q₂.elim default y) with
      | done out => rfl

/-- An explicit `2`-query non-adaptive randomized local decoder, sampling a pair of query
coordinates from `pairDist` independently of oracle answers. -/
structure NonAdaptiveTwoQueryDecoder (κ A Γ : Type*) where
  /-- Joint distribution over the pair of queries `(q₁, q₂)`. -/
  pairDist : PMF (Option κ × Option κ)
  /-- Output distribution given both query positions and both observed answers. -/
  outputDist : Option κ → Option κ → A → A → PMF Γ

namespace NonAdaptiveTwoQueryDecoder

/-- Evaluate a `NonAdaptiveTwoQueryDecoder` on an oracle word `y : κ → A`. -/
noncomputable def evalPMF {κ A Γ : Type*} [Inhabited A]
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) (y : κ → A) : PMF Γ :=
  d.pairDist.bind fun p ↦ d.outputDist p.1 p.2 (p.1.elim default y) (p.2.elim default y)

/-- Unfolding formula for `NonAdaptiveTwoQueryDecoder.evalPMF`. -/
theorem evalPMF_def {κ A Γ : Type*} [Inhabited A]
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) (y : κ → A) :
    d.evalPMF y =
      d.pairDist.bind fun p ↦ d.outputDist p.1 p.2 (p.1.elim default y) (p.2.elim default y) :=
  by rfl

private lemma pmf_map_fst_apply {α β : Type*} (p : PMF (α × β)) (a : α) :
    (p.map Prod.fst) a = ∑' b : β, p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod']
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [Ne.symm hx]

/-- Convert a `NonAdaptiveTwoQueryDecoder` into an adaptive `TwoQueryDecoder` with identical
output distribution. -/
noncomputable def toTwoQueryDecoder {κ A Γ : Type*}
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) : TwoQueryDecoder κ A Γ where
  firstDist := d.pairDist.map Prod.fst
  secondDist q₁ _ :=
    if h0 : d.pairDist.map Prod.fst q₁ = 0 then
      PMF.pure none
    else
      PMF.normalize (fun q₂ ↦ d.pairDist (q₁, q₂))
        (by rwa [← pmf_map_fst_apply d.pairDist q₁])
        (by
          rw [← pmf_map_fst_apply d.pairDist q₁]
          exact (d.pairDist.map Prod.fst).apply_ne_top q₁)
  outputDist q₁ a₁ q₂ a₂ := d.outputDist q₁ q₂ a₁ a₂

/-- `NonAdaptiveTwoQueryDecoder.toTwoQueryDecoder` preserves the evaluated output `PMF`. -/
@[simp]
theorem evalPMF_toTwoQueryDecoder {κ A Γ : Type*} [Inhabited A]
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) (y : κ → A) :
    d.toTwoQueryDecoder.evalPMF y = d.evalPMF y := by
  ext b
  simp only [toTwoQueryDecoder, TwoQueryDecoder.evalPMF, evalPMF, PMF.bind_apply,
    ← ENNReal.tsum_mul_left, ← mul_assoc]
  have hrow (q₁ q₂ : Option κ) :
      d.pairDist.map Prod.fst q₁ * (d.toTwoQueryDecoder.secondDist q₁ (q₁.elim default y) q₂) =
        d.pairDist (q₁, q₂) := by
    dsimp only [toTwoQueryDecoder]
    by_cases h0 : d.pairDist.map Prod.fst q₁ = 0
    · have hle : d.pairDist (q₁, q₂) ≤ ∑' q₂', d.pairDist (q₁, q₂') :=
        le_tsum (f := fun q₂' ↦ d.pairDist (q₁, q₂')) q₂
      rw [← pmf_map_fst_apply d.pairDist q₁, h0, nonpos_iff_eq_zero] at hle
      simp [h0, hle]
    · simp only [dite_eq_right h0, PMF.normalize_apply]
      rw [← pmf_map_fst_apply d.pairDist q₁, mul_left_comm, ENNReal.mul_inv_cancel, mul_one]
      · exact h0
      · exact (d.pairDist.map Prod.fst).apply_ne_top q₁
  have hrow' (q₁ q₂ : Option κ) :
      d.pairDist.map Prod.fst q₁ *
          (if h0 : d.pairDist.map Prod.fst q₁ = 0 then PMF.pure none
            else PMF.normalize (fun q₂ ↦ d.pairDist (q₁, q₂))
              (by rwa [← pmf_map_fst_apply d.pairDist q₁])
              (by
                rw [← pmf_map_fst_apply d.pairDist q₁]
                exact (d.pairDist.map Prod.fst).apply_ne_top q₁))
            q₂ =
        d.pairDist (q₁, q₂) := hrow q₁ q₂
  simp_rw [hrow']
  rw [← (tsum_prod' (f := fun p : Option κ × Option κ ↦
    d.pairDist p * d.outputDist p.1 p.2 (p.1.elim default y) (p.2.elim default y) b))]

/-- Convert a `NonAdaptiveTwoQueryDecoder` into a `LocalDecoder κ A Γ 2`. -/
noncomputable def toLocalDecoder {κ A Γ : Type*}
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) : LocalDecoder κ A Γ 2 :=
  d.toTwoQueryDecoder.toLocalDecoder

/-- `NonAdaptiveTwoQueryDecoder.toLocalDecoder` preserves the evaluated output `PMF`. -/
@[simp]
theorem evalPMF_toLocalDecoder {κ A Γ : Type*} [Inhabited A]
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) (y : κ → A) :
    d.toLocalDecoder.evalPMF y = d.evalPMF y := by
  rw [toLocalDecoder, TwoQueryDecoder.evalPMF_toLocalDecoder, evalPMF_toTwoQueryDecoder]

/-- Convert a `NonAdaptiveTwoQueryDecoder` into a `NonAdaptiveLocalDecoder κ A Γ 2`. -/
noncomputable def toNonAdaptiveLocalDecoder {κ A Γ : Type*}
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) : NonAdaptiveLocalDecoder κ A Γ 2 where
  queryDist := d.pairDist.map fun p ↦ ![p.1, p.2]
  outputDist qs ans := d.outputDist (qs 0) (qs 1) (ans 0) (ans 1)

/-- `NonAdaptiveTwoQueryDecoder.toNonAdaptiveLocalDecoder` preserves the evaluated output `PMF`. -/
@[simp]
theorem evalPMF_toNonAdaptiveLocalDecoder {κ A Γ : Type*} [Inhabited A]
    (d : NonAdaptiveTwoQueryDecoder κ A Γ) (y : κ → A) :
    d.toNonAdaptiveLocalDecoder.evalPMF y = d.evalPMF y := by
  simp [toNonAdaptiveLocalDecoder, NonAdaptiveLocalDecoder.evalPMF, evalPMF, Function.comp_def]

end NonAdaptiveTwoQueryDecoder

/-- The uniform probability mass function on `Bool`, assigning weight `2⁻¹` to each bit. -/
noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- Pointwise mass of `PaperLib.uniformBoolPMF`. -/
@[simp]
theorem uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = (2 : ℝ≥0∞)⁻¹ :=
  by rfl

/-- Real-valued pointwise mass of `PaperLib.uniformBoolPMF`. -/
theorem toReal_uniformBoolPMF_apply (b : Bool) : (uniformBoolPMF b).toReal = 1 / 2 := by
  simp

/-- The **Katz--Trevisan adaptive-to-non-adaptive reduction** for binary $2$-query decoders.
The query distribution samples `q₁ ~ d.firstDist`, a guessed answer `b ~ uniformBoolPMF`, and
`q₂ ~ d.secondDist q₁ b`, outputting `(q₁, q₂)`. Given answers `(a₁, a₂)`, the output
distribution mixes `d.outputDist q₁ a₁ q₂ a₂` (weighted by the posterior `b = a₁` given
`(q₁, q₂)`) with `uniformBoolPMF` (weighted by `b = !a₁`). -/
noncomputable def TwoQueryDecoder.toNonAdaptive {κ : Type*}
    (d : TwoQueryDecoder κ Bool Bool) : NonAdaptiveTwoQueryDecoder κ Bool Bool where
  pairDist :=
    d.firstDist.bind fun q₁ ↦
      uniformBoolPMF.bind fun b ↦
        (d.secondDist q₁ b).map fun q₂ ↦ (q₁, q₂)
  outputDist q₁ q₂ a₁ a₂ :=
    let w₁ := d.secondDist q₁ a₁ q₂
    let w₂ := d.secondDist q₁ (!a₁) q₂
    if h0 : w₁ + w₂ = 0 then
      uniformBoolPMF
    else
      PMF.ofFintype
        (fun bit : Bool ↦
          (w₁ * d.outputDist q₁ a₁ q₂ a₂ bit + w₂ * uniformBoolPMF bit) * (w₁ + w₂)⁻¹)
        (by
          have htop : w₁ + w₂ ≠ ⊤ := by
            have hw₁ : w₁ ≤ 1 := (d.secondDist q₁ a₁).coe_le_one q₂
            have hw₂ : w₂ ≤ 1 := (d.secondDist q₁ (!a₁)).coe_le_one q₂
            exact ne_of_lt ((add_le_add hw₁ hw₂).trans_lt (by norm_num))
          calc
            ∑ bit : Bool,
                (w₁ * d.outputDist q₁ a₁ q₂ a₂ bit + w₂ * uniformBoolPMF bit) * (w₁ + w₂)⁻¹
                = (∑ bit : Bool,
                    (w₁ * d.outputDist q₁ a₁ q₂ a₂ bit + w₂ * uniformBoolPMF bit)) *
                    (w₁ + w₂)⁻¹ := by rw [Finset.sum_mul]
            _ = (w₁ * (∑ bit : Bool, d.outputDist q₁ a₁ q₂ a₂ bit) +
                    w₂ * (∑ bit : Bool, uniformBoolPMF bit)) * (w₁ + w₂)⁻¹ := by
                  simp only [Finset.sum_add_distrib, Finset.mul_sum]
            _ = (w₁ * 1 + w₂ * 1) * (w₁ + w₂)⁻¹ := by
                  have hs₁ : ∑ bit : Bool, d.outputDist q₁ a₁ q₂ a₂ bit = 1 :=
                    (tsum_fintype _).symm.trans (d.outputDist q₁ a₁ q₂ a₂).tsum_coe
                  have hs₂ : ∑ bit : Bool, uniformBoolPMF bit = 1 :=
                    (tsum_fintype _).symm.trans uniformBoolPMF.tsum_coe
                  rw [hs₁, hs₂]
            _ = (w₁ + w₂) * (w₁ + w₂)⁻¹ := by simp
            _ = 1 := ENNReal.mul_inv_cancel h0 htop)

private lemma toNonAdaptive_pairDist_apply {κ : Type*} (d : TwoQueryDecoder κ Bool Bool)
    (q₁ q₂ : Option κ) :
    d.toNonAdaptive.pairDist (q₁, q₂) =
      (2 : ℝ≥0∞)⁻¹ * d.firstDist q₁ * (d.secondDist q₁ true q₂ + d.secondDist q₁ false q₂) := by
  simp only [TwoQueryDecoder.toNonAdaptive, PMF.bind_apply]
  refine (tsum_eq_single q₁ ?_).trans ?_
  · intro q₁' hq₁'
    have hzero (b : Bool) :
        ((d.secondDist q₁' b).map fun q₂' ↦ (q₁', q₂')) (q₁, q₂) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun q₂' ↦ ?_
      split_ifs with heq
      · exact absurd (Prod.mk.inj heq).1.symm hq₁'
      · rfl
    simp only [hzero, mul_zero, tsum_zero]
  · have hterm (b : Bool) :
        ((d.secondDist q₁ b).map fun q₂' ↦ (q₁, q₂')) (q₁, q₂) = d.secondDist q₁ b q₂ := by
      rw [PMF.map_apply]
      refine (tsum_eq_single q₂ ?_).trans ?_
      · intro q₂' hq₂'
        split_ifs with heq
        · exact absurd (Prod.mk.inj heq).2.symm hq₂'
        · rfl
      · split_ifs with heq
        · rfl
        · exact absurd rfl heq
    simp only [hterm, tsum_bool, uniformBoolPMF_apply, ← mul_add,
      add_comm ((d.secondDist q₁ false) q₂), mul_left_comm, mul_assoc]

/-- Exact probability identity (in `ℝ≥0∞`) for the Katz--Trevisan reduction `toNonAdaptive`. -/
theorem TwoQueryDecoder.evalPMF_toNonAdaptive {κ : Type*} (d : TwoQueryDecoder κ Bool Bool)
    (y : κ → Bool) (bit : Bool) :
    d.toNonAdaptive.evalPMF y bit = (2 : ℝ≥0∞)⁻¹ * d.evalPMF y bit + (4 : ℝ≥0∞)⁻¹ := by
  rw [NonAdaptiveTwoQueryDecoder.evalPMF_def, PMF.bind_apply, tsum_prod']
  have hterm (q₁ q₂ : Option κ) :
      d.toNonAdaptive.pairDist (q₁, q₂) *
          d.toNonAdaptive.outputDist q₁ q₂ (q₁.elim default y) (q₂.elim default y) bit =
        (2 : ℝ≥0∞)⁻¹ * d.firstDist q₁ *
          (d.secondDist q₁ (q₁.elim default y) q₂ *
              d.outputDist q₁ (q₁.elim default y) q₂ (q₂.elim default y) bit +
            d.secondDist q₁ (!(q₁.elim default y)) q₂ * (2 : ℝ≥0∞)⁻¹) := by
    rw [toNonAdaptive_pairDist_apply]
    set a₁ : Bool := q₁.elim default y
    set a₂ : Bool := q₂.elim default y
    have hsum : d.secondDist q₁ true q₂ + d.secondDist q₁ false q₂ =
        d.secondDist q₁ a₁ q₂ + d.secondDist q₁ (!a₁) q₂ := by
      cases a₁ <;> simp [add_comm]
    rw [hsum]
    dsimp only [TwoQueryDecoder.toNonAdaptive]
    split_ifs with h0
    · have hw₁ : d.secondDist q₁ a₁ q₂ = 0 := (add_eq_zero.mp h0).1
      have hw₂ : d.secondDist q₁ (!a₁) q₂ = 0 := (add_eq_zero.mp h0).2
      simp [hw₁, hw₂]
    · have htop : d.secondDist q₁ a₁ q₂ + d.secondDist q₁ (!a₁) q₂ ≠ ⊤ := by
        have hw₁ : d.secondDist q₁ a₁ q₂ ≤ 1 := (d.secondDist q₁ a₁).coe_le_one q₂
        have hw₂ : d.secondDist q₁ (!a₁) q₂ ≤ 1 := (d.secondDist q₁ (!a₁)).coe_le_one q₂
        exact ne_of_lt ((add_le_add hw₁ hw₂).trans_lt (by norm_num))
      rw [PMF.ofFintype_apply, uniformBoolPMF_apply,
        mul_assoc ((2 : ℝ≥0∞)⁻¹ * d.firstDist q₁),
        mul_comm (d.secondDist q₁ a₁ q₂ * d.outputDist q₁ a₁ q₂ a₂ bit +
          d.secondDist q₁ (!a₁) q₂ * (2 : ℝ≥0∞)⁻¹),
        ← mul_assoc (d.secondDist q₁ a₁ q₂ + d.secondDist q₁ (!a₁) q₂),
        ENNReal.mul_inv_cancel h0 htop, one_mul]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hinner (q₁ : Option κ) :
      (∑' q₂ : Option κ,
          (d.secondDist q₁ (q₁.elim default y) q₂ *
              d.outputDist q₁ (q₁.elim default y) q₂ (q₂.elim default y) bit +
            d.secondDist q₁ (!(q₁.elim default y)) q₂ * (2 : ℝ≥0∞)⁻¹)) =
        (∑' q₂ : Option κ,
            d.secondDist q₁ (q₁.elim default y) q₂ *
              d.outputDist q₁ (q₁.elim default y) q₂ (q₂.elim default y) bit) +
          (2 : ℝ≥0∞)⁻¹ := by
    rw [tsum_add, ENNReal.tsum_mul_right,
      (d.secondDist q₁ (!(q₁.elim default y))).tsum_coe, one_mul]
  simp_rw [hinner, mul_add, tsum_add]
  have hsecond :
      (∑' q₁ : Option κ, (2 : ℝ≥0∞)⁻¹ * d.firstDist q₁ * (2 : ℝ≥0∞)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
    simp_rw [mul_assoc ((2 : ℝ≥0∞)⁻¹)]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      (by simp : (∑' q₁ : Option κ, d.firstDist q₁) = 1), one_mul,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hfirst :
      (∑' q₁ : Option κ,
          (2 : ℝ≥0∞)⁻¹ * d.firstDist q₁ *
            ∑' q₂ : Option κ,
              d.secondDist q₁ (q₁.elim default y) q₂ *
                d.outputDist q₁ (q₁.elim default y) q₂ (q₂.elim default y) bit) =
        (2 : ℝ≥0∞)⁻¹ * d.evalPMF y bit := by
    simp only [TwoQueryDecoder.evalPMF, PMF.bind_apply, ENNReal.tsum_mul_left, mul_assoc]
  rw [hfirst, hsecond]

/-- Exact real-valued probability identity for the Katz--Trevisan adaptive-to-non-adaptive
reduction: for every `y : κ → Bool` and `bit : Bool`,
`(d.toNonAdaptive.evalPMF y bit).toReal = (1 / 2) * (d.evalPMF y bit).toReal + 1 / 4`. -/
theorem TwoQueryDecoder.toReal_evalPMF_toNonAdaptive {κ : Type*}
    (d : TwoQueryDecoder κ Bool Bool) (y : κ → Bool) (bit : Bool) :
    (d.toNonAdaptive.evalPMF y bit).toReal = (1 / 2) * (d.evalPMF y bit).toReal + 1 / 4 := by
  rw [d.evalPMF_toNonAdaptive, ENNReal.toReal_add, ENNReal.toReal_mul]
  · norm_num
  · exact ENNReal.mul_ne_top (by norm_num) ((d.evalPMF y).apply_ne_top bit)
  · norm_num

end TwoQuery

/-! ### Locally decodable and relaxed locally decodable code predicates -/

/-- Bridge between `(p (some a)).toReal + (p none).toReal` and the outer-measure mass of
`{some a, none}` under `p : PMF (Option A)`. -/
theorem toReal_toOuterMeasure_pair_some_none {A : Type*} (p : PMF (Option A)) (a : A) :
    (p.toOuterMeasure {some a, none}).toReal = (p (some a)).toReal + (p none).toReal := by
  classical
  have hfin : ({some a, none} : Finset (Option A)) =
      insert (some a) ({none} : Finset (Option A)) := by rfl
  have hcoe : (({some a, none} : Finset (Option A)) : Set (Option A)) = {some a, none} := by
    simp
  rw [← hcoe, p.toOuterMeasure_apply_finset, hfin,
    Finset.sum_insert (by simp), Finset.sum_singleton,
    ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]

section CodePredicates

variable {ι κ A : Type*} [Fintype κ] [DecidableEq A] [Inhabited A]

/-- A decoder family `dec : ι → LocalDecoder κ A A q` witnesses `(q, δ, α)`-local decodability
of `C : (ι → A) → (κ → A)`. -/
@[expose] def HasDecodersLDC {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → LocalDecoder κ A A q) (δ α : ℝ) : Prop :=
  ∀ (x : ι → A) (y : κ → A), relHammingDist y (C x) ≤ δ →
    ∀ (i : ι), α ≤ ((dec i).evalPMF y (x i)).toReal

/-- Unfolding formula for `PaperLib.HasDecodersLDC`. -/
theorem hasDecodersLDC_def {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → LocalDecoder κ A A q) (δ α : ℝ) :
    HasDecodersLDC C dec δ α =
      (∀ (x : ι → A) (y : κ → A), relHammingDist y (C x) ≤ δ →
        ∀ (i : ι), α ≤ ((dec i).evalPMF y (x i)).toReal) :=
  by rfl

/-- An encoder `C : (ι → A) → (κ → A)` is a **`(q, δ, α)`-locally decodable code** (`IsLDC`). -/
@[expose] def IsLDC (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) : Prop :=
  ∃ dec : ι → LocalDecoder κ A A q, HasDecodersLDC C dec δ α

/-- Unfolding formula for `PaperLib.IsLDC`. -/
theorem isLDC_def (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsLDC C q δ α = (∃ dec : ι → LocalDecoder κ A A q, HasDecodersLDC C dec δ α) :=
  by rfl

/-- Characterization of `PaperLib.IsLDC`. -/
theorem isLDC_iff (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsLDC C q δ α ↔ ∃ dec : ι → LocalDecoder κ A A q, HasDecodersLDC C dec δ α :=
  by rfl

/-- `IsLDC` is monotone in the query budget `q`. -/
theorem IsLDC.mono_query {C : (ι → A) → (κ → A)} {q q' : ℕ} {δ α : ℝ}
    (hqq' : q ≤ q') (h : IsLDC C q δ α) : IsLDC C q' δ α := by
  obtain ⟨dec, hdec⟩ := h
  exact ⟨fun i ↦ (dec i).castLe hqq', fun x y hy i ↦ by
    rw [LocalDecoder.evalPMF_castLe]; exact hdec x y hy i⟩

/-- `IsLDC` is antitone in the decoding radius `δ`. -/
theorem IsLDC.mono_radius {C : (ι → A) → (κ → A)} {q : ℕ} {δ δ' α : ℝ}
    (hδ : δ' ≤ δ) (h : IsLDC C q δ α) : IsLDC C q δ' α :=
  let ⟨dec, hdec⟩ := h; ⟨dec, fun x y hy i ↦ hdec x y (hy.trans hδ) i⟩

/-- `IsLDC` is antitone in the success probability threshold `α`. -/
theorem IsLDC.mono_prob {C : (ι → A) → (κ → A)} {q : ℕ} {δ α α' : ℝ}
    (hα : α' ≤ α) (h : IsLDC C q δ α) : IsLDC C q δ α' :=
  let ⟨dec, hdec⟩ := h; ⟨dec, fun x y hy i ↦ hα.trans (hdec x y hy i)⟩

/-- A family of non-adaptive `q`-query decoders witnesses `(q, δ, α)`-non-adaptive LDC decoding of
`C`. -/
@[expose] def HasDecodersNonAdaptiveLDC {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → NonAdaptiveLocalDecoder κ A A q) (δ α : ℝ) : Prop :=
  ∀ (x : ι → A) (y : κ → A), relHammingDist y (C x) ≤ δ →
    ∀ (i : ι), α ≤ ((dec i).evalPMF y (x i)).toReal

/-- An encoder `C` is a **non-adaptive `(q, δ, α)`-locally decodable code** (`IsNonAdaptiveLDC`). -/
@[expose] def IsNonAdaptiveLDC (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) : Prop :=
  ∃ dec : ι → NonAdaptiveLocalDecoder κ A A q, HasDecodersNonAdaptiveLDC C dec δ α

/-- Unfolding formula for `PaperLib.IsNonAdaptiveLDC`. -/
theorem isNonAdaptiveLDC_def (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsNonAdaptiveLDC C q δ α =
      (∃ dec : ι → NonAdaptiveLocalDecoder κ A A q, HasDecodersNonAdaptiveLDC C dec δ α) := by rfl

/-- Characterization of `PaperLib.IsNonAdaptiveLDC`. -/
theorem isNonAdaptiveLDC_iff (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsNonAdaptiveLDC C q δ α ↔
      ∃ dec : ι → NonAdaptiveLocalDecoder κ A A q, HasDecodersNonAdaptiveLDC C dec δ α := by rfl

/-- Every non-adaptive LDC is an adaptive LDC with the same parameters. -/
theorem IsNonAdaptiveLDC.isLDC {C : (ι → A) → (κ → A)} {q : ℕ} {δ α : ℝ}
    (h : IsNonAdaptiveLDC C q δ α) : IsLDC C q δ α := by
  obtain ⟨dec, hdec⟩ := h
  exact ⟨fun i ↦ (dec i).toLocalDecoder, fun x y hy i ↦ by
    rw [NonAdaptiveLocalDecoder.evalPMF_toLocalDecoder]; exact hdec x y hy i⟩

/-- A family of `NonAdaptiveTwoQueryDecoder`s witnesses `2`-query non-adaptive LDC decoding. -/
@[expose] def HasDecodersNonAdaptiveTwoQueryLDC (C : (ι → A) → (κ → A))
    (dec : ι → NonAdaptiveTwoQueryDecoder κ A A) (δ α : ℝ) : Prop :=
  ∀ (x : ι → A) (y : κ → A), relHammingDist y (C x) ≤ δ →
    ∀ (i : ι), α ≤ ((dec i).evalPMF y (x i)).toReal

/-- An encoder `C` is a **non-adaptive $2$-query `(δ, α)`-locally decodable code**
(`IsNonAdaptiveTwoQueryLDC`). -/
@[expose] def IsNonAdaptiveTwoQueryLDC (C : (ι → A) → (κ → A)) (δ α : ℝ) : Prop :=
  ∃ dec : ι → NonAdaptiveTwoQueryDecoder κ A A, HasDecodersNonAdaptiveTwoQueryLDC C dec δ α

/-- Unfolding formula for `PaperLib.IsNonAdaptiveTwoQueryLDC`. -/
theorem isNonAdaptiveTwoQueryLDC_def (C : (ι → A) → (κ → A)) (δ α : ℝ) :
    IsNonAdaptiveTwoQueryLDC C δ α =
      (∃ dec : ι → NonAdaptiveTwoQueryDecoder κ A A,
        HasDecodersNonAdaptiveTwoQueryLDC C dec δ α) := by rfl

/-- Characterization of `PaperLib.IsNonAdaptiveTwoQueryLDC`. -/
theorem isNonAdaptiveTwoQueryLDC_iff (C : (ι → A) → (κ → A)) (δ α : ℝ) :
    IsNonAdaptiveTwoQueryLDC C δ α ↔
      ∃ dec : ι → NonAdaptiveTwoQueryDecoder κ A A,
        HasDecodersNonAdaptiveTwoQueryLDC C dec δ α := by rfl

/-- Every `IsNonAdaptiveTwoQueryLDC` yields an `IsNonAdaptiveLDC` with `q = 2`. -/
theorem IsNonAdaptiveTwoQueryLDC.isNonAdaptiveLDC {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (h : IsNonAdaptiveTwoQueryLDC C δ α) : IsNonAdaptiveLDC C 2 δ α := by
  obtain ⟨dec, hdec⟩ := h
  exact ⟨fun i ↦ (dec i).toNonAdaptiveLocalDecoder, fun x y hy i ↦ by
    rw [NonAdaptiveTwoQueryDecoder.evalPMF_toNonAdaptiveLocalDecoder]; exact hdec x y hy i⟩

/-- Every `IsNonAdaptiveTwoQueryLDC` yields an `IsLDC` with `q = 2`. -/
theorem IsNonAdaptiveTwoQueryLDC.isLDC {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (h : IsNonAdaptiveTwoQueryLDC C δ α) : IsLDC C 2 δ α :=
  h.isNonAdaptiveLDC.isLDC

/-- **Katz--Trevisan adaptive-to-non-adaptive reduction** for general threshold `α`: any binary
$2$-query adaptive LDC with decoding probability `α` is a binary $2$-query non-adaptive LDC with
decoding probability `(1 / 2) * α + 1 / 4`. -/
theorem IsLDC.isNonAdaptiveTwoQueryLDC_of_two {C : (ι → Bool) → (κ → Bool)} {δ α : ℝ}
    (h : IsLDC C 2 δ α) : IsNonAdaptiveTwoQueryLDC C δ ((1 / 2) * α + 1 / 4) := by
  obtain ⟨dec, hdec⟩ := h
  refine ⟨fun i ↦ (dec i).toTwoQuery.toNonAdaptive, fun x y hy i ↦ ?_⟩
  rw [TwoQueryDecoder.toReal_evalPMF_toNonAdaptive, LocalDecoder.evalPMF_toTwoQuery]
  linarith [hdec x y hy i]

/-- **Katz--Trevisan adaptive-to-non-adaptive reduction**: any binary $2$-query adaptive LDC with
decoding probability `1 / 2 + ε` is a binary $2$-query non-adaptive LDC with decoding probability
`1 / 2 + ε / 2`. -/
theorem IsLDC.isNonAdaptiveTwoQueryLDC_half_add_div_two {C : (ι → Bool) → (κ → Bool)} {δ ε : ℝ}
    (h : IsLDC C 2 δ (1 / 2 + ε)) : IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε / 2) := by
  have hred := h.isNonAdaptiveTwoQueryLDC_of_two
  convert hred using 1
  ring

/-- A decoder family `dec : ι → LocalDecoder κ A (Option A) q` witnesses **weak `(q, δ, α)`-RLDC**
decoding of `C`: perfect completeness on `C x`, and within radius `δ` it outputs `some (x i)` or
`none` (abort) with probability at least `α`. -/
@[expose] def HasDecodersWeakRLDC {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → LocalDecoder κ A (Option A) q) (δ α : ℝ) : Prop :=
  (∀ x i, ((dec i).evalPMF (C x) (some (x i))).toReal = 1) ∧
  (∀ x y, relHammingDist y (C x) ≤ δ → ∀ i,
    α ≤ ((dec i).evalPMF y (some (x i))).toReal + ((dec i).evalPMF y none).toReal)

/-- An encoder `C` is a **weak `(q, δ, α)`-relaxed locally decodable code** (`IsWeakRLDC`). -/
@[expose] def IsWeakRLDC (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) : Prop :=
  ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDC C dec δ α

/-- Unfolding formula for `PaperLib.IsWeakRLDC`. -/
theorem isWeakRLDC_def (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsWeakRLDC C q δ α =
      (∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDC C dec δ α) := by rfl

/-- Characterization of `PaperLib.IsWeakRLDC`. -/
theorem isWeakRLDC_iff (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsWeakRLDC C q δ α ↔
      ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDC C dec δ α := by rfl

/-- `IsWeakRLDC` is monotone in the query budget `q`. -/
theorem IsWeakRLDC.mono_query {C : (ι → A) → (κ → A)} {q q' : ℕ} {δ α : ℝ}
    (hqq' : q ≤ q') (h : IsWeakRLDC C q δ α) : IsWeakRLDC C q' δ α := by
  obtain ⟨dec, hcomp, hrel⟩ := h
  refine ⟨fun i ↦ (dec i).castLe hqq', fun x i ↦ ?_, fun x y hy i ↦ ?_⟩
  · simpa [LocalDecoder.evalPMF_castLe] using hcomp x i
  · simpa [LocalDecoder.evalPMF_castLe] using hrel x y hy i

/-- `IsWeakRLDC` is antitone in the decoding radius `δ`. -/
theorem IsWeakRLDC.mono_radius {C : (ι → A) → (κ → A)} {q : ℕ} {δ δ' α : ℝ}
    (hδ : δ' ≤ δ) (h : IsWeakRLDC C q δ α) : IsWeakRLDC C q δ' α :=
  let ⟨dec, hcomp, hrel⟩ := h; ⟨dec, hcomp, fun x y hy i ↦ hrel x y (hy.trans hδ) i⟩

/-- `IsWeakRLDC` is antitone in the success probability threshold `α`. -/
theorem IsWeakRLDC.mono_prob {C : (ι → A) → (κ → A)} {q : ℕ} {δ α α' : ℝ}
    (hα : α' ≤ α) (h : IsWeakRLDC C q δ α) : IsWeakRLDC C q δ α' :=
  let ⟨dec, hcomp, hrel⟩ := h; ⟨dec, hcomp, fun x y hy i ↦ hα.trans (hrel x y hy i)⟩

/-- A decoder family witnesses **strong `(q, δ, α, ρ)`-RLDC** decoding of `C` if it satisfies
`HasDecodersWeakRLDC` and on any `y` within radius `δ` of `C x`, at least a `ρ`-fraction of
coordinates `i : ι` decode to `some (x i)` with probability at least `α`. -/
@[expose] def HasDecodersStrongRLDC [Fintype ι] {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → LocalDecoder κ A (Option A) q) (δ α ρ : ℝ) : Prop :=
  HasDecodersWeakRLDC C dec δ α ∧
  ∀ x y, relHammingDist y (C x) ≤ δ → ∃ I : Finset ι,
    ρ * (Fintype.card ι : ℝ) ≤ (I.card : ℝ) ∧
    ∀ i ∈ I, α ≤ ((dec i).evalPMF y (some (x i))).toReal

/-- An encoder `C` is a **strong `(q, δ, α, ρ)`-relaxed locally decodable code**
(`IsStrongRLDC`). -/
@[expose] def IsStrongRLDC [Fintype ι] (C : (ι → A) → (κ → A)) (q : ℕ) (δ α ρ : ℝ) : Prop :=
  ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersStrongRLDC C dec δ α ρ

/-- Unfolding formula for `PaperLib.IsStrongRLDC`. -/
theorem isStrongRLDC_def [Fintype ι] (C : (ι → A) → (κ → A)) (q : ℕ) (δ α ρ : ℝ) :
    IsStrongRLDC C q δ α ρ =
      (∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersStrongRLDC C dec δ α ρ) := by rfl

/-- Characterization of `PaperLib.IsStrongRLDC`. -/
theorem isStrongRLDC_iff [Fintype ι] (C : (ι → A) → (κ → A)) (q : ℕ) (δ α ρ : ℝ) :
    IsStrongRLDC C q δ α ρ ↔
      ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersStrongRLDC C dec δ α ρ := by rfl

/-- Every strong RLDC is a weak RLDC with the same `(q, δ, α)` parameters. -/
theorem IsStrongRLDC.isWeakRLDC [Fintype ι] {C : (ι → A) → (κ → A)} {q : ℕ} {δ α ρ : ℝ}
    (h : IsStrongRLDC C q δ α ρ) : IsWeakRLDC C q δ α :=
  let ⟨dec, hw, _⟩ := h; ⟨dec, hw⟩

/-- `IsStrongRLDC` is monotone in the query budget `q`. -/
theorem IsStrongRLDC.mono_query [Fintype ι] {C : (ι → A) → (κ → A)} {q q' : ℕ} {δ α ρ : ℝ}
    (hqq' : q ≤ q') (h : IsStrongRLDC C q δ α ρ) : IsStrongRLDC C q' δ α ρ := by
  obtain ⟨dec, ⟨hcomp, hrel⟩, hstr⟩ := h
  refine ⟨fun i ↦ (dec i).castLe hqq', ⟨fun x i ↦ ?_, fun x y hy i ↦ ?_⟩, fun x y hy ↦ ?_⟩
  · simpa [LocalDecoder.evalPMF_castLe] using hcomp x i
  · simpa [LocalDecoder.evalPMF_castLe] using hrel x y hy i
  · obtain ⟨I, hIcard, hI⟩ := hstr x y hy
    exact ⟨I, hIcard, fun i hi ↦ by simpa [LocalDecoder.evalPMF_castLe] using hI i hi⟩

/-- `IsStrongRLDC` is antitone in the decoding radius `δ`. -/
theorem IsStrongRLDC.mono_radius [Fintype ι] {C : (ι → A) → (κ → A)} {q : ℕ} {δ δ' α ρ : ℝ}
    (hδ : δ' ≤ δ) (h : IsStrongRLDC C q δ α ρ) : IsStrongRLDC C q δ' α ρ :=
  let ⟨dec, ⟨hcomp, hrel⟩, hstr⟩ := h
  ⟨dec, ⟨hcomp, fun x y hy i ↦ hrel x y (hy.trans hδ) i⟩, fun x y hy ↦ hstr x y (hy.trans hδ)⟩

/-- `IsStrongRLDC` is antitone in the success probability threshold `α`. -/
theorem IsStrongRLDC.mono_prob [Fintype ι] {C : (ι → A) → (κ → A)} {q : ℕ} {δ α α' ρ : ℝ}
    (hα : α' ≤ α) (h : IsStrongRLDC C q δ α ρ) : IsStrongRLDC C q δ α' ρ := by
  obtain ⟨dec, ⟨hcomp, hrel⟩, hstr⟩ := h
  exact ⟨dec, ⟨hcomp, fun x y hy i ↦ hα.trans (hrel x y hy i)⟩, fun x y hy ↦
    let ⟨I, hIcard, hI⟩ := hstr x y hy; ⟨I, hIcard, fun i hi ↦ hα.trans (hI i hi)⟩⟩

/-- `IsStrongRLDC` is antitone in the non-aborting recovery fraction `ρ`. -/
theorem IsStrongRLDC.mono_rho [Fintype ι] {C : (ι → A) → (κ → A)} {q : ℕ} {δ α ρ ρ' : ℝ}
    (hρ : ρ' ≤ ρ) (h : IsStrongRLDC C q δ α ρ) : IsStrongRLDC C q δ α ρ' :=
  let ⟨dec, hw, hstr⟩ := h
  ⟨dec, hw, fun x y hy ↦ let ⟨I, hIcard, hI⟩ := hstr x y hy
    ⟨I, le_trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)) hIcard, hI⟩⟩

/-- Any `HasDecodersLDC` with perfect completeness on noiseless codewords embeds into a strong
RLDC with `ρ = 1` via `LocalDecoder.map some`. -/
theorem isStrongRLDC_of_hasDecodersLDC [Fintype ι] {q : ℕ}
    {C : (ι → A) → (κ → A)} {dec : ι → LocalDecoder κ A A q} {δ α : ℝ}
    (hdec : HasDecodersLDC C dec δ α)
    (hcomp : ∀ x i, ((dec i).evalPMF (C x) (x i)).toReal = 1) :
    IsStrongRLDC C q δ α 1 := by
  have hsome (i : ι) (z : κ → A) (a : A) :
      ((dec i).evalPMF z).map some (some a) = (dec i).evalPMF z a := by
    rw [PMF.map_apply]
    refine (tsum_eq_single a fun b hb ↦ ?_).trans ?_
    · split_ifs with h
      · exact absurd (Option.some.inj h).symm hb
      · rfl
    · split_ifs with h
      · rfl
      · exact absurd rfl h
  refine ⟨fun i ↦ (dec i).map some, ⟨fun x i ↦ ?_, fun x y hy i ↦ ?_⟩, fun x y hy ↦ ?_⟩
  · simp only [LocalDecoder.evalPMF_map, hsome]
    exact hcomp x i
  · simp only [LocalDecoder.evalPMF_map, hsome]
    exact le_trans (hdec x y hy i) (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · refine ⟨Finset.univ, by simp, fun i _ ↦ ?_⟩
    simp only [LocalDecoder.evalPMF_map, hsome]
    exact hdec x y hy i

/-- Variant of weak RLDC requiring relaxed decoding only when `y` lies in a unique
relative-Hamming ball of radius `δ` around `Set.range C`. -/
@[expose] def HasDecodersWeakRLDCWithUnique {q : ℕ} (C : (ι → A) → (κ → A))
    (dec : ι → LocalDecoder κ A (Option A) q) (δ α : ℝ) : Prop :=
  (∀ x i, ((dec i).evalPMF (C x) (some (x i))).toReal = 1) ∧
  (∀ y, (∃! c ∈ Set.range C, relHammingDist y c ≤ δ) →
    ∀ x, relHammingDist y (C x) ≤ δ → ∀ i,
      α ≤ ((dec i).evalPMF y (some (x i))).toReal + ((dec i).evalPMF y none).toReal)

/-- An encoder `C` is a **weak `(q, δ, α)`-RLDC with unique-ball guarantee**
(`IsWeakRLDCWithUnique`). -/
@[expose] def IsWeakRLDCWithUnique (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) : Prop :=
  ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDCWithUnique C dec δ α

/-- Unfolding formula for `PaperLib.IsWeakRLDCWithUnique`. -/
theorem isWeakRLDCWithUnique_def (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsWeakRLDCWithUnique C q δ α =
      (∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDCWithUnique C dec δ α) := by rfl

/-- Characterization of `PaperLib.IsWeakRLDCWithUnique`. -/
theorem isWeakRLDCWithUnique_iff (C : (ι → A) → (κ → A)) (q : ℕ) (δ α : ℝ) :
    IsWeakRLDCWithUnique C q δ α ↔
      ∃ dec : ι → LocalDecoder κ A (Option A) q, HasDecodersWeakRLDCWithUnique C dec δ α := by rfl

/-- Every `IsWeakRLDC` satisfies `IsWeakRLDCWithUnique`. -/
theorem IsWeakRLDC.isWeakRLDCWithUnique {C : (ι → A) → (κ → A)} {q : ℕ} {δ α : ℝ}
    (h : IsWeakRLDC C q δ α) : IsWeakRLDCWithUnique C q δ α := by
  obtain ⟨dec, hcomp, hrel⟩ := h
  exact ⟨dec, hcomp, fun y _ x hy i ↦ hrel x y hy i⟩

/-- When `2 * δ` is strictly less than the relative minimum distance between distinct codewords of
`C`, `IsWeakRLDCWithUnique C q δ α` is equivalent to `IsWeakRLDC C q δ α`. -/
theorem isWeakRLDCWithUnique_iff_of_two_mul_lt_minDist {C : (ι → A) → (κ → A)} {q : ℕ} {δ α : ℝ}
    (hmin : ∀ x x', C x ≠ C x' → 2 * δ < relHammingDist (C x) (C x')) :
    IsWeakRLDCWithUnique C q δ α ↔ IsWeakRLDC C q δ α := by
  refine ⟨fun huniq ↦ ?_, IsWeakRLDC.isWeakRLDCWithUnique⟩
  obtain ⟨dec, hcomp, hrel⟩ := huniq
  refine ⟨dec, hcomp, fun x y hy i ↦ ?_⟩
  refine hrel y ⟨C x, ⟨⟨x, rfl⟩, hy⟩, ?_⟩ x hy i
  rintro c ⟨⟨x', rfl⟩, hcy⟩
  by_contra hne
  have hlt := hmin x x' (Ne.symm hne)
  have htri : relHammingDist (C x) (C x') ≤
      relHammingDist y (C x) + relHammingDist y (C x') := by
    rw [relHammingDist_comm y (C x)]
    exact relHammingDist_triangle (C x) y (C x')
  linarith

private lemma pmf_add_le_one_of_ne {B : Type*} (p : PMF B) {a b : B} (hab : a ≠ b) :
    (p a).toReal + (p b).toReal ≤ 1 := by
  classical
  have hsum : p a + p b ≤ 1 := by
    rw [← Finset.sum_pair hab, ← p.tsum_coe]
    exact sum_le_tsum {a, b}
  rw [← ENNReal.toReal_add (p.apply_ne_top a) (p.apply_ne_top b), ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hsum

/-- Sharp integer distance lower bound for any `(q, δ, α)`-LDC with `1 / 2 < α` and `0 ≤ δ`:
distinct messages `x ≠ x'` satisfy `2 * ⌊δ * |κ|⌋₊ < hammingDist (C x) (C x')`. -/
theorem IsLDC.two_mul_natFloor_lt_hammingDist {q : ℕ} {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (hLDC : IsLDC C q δ α) (hα : 1 / 2 < α) (hδ : 0 ≤ δ) {x x' : ι → A} (hxx' : x ≠ x') :
    2 * Nat.floor (δ * (Fintype.card κ : ℝ)) < hammingDist (C x) (C x') := by
  classical
  obtain ⟨dec, hdec⟩ := hLDC
  obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ x' i := Function.ne_iff.mp hxx'
  by_contra hle
  rw [not_lt] at hle
  let k : ℕ := Nat.floor (δ * (Fintype.card κ : ℝ))
  let S : Finset κ := Finset.univ.filter fun j ↦ C x j ≠ C x' j
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := min S.card k) (Nat.min_le_left _ _)
  let y : κ → A := fun j ↦ if j ∈ T then C x' j else C x j
  have hy_x : hammingDist y (C x) = T.card := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
    refine ⟨fun hj ↦ by_contra fun hjT ↦ by simp [hjT] at hj, fun hjT ↦ ?_⟩
    have hjS : C x j ≠ C x' j := (Finset.mem_filter.mp (hTS hjT)).2
    simp [hjT, hjS.symm]
  have hy_x' : hammingDist y (C x') = (S \ T).card := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S, y]
    by_cases hjT : j ∈ T <;> simp [hjT]
  have hkx : hammingDist y (C x) ≤ k := hy_x ▸ hTcard ▸ Nat.min_le_right _ _
  have hkx' : hammingDist y (C x') ≤ k := by
    have hS : S.card = hammingDist (C x) (C x') := by rfl
    rw [hy_x', Finset.card_sdiff_of_subset hTS, hTcard]; omega
  have hk_le : (k : ℝ) ≤ δ * (Fintype.card κ : ℝ) :=
    Nat.floor_le (mul_nonneg hδ (Nat.cast_nonneg _))
  have hrel (z : κ → A) (hkz : hammingDist y z ≤ k) : relHammingDist y z ≤ δ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
    · simpa [relHammingDist, h0] using hδ
    · exact (relHammingDist_le_iff_hammingDist_le hpos).mpr (le_trans (Nat.cast_le.mpr hkz) hk_le)
  have hxprob : α ≤ ((dec i).evalPMF y (x i)).toReal := hdec x y (hrel (C x) hkx) i
  have hx'prob : α ≤ ((dec i).evalPMF y (x' i)).toReal := hdec x' y (hrel (C x') hkx') i
  linarith [pmf_add_le_one_of_ne ((dec i).evalPMF y) hi]

/-- For any `(q, δ, α)`-LDC with `1 / 2 < α` on a nonempty coordinate set `κ`, distinct messages
satisfy `2 * δ - 1 / |κ| < relHammingDist (C x) (C x')`. -/
theorem IsLDC.two_mul_sub_inv_card_lt_relHammingDist {q : ℕ} {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (hκ : 0 < Fintype.card κ) (hLDC : IsLDC C q δ α) (hα : 1 / 2 < α)
    {x x' : ι → A} (hxx' : x ≠ x') :
    2 * δ - 1 / (Fintype.card κ : ℝ) < relHammingDist (C x) (C x') := by
  have hnpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hκ
  by_cases hδ : δ < 0
  · linarith [relHammingDist_nonneg (C x) (C x'), one_div_pos.mpr hnpos]
  · push Not at hδ
    have hnat' : (2 * Nat.floor (δ * (Fintype.card κ : ℝ)) + 1 : ℝ) ≤
        (hammingDist (C x) (C x') : ℝ) := by
      exact_mod_cast hLDC.two_mul_natFloor_lt_hammingDist hα hδ hxx'
    have hfloor : δ * (Fintype.card κ : ℝ) - 1 < (Nat.floor (δ * (Fintype.card κ : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmul : (2 * δ - 1 / (Fintype.card κ : ℝ)) * (Fintype.card κ : ℝ) =
        2 * δ * (Fintype.card κ : ℝ) - 1 := by field_simp [hnpos.ne']
    rw [relHammingDist, lt_div_iff₀ hnpos, hmul]
    linarith

private lemma isLDC_card_pos_of_ne {q : ℕ} {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (hLDC : IsLDC C q δ α) (hα : 1 / 2 < α) (hδ : 0 ≤ δ) {x x' : ι → A} (hxx' : x ≠ x') :
    0 < Fintype.card κ := by
  by_contra h0; rw [not_lt, Nat.le_zero] at h0
  obtain ⟨dec, hdec⟩ := hLDC
  obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ x' i := Function.ne_iff.mp hxx'
  have hx1 := hdec x (C x) (by simpa using hδ) i
  have hx2 := hdec x' (C x) (by simpa [relHammingDist, h0] using hδ) i
  linarith [pmf_add_le_one_of_ne ((dec i).evalPMF (C x)) hi]

/-- Whenever `δ < 0` or `δ * |κ|` is a natural number, any `(q, δ, α)`-LDC with `1 / 2 < α`
satisfies `2 * δ < relHammingDist (C x) (C x')` for all `x ≠ x'`. -/
theorem IsLDC.two_mul_lt_relHammingDist {q : ℕ} {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (hLDC : IsLDC C q δ α) (hα : 1 / 2 < α)
    (hδ : δ < 0 ∨ ∃ k : ℕ, δ * (Fintype.card κ : ℝ) = k)
    {x x' : ι → A} (hxx' : x ≠ x') : 2 * δ < relHammingDist (C x) (C x') := by
  rcases hδ with hneg | ⟨k, hk⟩
  · exact lt_of_lt_of_le (by linarith) (relHammingDist_nonneg (C x) (C x'))
  · by_cases hδlt : δ < 0
    · exact lt_of_lt_of_le (by linarith) (relHammingDist_nonneg (C x) (C x'))
    · push Not at hδlt
      have hκ := isLDC_card_pos_of_ne hLDC hα hδlt hxx'
      have hnat := hLDC.two_mul_natFloor_lt_hammingDist hα hδlt hxx'
      rw [hk, Nat.floor_natCast] at hnat
      rw [lt_relHammingDist_iff_lt_hammingDist hκ]
      have hreal : (2 * k : ℝ) < (hammingDist (C x) (C x') : ℝ) := by exact_mod_cast hnat
      linarith

/-- Any `(q, δ, α)`-LDC with `0 ≤ δ` and `1 / 2 < α` has an injective encoding map `C`. -/
theorem IsLDC.injective {q : ℕ} {C : (ι → A) → (κ → A)} {δ α : ℝ}
    (hLDC : IsLDC C q δ α) (hα : 1 / 2 < α) (hδ : 0 ≤ δ) : Function.Injective C := by
  intro x x' hC; by_contra hxx'
  obtain ⟨dec, hdec⟩ := hLDC
  obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ x' i := Function.ne_iff.mp hxx'
  have hx1 := hdec x (C x) (by simpa using hδ) i
  have hx2 := hdec x' (C x) (by simpa [hC] using hδ) i
  linarith [pmf_add_le_one_of_ne ((dec i).evalPMF (C x)) hi]

end CodePredicates

/-! ### Binary Hadamard code instantiation -/

section HadamardCode

/-- The **binary Hadamard code** `hadamardCode n : (Fin n → Bool) → ((Fin n → Bool) → Bool)`,
mapping each message `x : Fin n → Bool` to its inner-product evaluations `⟨x, u⟩ mod 2`. -/
def hadamardCode (n : ℕ) (x u : Fin n → Bool) : Bool :=
  (Finset.univ.filter fun i ↦ x i && u i).card % 2 == 1

/-- Unfolding formula for `PaperLib.hadamardCode`. -/
theorem hadamardCode_def (n : ℕ) :
    hadamardCode n = fun x u ↦ (Finset.univ.filter fun i ↦ x i && u i).card % 2 == 1 := by rfl

/-- Pointwise evaluation of `PaperLib.hadamardCode`. -/
theorem hadamardCode_apply (n : ℕ) (x u : Fin n → Bool) :
    hadamardCode n x u = ((Finset.univ.filter fun i ↦ x i && u i).card % 2 == 1) := by rfl

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b hab; cases a <;> cases b <;> revert hab <;> decide

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by cases a <;> cases b <;> decide

private lemma boolToZMod2_mod_two_eq_one (m : ℕ) :
    boolToZMod2 (m % 2 == 1) = (m : ZMod 2) := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  have hcast : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl]
  rcases hm with h0 | h1
  · rw [hcast, h0]
    decide
  · rw [hcast, h1]
    decide

private lemma boolToZMod2_hadamardCode (n : ℕ) (x u : Fin n → Bool) :
    boolToZMod2 (hadamardCode n x u) = ∑ i : Fin n, boolToZMod2 (x i) * boolToZMod2 (u i) := by
  rw [hadamardCode_apply, boolToZMod2_mod_two_eq_one]
  have hterm (i : Fin n) :
      boolToZMod2 (x i) * boolToZMod2 (u i) = if (x i && u i) = true then (1 : ZMod 2) else 0 := by
    cases x i <;> cases u i <;> decide
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- Each codeword `hadamardCode n x` is `xor`-linear in the evaluation point `u`. -/
@[simp]
theorem hadamardCode_xor (n : ℕ) (x u v : Fin n → Bool) :
    hadamardCode n x (fun j ↦ xor (u j) (v j)) = xor (hadamardCode n x u) (hadamardCode n x v) := by
  apply boolToZMod2_injective
  rw [boolToZMod2_hadamardCode, boolToZMod2_xor, boolToZMod2_hadamardCode,
    boolToZMod2_hadamardCode, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boolToZMod2_xor, mul_add]

/-- `hadamardCode n` is `xor`-linear in the message `x`. -/
@[simp]
theorem hadamardCode_xor_msg (n : ℕ) (x x' u : Fin n → Bool) :
    hadamardCode n (fun j ↦ xor (x j) (x' j)) u =
      xor (hadamardCode n x u) (hadamardCode n x' u) := by
  apply boolToZMod2_injective
  rw [boolToZMod2_hadamardCode, boolToZMod2_xor, boolToZMod2_hadamardCode,
    boolToZMod2_hadamardCode, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boolToZMod2_xor, add_mul]

/-- Evaluating `hadamardCode n x` on the `i`-th standard basis vector recovers `x i`. -/
@[simp]
theorem hadamardCode_single (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    hadamardCode n x (fun j ↦ decide (j = i)) = x i := by
  apply boolToZMod2_injective
  rw [boolToZMod2_hadamardCode]
  have hterm (j : Fin n) :
      boolToZMod2 (x j) * boolToZMod2 (decide (j = i)) =
        if j = i then boolToZMod2 (x i) else 0 := by
    by_cases hj : j = i
    · subst hj
      simp [boolToZMod2]
    · simp [hj, boolToZMod2]
  simp [hterm]

/-- Distinct messages in `Fin n → Bool` map to codewords of `hadamardCode n` at exact Hamming
distance `2 ^ (n - 1)`. -/
theorem hammingDist_hadamardCode_ne {n : ℕ} {x x' : Fin n → Bool} (hxx' : x ≠ x') :
    hammingDist (hadamardCode n x) (hadamardCode n x') = 2 ^ (n - 1) := by
  obtain ⟨i₀, _⟩ : ∃ i : Fin n, x i ≠ x' i := Function.ne_iff.mp hxx'
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i₀.elim0)
  let e : (Fin n → Bool) → (Fin n → Bool) := fun u j ↦ xor (u j) (decide (j = i₀))
  have he_inv : Function.Involutive e := fun u ↦ by
    ext j
    dsimp only [e]
    cases u j <;> cases decide (j = i₀) <;> rfl
  let s₁ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun u ↦ hadamardCode n x u ≠ hadamardCode n x' u
  let s₀ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun u ↦ hadamardCode n x u = hadamardCode n x' u
  have hflip (u : Fin n → Bool) :
      (hadamardCode n x (e u) = hadamardCode n x' (e u)) ↔
        (hadamardCode n x u ≠ hadamardCode n x' u) := by
    have hx : hadamardCode n x (e u) = xor (hadamardCode n x u) (x i₀) := by simp [e]
    have hx' : hadamardCode n x' (e u) = xor (hadamardCode n x' u) (x' i₀) := by simp [e]
    rw [hx, hx']
    cases h1 : hadamardCode n x u <;> cases h2 : hadamardCode n x' u <;>
      cases h3 : x i₀ <;> cases h4 : x' i₀ <;> simp_all
  have hcard_eq : s₁.card = s₀.card := by
    refine Finset.card_nbij' e e ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hflip u).mpr hu
    · intro u hu
      simp only [Finset.mem_coe, s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hflip u).not.mpr (not_not.mpr hu)
    · intro u _; exact he_inv u
    · intro u _; exact he_inv u
  have hpart : s₁.card + s₀.card = Fintype.card (Fin n → Bool) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun u : Fin n → Bool ↦ hadamardCode n x u ≠ hadamardCode n x' u)
    simpa [s₁, s₀] using h
  have hcard_univ : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ']
  change s₁.card = 2 ^ (n - 1)
  omega

/-- Distinct messages in `Fin n → Bool` map to codewords of `hadamardCode n` at exact relative
Hamming distance `1 / 2`. -/
theorem relHammingDist_hadamardCode_ne {n : ℕ} {x x' : Fin n → Bool} (hxx' : x ≠ x') :
    relHammingDist (hadamardCode n x) (hadamardCode n x') = 1 / 2 := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hxx'
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i₀.elim0)
  rw [relHammingDist, hammingDist_hadamardCode_ne hxx']
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ']
  rw [hcard, hpow]
  have hpos : (0 : ℝ) < (2 ^ (n - 1) : ℝ) := by positivity
  push_cast
  field_simp [hpos.ne']

/-- The encoding map `hadamardCode n` is injective for every `n : ℕ`. -/
theorem hadamardCode_injective (n : ℕ) : Function.Injective (hadamardCode n) := by
  intro x x' h
  ext i
  have hi := congr_fun h (fun j ↦ decide (j = i))
  simpa using hi

/-- The uniform probability mass function on `Fin n → Bool`. -/
noncomputable def uniformFinBoolPMF (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun _ : Fin n → Bool ↦ (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · simp [Fintype.card_pi, Fintype.card_bool]
    · exact ENNReal.natCast_ne_top _)

/-- Pointwise mass of `PaperLib.uniformFinBoolPMF`. -/
@[simp]
theorem uniformFinBoolPMF_apply (n : ℕ) (u : Fin n → Bool) :
    uniformFinBoolPMF n u = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [uniformFinBoolPMF, Fintype.card_pi, Fintype.card_bool]

/-- Explicit non-adaptive $2$-query local decoder for the `i`-th message bit of `hadamardCode n`:
samples `u` uniformly in `Fin n → Bool`, queries `(u, u ⊕ eᵢ)`, and outputs `y(u) ⊕ y(u ⊕ eᵢ)`. -/
noncomputable def hadamardDecoder (n : ℕ) (i : Fin n) :
    NonAdaptiveTwoQueryDecoder (Fin n → Bool) Bool Bool where
  pairDist := (uniformFinBoolPMF n).map fun u ↦ (some u, some fun j ↦ xor (u j) (decide (j = i)))
  outputDist _ _ a₁ a₂ := PMF.pure (xor a₁ a₂)

private lemma hadamardDecoder_evalPMF_eq (n : ℕ) (i : Fin n)
    (y : (Fin n → Bool) → Bool) (b : Bool) :
    (hadamardDecoder n i).evalPMF y b =
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun u : Fin n → Bool ↦
          xor (y u) (y fun j ↦ xor (u j) (decide (j = i))) = b).card : ℝ≥0∞) := by
  classical
  simp only [hadamardDecoder, NonAdaptiveTwoQueryDecoder.evalPMF, PMF.bind_map, Function.comp_def,
    PMF.bind_apply, uniformFinBoolPMF_apply, PMF.pure_apply, Option.elim_some]
  rw [tsum_fintype, ← Finset.mul_sum, Finset.card_filter]
  congr 1; push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases heq : xor (y u) (y fun j ↦ xor (u j) (decide (j = i))) = b
  · simp [heq]
  · simp [heq, Ne.symm heq]

/-- Lower bound on the success probability of `hadamardDecoder n i` on any received word `y`. -/
theorem hadamardDecoder_evalPMF_lower (n : ℕ) (i : Fin n)
    (x : Fin n → Bool) (y : (Fin n → Bool) → Bool) :
    1 - 2 * relHammingDist y (hadamardCode n x) ≤
      ((hadamardDecoder n i).evalPMF y (x i)).toReal := by
  classical
  let uPlus : (Fin n → Bool) → (Fin n → Bool) := fun u j ↦ xor (u j) (decide (j = i))
  have huPlus_inv : Function.Involutive uPlus := fun u ↦ by
    ext j; dsimp only [uPlus]; cases u j <;> cases decide (j = i) <;> rfl
  let good : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ xor (y u) (y (uPlus u)) = x i
  let badOut : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ xor (y u) (y (uPlus u)) ≠ x i
  let bad1 : Finset (Fin n → Bool) := Finset.univ.filter fun u ↦ y u ≠ hadamardCode n x u
  let bad2 : Finset (Fin n → Bool) :=
    Finset.univ.filter fun u ↦ y (uPlus u) ≠ hadamardCode n x (uPlus u)
  have hbad2_card : bad2.card = bad1.card := by
    refine Finset.card_nbij' uPlus uPlus ?_ ?_ (fun u _ ↦ huPlus_inv u) (fun u _ ↦ huPlus_inv u)
    · intro u hu; simpa [bad2, bad1] using hu
    · intro u hu; simpa [bad2, bad1, huPlus_inv u] using hu
  have hsub : badOut ⊆ bad1 ∪ bad2 := by
    intro u hu
    simp only [badOut, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_contra hnot
    simp only [Finset.mem_union, bad1, bad2, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_not] at hnot
    apply hu
    rw [hnot.1, hnot.2]
    have hlin := hadamardCode_xor n x u (fun j ↦ decide (j = i))
    have hcomp : (fun j ↦ xor (u j) (decide (j = i))) = uPlus u := by rfl
    rw [hcomp] at hlin
    rw [hlin, hadamardCode_single]
    cases hadamardCode n x u <;> cases x i <;> simp
  have hbad_le : badOut.card ≤ 2 * hammingDist y (hadamardCode n x) := by
    calc
      badOut.card ≤ (bad1 ∪ bad2).card := Finset.card_le_card hsub
      _ ≤ bad1.card + bad2.card := Finset.card_union_le _ _
      _ = 2 * bad1.card := by omega
      _ = 2 * hammingDist y (hadamardCode n x) := by rfl
  have hpart : good.card + badOut.card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun u : Fin n → Bool ↦ xor (y u) (y (uPlus u)) = x i)
    simpa [good, badOut, Fintype.card_pi, Fintype.card_bool] using h
  have hgood_real : (2 ^ n : ℝ) - 2 * (hammingDist y (hadamardCode n x) : ℝ) ≤ (good.card : ℝ) := by
    have h1 : (good.card : ℝ) + (badOut.card : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hpart
    have h2 : (badOut.card : ℝ) ≤ 2 * (hammingDist y (hadamardCode n x) : ℝ) := by
      exact_mod_cast hbad_le
    linarith
  have heval : ((hadamardDecoder n i).evalPMF y (x i)).toReal = (good.card : ℝ) / (2 ^ n : ℝ) := by
    rw [hadamardDecoder_evalPMF_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_mul_eq_div]
    push_cast; rfl
  have hcard_univ : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [heval, relHammingDist, hcard_univ, le_div_iff₀ hpos]
  calc
    (1 - 2 * ((hammingDist y (hadamardCode n x) : ℝ) / (2 ^ n : ℝ))) * (2 ^ n : ℝ)
        = (2 ^ n : ℝ) - 2 * (hammingDist y (hadamardCode n x) : ℝ) := by field_simp [hpos.ne']
    _ ≤ (good.card : ℝ) := hgood_real

/-- On an uncorrupted codeword `hadamardCode n x`, `hadamardDecoder n i` succeeds with
probability `1`. -/
theorem hadamardDecoder_evalPMF_self (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    ((hadamardDecoder n i).evalPMF (hadamardCode n x) (x i)).toReal = 1 := by
  have hle : ((hadamardDecoder n i).evalPMF (hadamardCode n x) (x i)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (((hadamardDecoder n i).evalPMF _).coe_le_one _)
  have hge := hadamardDecoder_evalPMF_lower n i x (hadamardCode n x)
  rw [relHammingDist_self] at hge
  linarith

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a non-adaptive $2$-query `(δ, 1 - 2 * δ)`
locally decodable code. -/
theorem isNonAdaptiveTwoQueryLDC_hadamardCode (n : ℕ) (δ : ℝ) :
    IsNonAdaptiveTwoQueryLDC (hadamardCode n) δ (1 - 2 * δ) :=
  ⟨hadamardDecoder n, fun x y hy i ↦ by linarith [hadamardDecoder_evalPMF_lower n i x y]⟩

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a non-adaptive `(2, δ, 1 - 2 * δ)`-LDC. -/
theorem isNonAdaptiveLDC_hadamardCode (n : ℕ) (δ : ℝ) :
    IsNonAdaptiveLDC (hadamardCode n) 2 δ (1 - 2 * δ) :=
  (isNonAdaptiveTwoQueryLDC_hadamardCode n δ).isNonAdaptiveLDC

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a `(2, δ, 1 - 2 * δ)`-LDC. -/
theorem isLDC_hadamardCode (n : ℕ) (δ : ℝ) : IsLDC (hadamardCode n) 2 δ (1 - 2 * δ) :=
  (isNonAdaptiveTwoQueryLDC_hadamardCode n δ).isLDC

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a strong `(2, δ, 1 - 2 * δ, 1)`-RLDC. -/
theorem isStrongRLDC_hadamardCode (n : ℕ) (δ : ℝ) :
    IsStrongRLDC (hadamardCode n) 2 δ (1 - 2 * δ) 1 := by
  refine isStrongRLDC_of_hasDecodersLDC
    (dec := fun i ↦ (hadamardDecoder n i).toLocalDecoder) ?_ ?_
  · intro x y hy i
    rw [NonAdaptiveTwoQueryDecoder.evalPMF_toLocalDecoder]
    linarith [hadamardDecoder_evalPMF_lower n i x y]
  · intro x i
    rw [NonAdaptiveTwoQueryDecoder.evalPMF_toLocalDecoder]
    exact hadamardDecoder_evalPMF_self n i x

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a weak `(2, δ, 1 - 2 * δ)`-RLDC. -/
theorem isWeakRLDC_hadamardCode (n : ℕ) (δ : ℝ) : IsWeakRLDC (hadamardCode n) 2 δ (1 - 2 * δ) :=
  (isStrongRLDC_hadamardCode n δ).isWeakRLDC

/-- For every `n : ℕ` and `δ : ℝ`, `hadamardCode n` is a weak `(2, δ, 1 - 2 * δ)`-RLDC with the
unique-ball guarantee. -/
theorem isWeakRLDCWithUnique_hadamardCode (n : ℕ) (δ : ℝ) :
    IsWeakRLDCWithUnique (hadamardCode n) 2 δ (1 - 2 * δ) :=
  (isWeakRLDC_hadamardCode n δ).isWeakRLDCWithUnique

/-- Non-vacuity witness on `hadamardCode n` for any `n : ℕ` and any `0 < δ < 1 / 4`: the code
simultaneously satisfies `IsLDC`, `IsNonAdaptiveTwoQueryLDC`, `IsWeakRLDC`, `IsStrongRLDC` (with
`ρ = 1`), and `IsWeakRLDCWithUnique` with nontrivial success probability `α = 1 - 2 * δ > 1 / 2`
and unique-decoding separation `2 * δ < relHammingDist (hadamardCode n x) (hadamardCode n x')`. -/
private theorem exists_gt_half_hadamardCode_witness (n : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4)
    :
    ∃ α : ℝ, 0 < δ ∧ 1 / 2 < α ∧
      IsLDC (hadamardCode n) 2 δ α ∧
      IsNonAdaptiveTwoQueryLDC (hadamardCode n) δ α ∧
      IsWeakRLDC (hadamardCode n) 2 δ α ∧
      IsStrongRLDC (hadamardCode n) 2 δ α 1 ∧
      IsWeakRLDCWithUnique (hadamardCode n) 2 δ α ∧
      ∀ x x', hadamardCode n x ≠ hadamardCode n x' →
        2 * δ < relHammingDist (hadamardCode n x) (hadamardCode n x') := by
  refine ⟨1 - 2 * δ, hδ₀, by linarith, isLDC_hadamardCode n δ,
    isNonAdaptiveTwoQueryLDC_hadamardCode n δ, isWeakRLDC_hadamardCode n δ,
    isStrongRLDC_hadamardCode n δ, isWeakRLDCWithUnique_hadamardCode n δ, ?_⟩
  intro x x' hne
  have hxx' : x ≠ x' := fun h ↦ hne (congrArg (hadamardCode n) h)
  rw [relHammingDist_hadamardCode_ne hxx']
  linarith

end HadamardCode

end PaperLib
