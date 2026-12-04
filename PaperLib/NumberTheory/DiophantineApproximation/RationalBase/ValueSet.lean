module

public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.NumberTheory.DiophantineApproximation.RationalBase.Basic

import PaperLib.NumberTheory.DiophantineApproximation.RationalBase.Odometer
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Rational-Base Value Sets, Canonical Rational Expansions, and Non-Regularity

This module develops the value set $N_{p/q} = \mathrm{eval}_{p, q}(\{0, \dots, p - 1\}^*)$ of
all rational numbers representable in rational base $p / q$ ($0 < q < p$), canonical
leading-zero-free representations `PaperLib.RationalBase.repQ` on $N_{p/q}$, closure under
addition, finiteness on bounded intervals, ultimate density of $q^{-k}$-denominators, difference
density in $(0, \infty)$, and a rational-base pumping theorem ruling out regularity of infinite
padded languages with bounded $q$-power denominators.

## Main declarations

* `PaperLib.RationalBase.valueSet`: the set `Set.range (eval p q)` of rationals representable in
  base $p / q$, with membership and nonnegativity lemmas.
* `PaperLib.RationalBase.eq_of_isCanonical_of_eval_eq`,
  `PaperLib.RationalBase.trimZeros_eq_iff_eval_eq`: uniqueness of canonical expansions on
  `valueSet p q` under `Nat.Coprime p q`.
* `PaperLib.RationalBase.repQ`: canonical leading-zero-free representation of `x : ℚ` in base
  $p / q$, with `isCanonical_repQ`, `eval_repQ`, `eq_repQ_of_isCanonical_of_eval_eq`,
  `repQ_natCast`, `repQ_pow_div`, `repQ_basis`, and trailing-zero decomposition
  `exists_repQ_eq_append_nonzero_replicate_zero`.
* `PaperLib.RationalBase.digitAt`: least-significant-indexed digit extraction
  `digitAt p w i : Fin p` with leading-zero invariance.
* `PaperLib.RationalBase.add_mem_valueSet`, `PaperLib.RationalBase.nsmul_mem_valueSet`: closure of
  `valueSet p q` under addition and natural-number scaling via carry-bounded right-to-left
  normalization.
* `PaperLib.RationalBase.finite_valueSet_inter_Iio`,
  `PaperLib.RationalBase.finite_valueSet_inter_Ioo`: finiteness of bounded subsets of
  `valueSet p q`.
* `PaperLib.RationalBase.exists_bound_div_pow_mem_valueSet`,
  `PaperLib.RationalBase.exists_sub_mem_Ioo_of_mem_valueSet`: ultimate $q^k$-denominator coverage
  and density of differences in `valueSet p q`.
* `PaperLib.RationalBase.not_isRegular_padded_of_bdd_denom`: pumping theorem showing no infinite
  leading-zero-closed language with bounded $q$-power denominators is regular.

## References

* S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo 1 and rational base
  number systems*, Israel J. Math. **168** (2008), 53–91, `doi:10.1007/s11856-008-1056-4`.
-/

public section

namespace PaperLib.RationalBase

section ValueSetBasic

/-- The value set $N_{p/q} \subseteq \mathbb{Q}$ of all rational numbers admitting a finite
word representation over $\{0, \dots, p - 1\}$ in base $p / q$. -/
def valueSet (p q : ℕ) : Set ℚ :=
  Set.range (eval p q)

/-- Definitional unfolding of `PaperLib.RationalBase.valueSet`. -/
lemma valueSet_def (p q : ℕ) : valueSet p q = Set.range (eval p q) := by rfl

@[grind =]
theorem mem_valueSet_iff {p q : ℕ} {x : ℚ} :
    x ∈ valueSet p q ↔ ∃ w : List (Fin p), eval p q w = x := by rfl

/-- Every word evaluation `eval p q w` belongs to `valueSet p q`. -/
theorem eval_mem_valueSet (p q : ℕ) (w : List (Fin p)) : eval p q w ∈ valueSet p q :=
  ⟨w, rfl⟩

/-- `0` belongs to `valueSet p q`. -/
theorem zero_mem_valueSet (p q : ℕ) : (0 : ℚ) ∈ valueSet p q :=
  ⟨[], eval_nil p q⟩

/-- Every element of `valueSet p q` is nonnegative. -/
theorem nonneg_of_mem_valueSet {p q : ℕ} {x : ℚ} (hx : x ∈ valueSet p q) : 0 ≤ x := by
  obtain ⟨w, rfl⟩ := hx
  exact eval_nonneg p q w

/-- Every natural number belongs to `valueSet p q` whenever `0 < q < p`. -/
theorem natCast_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) (n : ℕ) :
    (n : ℚ) ∈ valueSet p q :=
  ⟨rep p q n, eval_rep hq hpq n⟩

/-- `1` belongs to `valueSet p q` whenever `0 < q < p`. -/
theorem one_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) : (1 : ℚ) ∈ valueSet p q := by
  simpa using natCast_mem_valueSet hq hpq 1

/-- Every nonnegative power `(p / q) ^ i` belongs to `valueSet p q` when `0 < q < p`. -/
theorem pow_div_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) (i : ℕ) :
    ((p : ℚ) / q) ^ i ∈ valueSet p q := by
  refine ⟨⟨q, hpq⟩ :: List.replicate i ⟨0, by omega⟩, ?_⟩
  have hzero : eval p q (List.replicate i ⟨0, by omega⟩) = 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, eval_zero_cons _ _ _ rfl, ih]
  rw [eval_cons, List.length_replicate, hzero, add_zero]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp [hq0]

/-- Every basis element `q⁻¹ * (p / q) ^ i = eval p q (1 :: 0^i)` belongs to `valueSet p q`
when `0 < q < p`. -/
theorem basis_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) (i : ℕ) :
    (1 / (q : ℚ)) * ((p : ℚ) / q) ^ i ∈ valueSet p q := by
  refine ⟨⟨1, by omega⟩ :: List.replicate i ⟨0, by omega⟩, ?_⟩
  have hzero : eval p q (List.replicate i ⟨0, by omega⟩) = 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, eval_zero_cons _ _ _ rfl, ih]
  rw [eval_cons, List.length_replicate, hzero, add_zero]
  simp

/-- Every element of `valueSet p q` (`0 < q`) has the form `m / q ^ k` for some `m, k : ℕ`. -/
theorem exists_nat_div_pow_eq_of_mem_valueSet {p q : ℕ} (hq : 0 < q) {x : ℚ}
    (hx : x ∈ valueSet p q) :
    ∃ m k : ℕ, x = (m : ℚ) / (q : ℚ) ^ k := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨scaledEval p q w, w.length, eval_eq_div_pow p hq w⟩

end ValueSetBasic

section UniquenessAndRepQ

private theorem eq_of_isCanonical_of_eval_eq_aux {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) :
    ∀ (n : ℕ) (u v : List (Fin p)), u.length + v.length = n →
      IsCanonical u → IsCanonical v → eval p q u = eval p q v → u = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen hu hv huv
    rcases List.eq_nil_or_concat u with rfl | ⟨u', a, hu_eq⟩
    · rcases v with _ | ⟨d, v'⟩
      · rfl
      · have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
        have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr (hq.trans hpq)
        have hpos : 0 < eval p q (d :: v') :=
          lt_of_lt_of_le (by positivity)
            (eval_ge_of_isCanonical hq (List.cons_ne_nil d v') hv)
        rw [eval_nil] at huv
        exact False.elim (hpos.ne huv)
    · rw [List.concat_eq_append] at hu_eq
      subst hu_eq
      rcases List.eq_nil_or_concat v with rfl | ⟨v', b, hv_eq⟩
      · have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
        have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr (hq.trans hpq)
        have hpos : 0 < eval p q (u' ++ [a]) :=
          lt_of_lt_of_le (by positivity)
            (eval_ge_of_isCanonical hq (List.append_ne_nil_of_right_ne_nil _ (by simp)) hu)
        rw [eval_nil] at huv
        exact False.elim (hpos.ne' huv)
      · rw [List.concat_eq_append] at hv_eq
        subst hv_eq
        suffices hstep : ∀ (x y : List (Fin p)) (c d : Fin p),
            x.length ≤ y.length →
            x.length + 1 + (y.length + 1) = n →
            IsCanonical (x ++ [c]) → IsCanonical (y ++ [d]) →
            eval p q (x ++ [c]) = eval p q (y ++ [d]) → x ++ [c] = y ++ [d] by
          rcases le_total u'.length v'.length with hle | hle
          · exact hstep u' v' a b hle (by simpa using hlen) hu hv huv
          · exact (hstep v' u' b a hle (by simpa [add_comm] using hlen) hv hu huv.symm).symm
        intro x y c d hxy hlen' hx hy hxy_eval
        have hp0 : 0 < p := hq.trans hpq
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        have hse : scaledEval p q (x ++ [c]) * q ^ (y.length - x.length) =
            scaledEval p q (y ++ [d]) := by
          have h1 := cast_scaledEval_eq_pow_mul_eval p hq (x ++ [c])
          have h2 := cast_scaledEval_eq_pow_mul_eval p hq (y ++ [d])
          rw [List.length_append, List.length_singleton] at h1 h2
          rw [hxy_eval] at h1
          have hpow : (q : ℚ) ^ (y.length + 1) =
              (q : ℚ) ^ (x.length + 1) * (q : ℚ) ^ (y.length - x.length) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow] at h2
          have hcast : ((scaledEval p q (x ++ [c]) * q ^ (y.length - x.length) : ℕ) : ℚ) =
              ((scaledEval p q (y ++ [d]) : ℕ) : ℚ) := by
            push_cast
            calc (scaledEval p q (x ++ [c]) : ℚ) * (q : ℚ) ^ (y.length - x.length)
                = ((q : ℚ) ^ (x.length + 1) * eval p q (y ++ [d])) *
                    (q : ℚ) ^ (y.length - x.length) := by rw [h1]
              _ = (q : ℚ) ^ (x.length + 1) * (q : ℚ) ^ (y.length - x.length) *
                    eval p q (y ++ [d]) := by ring
              _ = (scaledEval p q (y ++ [d]) : ℚ) := h2.symm
          exact_mod_cast hcast
        rw [scaledEval_append_singleton, scaledEval_append_singleton] at hse
        have hpow_y : q ^ x.length * q ^ (y.length - x.length) = q ^ y.length := by
          rw [← pow_add, Nat.add_sub_of_le hxy]
        have hse' : p * (scaledEval p q x * q ^ (y.length - x.length)) + c.val * q ^ y.length =
            p * scaledEval p q y + d.val * q ^ y.length := by
          calc p * (scaledEval p q x * q ^ (y.length - x.length)) + c.val * q ^ y.length
              = p * (scaledEval p q x * q ^ (y.length - x.length)) +
                  c.val * (q ^ x.length * q ^ (y.length - x.length)) := by rw [hpow_y]
            _ = (p * scaledEval p q x + c.val * q ^ x.length) * q ^ (y.length - x.length) := by ring
            _ = p * scaledEval p q y + d.val * q ^ y.length := hse
        have hcd : c = d := by
          let _ : NeZero p := ⟨hp0.ne'⟩
          have hzmod : ((c.val : ZMod p) * (q : ZMod p) ^ y.length) =
              ((d.val : ZMod p) * (q : ZMod p) ^ y.length) := by
            have hcast := congrArg (Nat.cast : ℕ → ZMod p) hse'
            simpa [ZMod.natCast_self] using hcast
          have hu_q : IsUnit ((q : ZMod p) ^ y.length) :=
            (ZMod.unitOfCoprime q hcop.symm).isUnit.pow y.length
          have hcd_zmod : (c.val : ZMod p) = (d.val : ZMod p) := hu_q.mul_right_cancel hzmod
          have hval : c.val = d.val := by
            have hc' := congrArg ZMod.val hcd_zmod
            simpa [ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt d.isLt] using hc'
          exact Fin.ext hval
        rw [hcd] at hse'
        have hse_x : scaledEval p q x * q ^ (y.length - x.length) = scaledEval p q y :=
          Nat.eq_of_mul_eq_mul_left hp0 (by omega)
        have heval_xy : eval p q x = eval p q y := by
          rw [eval_eq_div_pow p hq x, eval_eq_div_pow p hq y]
          have hpowQ : (q : ℚ) ^ y.length =
              (q : ℚ) ^ x.length * (q : ℚ) ^ (y.length - x.length) := by
            rw [← pow_add, Nat.add_sub_of_le hxy]
          have hpow1 : (q : ℚ) ^ x.length ≠ 0 := pow_ne_zero _ hq0
          have hpow2 : (q : ℚ) ^ (y.length - x.length) ≠ 0 := pow_ne_zero _ hq0
          rw [hpowQ, ← hse_x]
          push_cast
          field_simp
        have hxy_eq : x = y := ih (x.length + y.length) (by omega) x y rfl
          hx.prefix hy.prefix heval_xy
        rw [hxy_eq, hcd]

/-- **Uniqueness of canonical rational-base expansions**: if `0 < q < p` and `Nat.Coprime p q`,
any two canonical words over `Fin p` with the same `eval p q` are equal. -/
theorem eq_of_isCanonical_of_eval_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {u v : List (Fin p)} (hu : IsCanonical u) (hv : IsCanonical v)
    (huv : eval p q u = eval p q v) : u = v :=
  eq_of_isCanonical_of_eval_eq_aux hq hpq hcop (u.length + v.length) u v rfl hu hv huv

/-- Under `0 < q < p` and `Nat.Coprime p q`, two words have the same `eval p q` if and only if
their leading-zero trims coincide. -/
theorem trimZeros_eq_iff_eval_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (u v : List (Fin p)) :
    trimZeros u = trimZeros v ↔ eval p q u = eval p q v := by
  refine ⟨fun h ↦ by rw [← eval_trimZeros p q u, h, eval_trimZeros], fun h ↦ ?_⟩
  exact eq_of_isCanonical_of_eval_eq hq hpq hcop (isCanonical_trimZeros u)
    (isCanonical_trimZeros v) (by simpa [eval_trimZeros] using h)

/-- For `0 < q`, a word evaluates to `0` if and only if its leading-zero trim is `[]`. -/
theorem eval_eq_zero_iff_trimZeros_eq_nil {p q : ℕ} (hq : 0 < q) (w : List (Fin p)) :
    eval p q w = 0 ↔ trimZeros w = [] := by
  constructor
  · intro hw
    by_contra hne
    obtain ⟨d, _, _⟩ := List.exists_cons_of_ne_nil hne
    have _hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
    have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr d.pos
    have hpos : 0 < eval p q (trimZeros w) :=
      lt_of_lt_of_le (by positivity)
        (eval_ge_of_isCanonical hq hne (isCanonical_trimZeros w))
    rw [eval_trimZeros, hw] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    rw [← eval_trimZeros, h, eval_nil]

/-- Canonical leading-zero-free rational-base-$p/q$ word representing `x : ℚ` (defined as `[]`
when `x ∉ valueSet p q`). -/
noncomputable def repQ (p q : ℕ) (x : ℚ) : List (Fin p) :=
  let _ := Classical.propDecidable
  if h : x ∈ valueSet p q then trimZeros (Classical.choose (mem_valueSet_iff.mp h)) else []

/-- Definitional unfolding of `PaperLib.RationalBase.repQ`. -/
lemma repQ_def (p q : ℕ) (x : ℚ) :
    repQ p q x =
      let _ := Classical.propDecidable
      if h : x ∈ valueSet p q then
        trimZeros (Classical.choose (mem_valueSet_iff.mp h))
      else [] := by rfl

/-- `repQ p q x` is always a canonical word. -/
@[simp]
theorem isCanonical_repQ (p q : ℕ) (x : ℚ) : IsCanonical (repQ p q x) := by
  classical
  rw [repQ_def]
  split_ifs
  · exact isCanonical_trimZeros _
  · exact isCanonical_nil p

/-- Evaluating `repQ p q x` recovers `x` for every `x ∈ valueSet p q`. -/
theorem eval_repQ {p q : ℕ} {x : ℚ} (hx : x ∈ valueSet p q) :
    eval p q (repQ p q x) = x := by
  classical
  rw [repQ_def, dite_eq_left hx, eval_trimZeros]
  exact Classical.choose_spec (mem_valueSet_iff.mp hx)

/-- Under `0 < q < p` and `Nat.Coprime p q`, any canonical word evaluating to `x` equals
`repQ p q x`. -/
theorem eq_repQ_of_isCanonical_of_eval_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {w : List (Fin p)} (hc : IsCanonical w) {x : ℚ}
    (hw : eval p q w = x) : w = repQ p q x := by
  have hx : x ∈ valueSet p q := ⟨w, hw⟩
  exact eq_of_isCanonical_of_eval_eq hq hpq hcop hc (isCanonical_repQ p q x)
    (hw.trans (eval_repQ hx).symm)

/-- Under `0 < q < p` and `Nat.Coprime p q`, trimming leading zeros of any word `w` yields
`repQ p q (eval p q w)`. -/
theorem trimZeros_eq_repQ {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (w : List (Fin p)) :
    trimZeros w = repQ p q (eval p q w) :=
  eq_repQ_of_isCanonical_of_eval_eq hq hpq hcop (isCanonical_trimZeros w)
    (eval_trimZeros p q w)

/-- `repQ p q 0 = []` whenever `0 < q`. -/
@[simp]
theorem repQ_zero {p q : ℕ} (hq : 0 < q) : repQ p q 0 = [] := by
  classical
  rw [repQ_def, dite_eq_left (zero_mem_valueSet p q)]
  exact (eval_eq_zero_iff_trimZeros_eq_nil hq _).mp
    (Classical.choose_spec (mem_valueSet_iff.mp (zero_mem_valueSet p q)))

/-- For `0 < q` and `x ∈ valueSet p q`, `repQ p q x = []` if and only if `x = 0`. -/
theorem repQ_eq_nil_iff {p q : ℕ} (hq : 0 < q) {x : ℚ} (hx : x ∈ valueSet p q) :
    repQ p q x = [] ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ repQ_zero hq⟩
  rw [← eval_repQ hx, h, eval_nil]

/-- On natural numbers, `repQ p q (n : ℚ)` agrees with `rep p q n`. -/
theorem repQ_natCast {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hcop : Nat.Coprime p q) (n : ℕ) :
    repQ p q (n : ℚ) = rep p q n :=
  (eq_repQ_of_isCanonical_of_eval_eq hq hpq hcop (isCanonical_rep p q n)
    (eval_rep hq hpq n)).symm

/-- Canonical representation of `(p / q) ^ i` is `[q] ++ replicate i 0`. -/
theorem repQ_pow_div {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hcop : Nat.Coprime p q) (i : ℕ) :
    repQ p q (((p : ℚ) / q) ^ i) = ⟨q, hpq⟩ :: List.replicate i ⟨0, by omega⟩ := by
  refine (eq_repQ_of_isCanonical_of_eval_eq hq hpq hcop
    ((isCanonical_cons _ _).mpr hq.ne') ?_).symm
  have hzero : eval p q (List.replicate i ⟨0, by omega⟩) = 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, eval_zero_cons _ _ _ rfl, ih]
  rw [eval_cons, List.length_replicate, hzero, add_zero]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp [hq0]

/-- Canonical representation of the basis element `q⁻¹ * (p / q) ^ i` is `[1] ++ replicate i 0`. -/
theorem repQ_basis {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hcop : Nat.Coprime p q) (i : ℕ) :
    repQ p q ((1 / (q : ℚ)) * ((p : ℚ) / q) ^ i) =
      ⟨1, by omega⟩ :: List.replicate i ⟨0, by omega⟩ := by
  refine (eq_repQ_of_isCanonical_of_eval_eq hq hpq hcop
    ((isCanonical_cons _ _).mpr Nat.one_ne_zero) ?_).symm
  have hzero : eval p q (List.replicate i ⟨0, by omega⟩) = 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, eval_zero_cons _ _ _ rfl, ih]
  rw [eval_cons, List.length_replicate, hzero, add_zero]
  simp

/-- `repQ p q` is injective on `valueSet p q`. -/
theorem repQ_injective_on {p q : ℕ} : Set.InjOn (repQ p q) (valueSet p q) := by
  intro x hx y hy hxy
  rw [← eval_repQ hx, ← eval_repQ hy, hxy]

/-- Appending `i` trailing zeros to a word multiplies its evaluation by `(p / q) ^ i`. -/
theorem eval_append_replicate_zero {p : ℕ} (hp : 0 < p) (q : ℕ) (w : List (Fin p)) (i : ℕ) :
    eval p q (w ++ List.replicate i ⟨0, hp⟩) = eval p q w * ((p : ℚ) / q) ^ i := by
  have hzero : eval p q (List.replicate i ⟨0, hp⟩) = 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [List.replicate_succ, eval_zero_cons _ _ _ rfl, ih]
  rw [eval_append, List.length_replicate, hzero, add_zero, mul_comm]

/-- Every positive `x ∈ valueSet p q` (`0 < q < p`) has a unique decomposition
`repQ p q x = u ++ [a] ++ replicate i 0` with `a.val ≠ 0`. -/
theorem exists_repQ_eq_append_nonzero_replicate_zero {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {x : ℚ} (hx : x ∈ valueSet p q) (hx0 : x ≠ 0) :
    ∃ (u : List (Fin p)) (a : Fin p) (i : ℕ),
      a.val ≠ 0 ∧ repQ p q x = u ++ [a] ++ List.replicate i ⟨0, hq.trans hpq⟩ := by
  have hp0 : 0 < p := hq.trans hpq
  have hne : repQ p q x ≠ [] := mt (repQ_eq_nil_iff hq hx).mp hx0
  suffices h : ∀ (w : List (Fin p)), w ≠ [] → IsCanonical w →
      ∃ (u : List (Fin p)) (a : Fin p) (i : ℕ),
        a.val ≠ 0 ∧ w = u ++ [a] ++ List.replicate i ⟨0, hp0⟩ from
    h (repQ p q x) hne (isCanonical_repQ p q x)
  intro w hw hcan
  induction w using List.reverseRecOn with
  | nil => exact False.elim (hw rfl)
  | append_singleton w' d ih =>
    by_cases hd : d.val = 0
    · have hw' : w' ≠ [] := by
        rintro rfl
        rw [List.nil_append, isCanonical_cons] at hcan
        exact hcan hd
      obtain ⟨u, a, i, ha, rfl⟩ := ih hw' hcan.prefix
      have hd0 : d = ⟨0, hp0⟩ := Fin.ext hd
      refine ⟨u, a, i + 1, ha, ?_⟩
      rw [hd0, List.replicate_succ']
      simp only [List.append_assoc]
    · exact ⟨w', d, 0, hd, by simp⟩

/-- When `repQ p q x = u ++ [a] ++ replicate i 0` with `a.val ≠ 0`, `i` is the maximum exponent
`j : ℕ` such that `x * ((p : ℚ) / q)⁻¹ ^ j ∈ valueSet p q`. -/
theorem pow_inv_mem_valueSet_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {x : ℚ} (hx : x ∈ valueSet p q)
    {u : List (Fin p)} {a : Fin p} {i : ℕ} (ha : a.val ≠ 0)
    (hrep : repQ p q x = u ++ [a] ++ List.replicate i ⟨0, hq.trans hpq⟩) (j : ℕ) :
    x * ((p : ℚ) / q)⁻¹ ^ j ∈ valueSet p q ↔ j ≤ i := by
  have hp0 : 0 < p := hq.trans hpq
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpq0 : (p : ℚ) / q ≠ 0 := div_ne_zero hpQ hqQ
  have hx_eq : x = eval p q (u ++ [a]) * ((p : ℚ) / q) ^ i := by
    rw [← eval_repQ hx, hrep, eval_append_replicate_zero hp0]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hij
    rw [not_le] at hij
    have hpow_i : ((p : ℚ) / q) ^ i ≠ 0 := pow_ne_zero i hpq0
    have hpow_ji : ((p : ℚ) / q) ^ (j - i) ≠ 0 := pow_ne_zero (j - i) hpq0
    have hinv_j : ((p : ℚ) / q)⁻¹ ^ j =
        (((p : ℚ) / q) ^ i)⁻¹ * (((p : ℚ) / q) ^ (j - i))⁻¹ := by
      conv_lhs => rw [show j = i + (j - i) by omega]
      rw [pow_add, inv_pow, inv_pow]
    have hpow_j : ((p : ℚ) / q) ^ j =
        ((p : ℚ) / q) ^ i * ((p : ℚ) / q) ^ (j - i) := by
      conv_lhs => rw [show j = i + (j - i) by omega]
      rw [pow_add]
    have hev : eval p q (w ++ List.replicate j ⟨0, hp0⟩) = eval p q (repQ p q x) := by
      rw [eval_append_replicate_zero hp0, hw, eval_repQ hx, hx_eq, hinv_j, hpow_j]
      calc eval p q (u ++ [a]) * ((p : ℚ) / q) ^ i *
            ((((p : ℚ) / q) ^ i)⁻¹ * (((p : ℚ) / q) ^ (j - i))⁻¹) *
            (((p : ℚ) / q) ^ i * ((p : ℚ) / q) ^ (j - i))
          = eval p q (u ++ [a]) * (((p : ℚ) / q) ^ i * (((p : ℚ) / q) ^ i)⁻¹) *
              ((((p : ℚ) / q) ^ (j - i))⁻¹ * ((p : ℚ) / q) ^ (j - i)) *
              ((p : ℚ) / q) ^ i := by ring
        _ = eval p q (u ++ [a]) * ((p : ℚ) / q) ^ i := by
              rw [mul_inv_cancel₀ hpow_i, inv_mul_cancel₀ hpow_ji, mul_one, mul_one]
    have htrim : trimZeros (w ++ List.replicate j ⟨0, hp0⟩) = repQ p q x :=
      (trimZeros_eq_iff_eval_eq hq hpq hcop _ _).mpr hev |>.trans
        (trimZeros_eq_self_iff.mpr (isCanonical_repQ p q x))
    have htw_ne : trimZeros w ≠ [] := by
      intro hnil
      have h0 : eval p q (w ++ List.replicate j ⟨0, hp0⟩) = 0 := by
        rw [eval_append_replicate_zero hp0, ← eval_trimZeros p q w, hnil, eval_nil, zero_mul]
      rw [h0] at hev
      have hx0 : x = 0 := by rw [← eval_repQ hx, ← hev]
      rw [hx0, repQ_zero hq] at hrep
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (by simp)) _ hrep.symm
    have htrim_app : trimZeros (w ++ List.replicate j ⟨0, hp0⟩) =
        trimZeros w ++ List.replicate j ⟨0, hp0⟩ := by
      have hev_eq : eval p q (w ++ List.replicate j ⟨0, hp0⟩) =
          eval p q (trimZeros w ++ List.replicate j ⟨0, hp0⟩) := by
        rw [eval_append, eval_append, eval_trimZeros]
      exact ((trimZeros_eq_iff_eval_eq hq hpq hcop _ _).mpr hev_eq).trans
        (trimZeros_append_of_ne_zero htw_ne (isCanonical_trimZeros w) _)
    rw [htrim_app, hrep] at htrim
    have hget := congrArg (fun l : List (Fin p) ↦ l.reverse[i]?) htrim
    have hr1 : (trimZeros w ++ List.replicate j (⟨0, hp0⟩ : Fin p)).reverse[i]? =
        some ⟨0, hp0⟩ := by
      rw [List.reverse_append, List.reverse_replicate,
        List.getElem?_append_left (by rw [List.length_replicate]; exact hij)]
      simp [hij]
    have hr2 : (u ++ [a] ++ List.replicate i (⟨0, hp0⟩ : Fin p)).reverse[i]? =
        some a := by
      rw [List.reverse_append, List.reverse_replicate,
        List.getElem?_append_right (by rw [List.length_replicate]),
        List.length_replicate, Nat.sub_self,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.getElem?_cons_zero]
    rw [hr1, hr2] at hget
    injection hget with ha0
    exact ha (congrArg Fin.val ha0).symm
  · intro hji
    refine ⟨u ++ [a] ++ List.replicate (i - j) ⟨0, hp0⟩, ?_⟩
    have hpow_j : ((p : ℚ) / q) ^ j ≠ 0 := pow_ne_zero j hpq0
    have hi_split : ((p : ℚ) / q) ^ i = ((p : ℚ) / q) ^ (i - j) * ((p : ℚ) / q) ^ j := by
      conv_lhs => rw [show i = (i - j) + j by omega]
      rw [pow_add]
    rw [eval_append_replicate_zero hp0, hx_eq, hi_split, inv_pow]
    calc eval p q (u ++ [a]) * ((p : ℚ) / q) ^ (i - j)
        = eval p q (u ++ [a]) * ((p : ℚ) / q) ^ (i - j) *
            (((p : ℚ) / q) ^ j * (((p : ℚ) / q) ^ j)⁻¹) := by
              rw [mul_inv_cancel₀ hpow_j, mul_one]
      _ = eval p q (u ++ [a]) * (((p : ℚ) / q) ^ (i - j) * ((p : ℚ) / q) ^ j) *
            (((p : ℚ) / q) ^ j)⁻¹ := by ring

end UniquenessAndRepQ

section DigitAt

/-- Digit at least-significant-first position `i : ℕ` in word `w : List (Fin p)` (returning `0`
when `w.length ≤ i`) for `0 < p`. -/
@[expose]
def digitAt (p : ℕ) (hp : 0 < p) (w : List (Fin p)) (i : ℕ) : Fin p :=
  w.reverse[i]?.getD ⟨0, hp⟩

/-- Definitional unfolding of `PaperLib.RationalBase.digitAt`. -/
lemma digitAt_def (p : ℕ) (hp : 0 < p) (w : List (Fin p)) (i : ℕ) :
    digitAt p hp w i = w.reverse[i]?.getD ⟨0, hp⟩ := rfl

@[simp]
theorem digitAt_nil {p : ℕ} (hp : 0 < p) (i : ℕ) :
    digitAt p hp [] i = ⟨0, hp⟩ := by
  simp [digitAt_def]

/-- Prepending leading zeros on the left does not change `digitAt p hp w i`. -/
@[simp]
theorem digitAt_zero_cons {p : ℕ} (hp : 0 < p) (d : Fin p) (hd : d.val = 0)
    (w : List (Fin p)) (i : ℕ) :
    digitAt p hp (d :: w) i = digitAt p hp w i := by
  rw [digitAt_def, digitAt_def, List.reverse_cons]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hi)]
  · rw [not_lt] at hi
    rw [List.getElem?_append_right (by rw [List.length_reverse]; exact hi), List.length_reverse]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_eq_none (by rw [List.length_reverse])]
      exact Fin.ext hd
    · have hge : ([d] : List (Fin p)).length ≤ i - w.length := by
        rw [List.length_singleton]
        omega
      rw [List.getElem?_eq_none hge,
        List.getElem?_eq_none (by rw [List.length_reverse]; exact hi)]

/-- Prepending `m` leading zeros does not change `digitAt`. -/
@[simp]
theorem digitAt_replicate_zero_append {p : ℕ} (hp : 0 < p) (m : ℕ) (w : List (Fin p)) (i : ℕ) :
    digitAt p hp (List.replicate m ⟨0, hp⟩ ++ w) i = digitAt p hp w i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, digitAt_zero_cons hp _ rfl, ih]

/-- Trimming leading zeros does not change `digitAt`. -/
@[simp]
theorem digitAt_trimZeros {p : ℕ} (hp : 0 < p) (w : List (Fin p)) (i : ℕ) :
    digitAt p hp (trimZeros w) i = digitAt p hp w i := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · rw [trimZeros_cons_zero d hd u, digitAt_zero_cons hp d hd u i, ih]
    · rw [trimZeros_cons_of_ne_zero d hd u]

/-- For `w.length ≤ i`, `digitAt p hp w i` is `0`. -/
theorem digitAt_eq_zero_of_length_le {p : ℕ} (hp : 0 < p) {w : List (Fin p)} {i : ℕ}
    (hi : w.length ≤ i) : digitAt p hp w i = ⟨0, hp⟩ := by
  rw [digitAt_def, List.getElem?_eq_none (by rw [List.length_reverse]; exact hi)]
  rfl

/-- For `u ++ [a] ++ v` with `v.length = i`, `digitAt p hp (u ++ [a] ++ v) i = a`. -/
theorem digitAt_append_singleton_append {p : ℕ} (hp : 0 < p) (u : List (Fin p)) (a : Fin p)
    {v : List (Fin p)} {i : ℕ} (hv : v.length = i) :
    digitAt p hp (u ++ [a] ++ v) i = a := by
  rw [digitAt_def, List.reverse_append,
    List.getElem?_append_right (by rw [List.length_reverse, hv]),
    List.length_reverse, hv, Nat.sub_self,
    List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.getElem?_cons_zero]
  rfl

private lemma eq_of_length_eq_of_forall_digitAt_eq {p : ℕ} (hp : 0 < p) :
    ∀ (x y : List (Fin p)), x.length = y.length →
      (∀ i : ℕ, digitAt p hp x i = digitAt p hp y i) → x = y := by
  intro x
  induction x with
  | nil =>
    intro y hlen _
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a x' ih =>
    intro y hlen hdig
    rcases y with _ | ⟨b, y'⟩
    · simp at hlen
    · have hlen' : x'.length = y'.length := by simpa using hlen
      have h1 : digitAt p hp (a :: x') x'.length = a := by
        simpa using digitAt_append_singleton_append hp [] a (v := x') rfl
      have h2 : digitAt p hp (b :: y') x'.length = b := by
        simpa [hlen'] using digitAt_append_singleton_append hp [] b (v := y') rfl
      have hab : a = b := by
        have h0 := hdig x'.length
        rwa [h1, h2] at h0
      have hxy' : ∀ i : ℕ, digitAt p hp x' i = digitAt p hp y' i := by
        intro i
        by_cases hi : i < x'.length
        · have h_step := hdig i
          rw [digitAt_def, digitAt_def, List.reverse_cons, List.reverse_cons,
            List.getElem?_append_left (by rw [List.length_reverse]; exact hi),
            List.getElem?_append_left (by rw [List.length_reverse]; omega)] at h_step
          exact h_step
        · rw [not_lt] at hi
          rw [digitAt_eq_zero_of_length_le hp hi,
            digitAt_eq_zero_of_length_le hp (hlen' ▸ hi)]
      rw [hab, ih y' hlen' hxy']

/-- Two words with `digitAt p hp u i = digitAt p hp v i` for all `i : ℕ` have the same
`trimZeros`. -/
theorem trimZeros_eq_of_forall_digitAt_eq {p : ℕ} (hp : 0 < p) (u v : List (Fin p))
    (h : ∀ i : ℕ, digitAt p hp u i = digitAt p hp v i) : trimZeros u = trimZeros v := by
  set x := trimZeros u
  set y := trimZeros v
  have hx : IsCanonical x := isCanonical_trimZeros u
  have hy : IsCanonical y := isCanonical_trimZeros v
  have hdig : ∀ i : ℕ, digitAt p hp x i = digitAt p hp y i := fun i ↦ by
    simpa [x, y, digitAt_trimZeros hp] using h i
  have hlen : x.length = y.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases y with _ | ⟨b, y'⟩
      · simp at hlt
      · have hb : b.val ≠ 0 := (isCanonical_cons b y').mp hy
        have h1 : digitAt p hp x y'.length = ⟨0, hp⟩ :=
          digitAt_eq_zero_of_length_le hp (by simpa using Nat.lt_succ_iff.mp hlt)
        have h2 : digitAt p hp (b :: y') y'.length = b :=
          digitAt_append_singleton_append hp [] b (v := y') rfl
        have h0 := hdig y'.length
        rw [h1, h2] at h0
        exact hb (congrArg Fin.val h0.symm)
    · rcases x with _ | ⟨a, x'⟩
      · simp at hlt
      · have ha : a.val ≠ 0 := (isCanonical_cons a x').mp hx
        have h1 : digitAt p hp (a :: x') x'.length = a :=
          digitAt_append_singleton_append hp [] a (v := x') rfl
        have h2 : digitAt p hp y x'.length = ⟨0, hp⟩ :=
          digitAt_eq_zero_of_length_le hp (by simpa using Nat.lt_succ_iff.mp hlt)
        have h0 := hdig x'.length
        rw [h1, h2] at h0
        exact ha (congrArg Fin.val h0)
  exact eq_of_length_eq_of_forall_digitAt_eq hp x y hlen hdig

/-- Every word `w : List (Fin p)` equals `List.replicate (w.length - (trimZeros w).length) 0 ++
trimZeros w`. -/
theorem eq_replicate_zero_append_trimZeros {p : ℕ} (hp : 0 < p) (w : List (Fin p)) :
    w = List.replicate (w.length - (trimZeros w).length) ⟨0, hp⟩ ++ trimZeros w := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · have hlen : (trimZeros u).length ≤ u.length := length_trimZeros_le u
      have hd0 : d = ⟨0, hp⟩ := Fin.ext hd
      rw [trimZeros_cons_zero d hd u, List.length_cons,
        show u.length + 1 - (trimZeros u).length = (u.length - (trimZeros u).length) + 1 by omega,
        List.replicate_succ, List.cons_append, hd0]
      exact congrArg (⟨0, hp⟩ :: ·) ih
    · rw [trimZeros_cons_of_ne_zero d hd u, Nat.sub_self, List.replicate_zero, List.nil_append]

end DigitAt

section AdditionClosure

private lemma carry_bound_step {p q s a b : ℕ} (hq : 0 < q) (hpq : q < p)
    (hs : s ≤ 1 + (p - 2) / (p - q)) (ha : a < p) (hb : b < p) :
    (q * s + a + b) / p ≤ 1 + (p - 2) / (p - q) := by
  set m := 1 + (p - 2) / (p - q)
  have hpq_pos : 0 < p - q := by omega
  have hdiv_mod : (p - q) * ((p - 2) / (p - q)) + (p - 2) % (p - q) = p - 2 :=
    Nat.div_add_mod (p - 2) (p - q)
  have hmod_lt : (p - 2) % (p - q) < p - q := Nat.mod_lt (p - 2) hpq_pos
  have hm_mul : p - 1 ≤ (p - q) * m := by
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqm : q * m + (p - 1) ≤ p * m := by
    have h1 : (p - q) * m + q * m = p * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpq.le]
    omega
  have hqs : q * s ≤ q * m := Nat.mul_le_mul_left q hs
  have hlt : q * s + a + b < p * m.succ := by
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

private lemma carry_drain_exists_word {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    ∀ s : ℕ, ∃ w : List (Fin p), eval p q w = (s : ℚ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact ⟨[], by simp⟩
    · have hp0 : 0 < p := hq.trans hpq
      have hlt : (q * s) / p < s :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hpq hs)
      obtain ⟨w, hw⟩ := ih ((q * s) / p) hlt
      let c : Fin p := ⟨(q * s) % p, Nat.mod_lt _ hp0⟩
      refine ⟨w ++ [c], ?_⟩
      rw [eval_append_singleton, hw]
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hdm : (p : ℚ) * (((q * s) / p : ℕ) : ℚ) + (c.val : ℚ) = (q : ℚ) * (s : ℚ) := by
        exact_mod_cast Nat.div_add_mod (q * s) p
      calc ((p : ℚ) / q) * (((q * s) / p : ℕ) : ℚ) + (c.val : ℚ) / q
          = ((p : ℚ) * (((q * s) / p : ℕ) : ℚ) + (c.val : ℚ)) / q := by ring
        _ = ((q : ℚ) * (s : ℚ)) / q := by rw [hdm]
        _ = (s : ℚ) := by field_simp

private lemma add_carry_exists_word {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    ∀ (n : ℕ) (u v : List (Fin p)), u.length = n → v.length = n →
      ∀ s : ℕ, s ≤ 1 + (p - 2) / (p - q) →
        ∃ w : List (Fin p), eval p q u + eval p q v + (s : ℚ) = eval p q w := by
  intro n
  induction n with
  | zero =>
    intro u v hu hv s _
    rw [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hv, eval_nil, zero_add,
      zero_add]
    obtain ⟨w, hw⟩ := carry_drain_exists_word hq hpq s
    exact ⟨w, hw.symm⟩
  | succ n ih =>
    intro u v hu hv s hs
    obtain ⟨u', a, hu_eq⟩ := List.eq_nil_or_concat u |>.resolve_left (by rintro rfl; simp at hu)
    obtain ⟨v', b, hv_eq⟩ := List.eq_nil_or_concat v |>.resolve_left (by rintro rfl; simp at hv)
    rw [List.concat_eq_append] at hu_eq hv_eq
    subst hu_eq hv_eq
    have hu' : u'.length = n := by simp at hu; omega
    have hv' : v'.length = n := by simp at hv; omega
    have hp0 : 0 < p := hq.trans hpq
    let s' : ℕ := (q * s + a.val + b.val) / p
    let c : Fin p := ⟨(q * s + a.val + b.val) % p, Nat.mod_lt _ hp0⟩
    have hs' : s' ≤ 1 + (p - 2) / (p - q) :=
      carry_bound_step hq hpq hs a.isLt b.isLt
    obtain ⟨w', hw'⟩ := ih u' v' hu' hv' s' hs'
    refine ⟨w' ++ [c], ?_⟩
    rw [eval_append_singleton, eval_append_singleton, eval_append_singleton, ← hw']
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hdm : (p : ℚ) * (s' : ℚ) + (c.val : ℚ) =
        (q : ℚ) * (s : ℚ) + (a.val : ℚ) + (b.val : ℚ) := by
      exact_mod_cast Nat.div_add_mod (q * s + a.val + b.val) p
    calc ((p : ℚ) / q) * eval p q u' + (a.val : ℚ) / q +
          (((p : ℚ) / q) * eval p q v' + (b.val : ℚ) / q) + (s : ℚ)
        = ((p : ℚ) / q) * (eval p q u' + eval p q v' + (s' : ℚ)) +
            (((q : ℚ) * (s : ℚ) + (a.val : ℚ) + (b.val : ℚ)) -
              (p : ℚ) * (s' : ℚ)) / q := by field_simp; ring
      _ = ((p : ℚ) / q) * (eval p q u' + eval p q v' + (s' : ℚ)) + (c.val : ℚ) / q := by
            rw [← hdm, add_sub_cancel_left]

/-- **Closure of `valueSet p q` under addition**: if `0 < q < p` and `x, y ∈ valueSet p q`,
then `x + y ∈ valueSet p q`. -/
theorem add_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) {x y : ℚ}
    (hx : x ∈ valueSet p q) (hy : y ∈ valueSet p q) :
    x + y ∈ valueSet p q := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hp0 : 0 < p := hq.trans hpq
  let u₀ := List.replicate (v.length - u.length) (⟨0, hp0⟩ : Fin p) ++ u
  let v₀ := List.replicate (u.length - v.length) (⟨0, hp0⟩ : Fin p) ++ v
  have hlen : u₀.length = v₀.length := by simp [u₀, v₀]; omega
  obtain ⟨w, hw⟩ := add_carry_exists_word hq hpq u₀.length u₀ v₀ rfl hlen.symm 0 (Nat.zero_le _)
  have hu₀ : eval p q u₀ = eval p q u := by
    dsimp [u₀]
    induction (v.length - u.length) with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.cons_append, eval_zero_cons _ _ _ rfl, ih]
  have hv₀ : eval p q v₀ = eval p q v := by
    dsimp [v₀]
    induction (u.length - v.length) with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.cons_append, eval_zero_cons _ _ _ rfl, ih]
  rw [hu₀, hv₀, Nat.cast_zero, add_zero] at hw
  exact ⟨w, hw.symm⟩

/-- Closure of `valueSet p q` under multiplication by a natural number `n : ℕ`. -/
theorem nsmul_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p) (n : ℕ) {x : ℚ}
    (hx : x ∈ valueSet p q) :
    (n : ℚ) * x ∈ valueSet p q := by
  induction n with
  | zero => simpa using zero_mem_valueSet p q
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_mem_valueSet hq hpq ih hx

end AdditionClosure

section DensityAndFiniteness

private def wordsOfLength (p : ℕ) : ℕ → Finset (List (Fin p))
  | 0 => {[]}
  | n + 1 => (Finset.univ : Finset (Fin p)).biUnion fun d ↦
      (wordsOfLength p n).image (d :: ·)

private lemma mem_wordsOfLength {p n : ℕ} {w : List (Fin p)} :
    w ∈ wordsOfLength p n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons d u =>
      simp [wordsOfLength, ih]

private theorem exists_pow_gt_rat {p q : ℕ} (hq : 0 < q) (hpq : q < p) (B : ℚ) :
    ∃ L : ℕ, B ≤ (1 / (q : ℚ)) * ((p : ℚ) / q) ^ L := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hb_gt : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hqR).mpr (Nat.cast_lt.mpr hpq)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((B : ℝ) * q) hb_gt
  refine ⟨L, ?_⟩
  have hR : ((B : ℚ) : ℝ) ≤ (((1 / (q : ℚ)) * ((p : ℚ) / q) ^ L : ℚ) : ℝ) := by
    push_cast
    rw [one_div_mul_eq_div, le_div_iff₀ hqR]
    exact hL.le
  exact Rat.cast_le.mp hR

/-- Every upper-bounded subset `valueSet p q ∩ Set.Iio B` (`0 < q < p`) is finite. -/
theorem finite_valueSet_inter_Iio {p q : ℕ} (hq : 0 < q) (hpq : q < p) (B : ℚ) :
    (valueSet p q ∩ Set.Iio B).Finite := by
  obtain ⟨L, hL⟩ := exists_pow_gt_rat hq hpq B
  let wordsLe : Finset (List (Fin p)) := (Finset.range (L + 1)).biUnion (wordsOfLength p)
  have hsub : valueSet p q ∩ Set.Iio B ⊆ (wordsLe.image (eval p q) : Finset ℚ) := by
    intro x ⟨hx, hxB⟩
    have hx_eval : eval p q (repQ p q x) = x := eval_repQ hx
    have hlen : (repQ p q x).length ≤ L := by
      by_contra hlt
      rw [not_le] at hlt
      have hne : repQ p q x ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hlt
        omega
      have hge := eval_ge_of_isCanonical hq hne (isCanonical_repQ p q x)
      rw [hx_eval] at hge
      have h1_le : (1 : ℚ) ≤ (p : ℚ) / q := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq), one_mul]
        exact_mod_cast hpq.le
      have hpow_le : ((p : ℚ) / q) ^ L ≤ ((p : ℚ) / q) ^ ((repQ p q x).length - 1) :=
        pow_le_pow_right₀ h1_le (by omega)
      have hB_le : B ≤ x := by
        calc B ≤ (1 / (q : ℚ)) * ((p : ℚ) / q) ^ L := hL
          _ ≤ (1 / (q : ℚ)) * ((p : ℚ) / q) ^ ((repQ p q x).length - 1) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ x := hge
      exact not_lt_of_ge hB_le hxB
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨repQ p q x, ?_, hx_eval⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨(repQ p q x).length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen),
      mem_wordsOfLength.mpr rfl⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- Every bounded open interval `valueSet p q ∩ Set.Ioo r s` (`0 < q < p`) is finite. -/
theorem finite_valueSet_inter_Ioo {p q : ℕ} (hq : 0 < q) (hpq : q < p) (r s : ℚ) :
    (valueSet p q ∩ Set.Ioo r s).Finite :=
  (finite_valueSet_inter_Iio hq hpq s).subset (fun _ ⟨hx, _, hxs⟩ ↦ ⟨hx, hxs⟩)

private theorem exists_nat_mul_add_mul_eq_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b)
    (n : ℕ) (hn : a * b ≤ n) :
    ∃ u v : ℕ, u * a + v * b = n := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.coprime_zero_left] at hcop
    subst hcop
    exact ⟨0, n, by ring⟩
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.coprime_zero_right] at hcop
      subst hcop
      exact ⟨n, 0, by ring⟩
    · let _ : NeZero b := ⟨hb.ne'⟩
      let uZ : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
      let r : ℕ := ((uZ⁻¹ : (ZMod b)ˣ) * (n : ZMod b)).val
      have hr_lt : r < b := ZMod.val_lt _
      have hra_le : r * a ≤ n :=
        (Nat.mul_lt_mul_of_pos_right hr_lt ha).le.trans (by simpa [mul_comm] using hn)
      have hz : ((n - r * a : ℕ) : ZMod b) = 0 := by
        rw [Nat.cast_sub hra_le, Nat.cast_mul]
        have hr_cast : (r : ZMod b) = (uZ⁻¹ : (ZMod b)ˣ) * (n : ZMod b) :=
          ZMod.natCast_zmod_val _
        have ha_cast : (a : ZMod b) = (uZ : (ZMod b)ˣ) := rfl
        rw [hr_cast, ha_cast]
        calc (n : ZMod b) - ↑uZ⁻¹ * (n : ZMod b) * ↑uZ
            = (n : ZMod b) - (↑uZ⁻¹ * ↑uZ) * (n : ZMod b) := by ring
          _ = (n : ZMod b) - 1 * (n : ZMod b) := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = 0 := by ring
      obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff (n - r * a) b).mp hz
      have hadd : r * a + v * b = n := by
        have h1 : n - r * a = v * b := by simpa [mul_comm] using hv
        rw [← h1, Nat.add_sub_cancel' hra_le]
      exact ⟨r, v, hadd⟩

/-- **Ultimate denominator coverage**: for `0 < q < p`, `Nat.Coprime p q`, and any `k : ℕ`,
there is a bound `m : ℕ` such that `(n : ℚ) / (q : ℚ) ^ k ∈ valueSet p q` for all `n > m`. -/
theorem exists_bound_div_pow_mem_valueSet {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (k : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, m < n → ((n : ℚ) / (q : ℚ) ^ k) ∈ valueSet p q := by
  rcases k with _ | k
  · refine ⟨0, fun n _ ↦ ?_⟩
    simpa using natCast_mem_valueSet hq hpq n
  · refine ⟨(p * q) ^ k, fun n hn ↦ ?_⟩
    have hcop_pow : Nat.Coprime (p ^ k) (q ^ k) := hcop.pow k k
    have hmul_le : p ^ k * q ^ k ≤ n := by rw [← mul_pow]; exact hn.le
    obtain ⟨u, v, huv⟩ := exists_nat_mul_add_mul_eq_of_coprime hcop_pow n hmul_le
    have hp_word : ((p : ℚ) ^ k / (q : ℚ) ^ (k + 1)) ∈ valueSet p q := by
      have h2 := basis_mem_valueSet hq hpq k
      convert h2 using 1
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [div_pow, pow_succ']
      field_simp
    have hq_word : ((q : ℚ) ^ k / (q : ℚ) ^ (k + 1)) ∈ valueSet p q := by
      have h1 := basis_mem_valueSet hq hpq 0
      convert h1 using 1
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      rw [pow_zero, mul_one, pow_succ']
      field_simp
    have hsum := add_mem_valueSet hq hpq
      (nsmul_mem_valueSet hq hpq u hp_word) (nsmul_mem_valueSet hq hpq v hq_word)
    convert hsum using 1
    have _hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have huvQ : (u : ℚ) * (p : ℚ) ^ k + (v : ℚ) * (q : ℚ) ^ k = (n : ℚ) := by
      exact_mod_cast huv
    rw [← huvQ]
    field_simp

/-- **Density of differences in `valueSet p q`**: for `1 < q < p`, `Nat.Coprime p q`, and any
`α β : ℚ` with `0 ≤ α` and `α < β`, there exist `x, y ∈ valueSet p q` such that
`α < x - y ∧ x - y < β`. -/
theorem exists_sub_mem_Ioo_of_mem_valueSet {p q : ℕ} (hq : 1 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {α β : ℚ} (hα : 0 ≤ α) (hαβ : α < β) :
    ∃ x y : ℚ, x ∈ valueSet p q ∧ y ∈ valueSet p q ∧ α < x - y ∧ x - y < β := by
  have hq0 : 0 < q := by omega
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hdiff_pos : (0 : ℝ) < (β : ℝ) - (α : ℝ) := by exact_mod_cast sub_pos.mpr hαβ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 : ℝ) / ((β : ℝ) - (α : ℝ))) hqR
  have hkQ : (1 : ℚ) < (q : ℚ) ^ k * (β - α) := by
    have hR : ((1 : ℚ) : ℝ) < (((q : ℚ) ^ k * (β - α) : ℚ) : ℝ) := by
      push_cast
      rw [div_lt_iff₀ hdiff_pos] at hk
      exact hk
    exact Rat.cast_lt.mp hR
  let h : ℕ := Nat.floor ((q : ℚ) ^ k * α) + 1
  have hqpow_pos : (0 : ℚ) < (q : ℚ) ^ k := pow_pos (Nat.cast_pos.mpr hq0) k
  have h_gt : (q : ℚ) ^ k * α < (h : ℚ) := by
    dsimp [h]
    push_cast
    exact Nat.lt_floor_add_one _
  have h_le : (h : ℚ) ≤ (q : ℚ) ^ k * α + 1 := by
    dsimp [h]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hqpow_pos.le hα)]
  have h_lt : (h : ℚ) < (q : ℚ) ^ k * β := by
    have : (q : ℚ) ^ k * α + 1 < (q : ℚ) ^ k * β := by nlinarith
    exact lt_of_le_of_lt h_le this
  obtain ⟨m, hm⟩ := exists_bound_div_pow_mem_valueSet hq0 hpq hcop k
  refine ⟨((m + 1 + h : ℕ) : ℚ) / (q : ℚ) ^ k, ((m + 1 : ℕ) : ℚ) / (q : ℚ) ^ k,
    hm (m + 1 + h) (by omega), hm (m + 1) (by omega), ?_, ?_⟩
  · have hsub : ((m + 1 + h : ℕ) : ℚ) / (q : ℚ) ^ k - ((m + 1 : ℕ) : ℚ) / (q : ℚ) ^ k =
        (h : ℚ) / (q : ℚ) ^ k := by
      push_cast; ring
    rw [hsub, lt_div_iff₀ hqpow_pos, mul_comm]
    exact h_gt
  · have hsub : ((m + 1 + h : ℕ) : ℚ) / (q : ℚ) ^ k - ((m + 1 : ℕ) : ℚ) / (q : ℚ) ^ k =
        (h : ℚ) / (q : ℚ) ^ k := by
      push_cast; ring
    rw [hsub, div_lt_iff₀ hqpow_pos, mul_comm]
    exact h_lt

end DensityAndFiniteness

section PumpingNonRegularity

private lemma eval_flatten_replicate_mul {p q : ℕ} (v : List (Fin p)) (k : ℕ) :
    (((p : ℚ) / q) ^ v.length - 1) * eval p q (List.replicate k v).flatten =
      (((p : ℚ) / q) ^ (k * v.length) - 1) * eval p q v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, eval_append, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    calc (((p : ℚ) / q) ^ v.length - 1) *
          (((p : ℚ) / q) ^ (k * v.length) * eval p q v +
            eval p q (List.replicate k v).flatten)
        = (((p : ℚ) / q) ^ v.length - 1) * ((p : ℚ) / q) ^ (k * v.length) * eval p q v +
            (((p : ℚ) / q) ^ v.length - 1) * eval p q (List.replicate k v).flatten := by ring
      _ = (((p : ℚ) / q) ^ v.length - 1) * ((p : ℚ) / q) ^ (k * v.length) * eval p q v +
            (((p : ℚ) / q) ^ (k * v.length) - 1) * eval p q v := by rw [ih]
      _ = (((p : ℚ) / q) ^ ((k + 1) * v.length) - 1) * eval p q v := by
            rw [Nat.succ_mul, pow_add]; ring

private lemma exists_long_mem_of_infinite_image {p q : ℕ} (L : Language (Fin p))
    (hpad : ∀ w : List (Fin p), w ∈ L → trimZeros w ∈ L)
    (hinf : (eval p q '' L).Infinite) (N : ℕ) :
    ∃ w : List (Fin p), w ∈ L ∧ IsCanonical w ∧ N ≤ w.length := by
  let shortWords : Finset (List (Fin p)) := (Finset.range N).biUnion (wordsOfLength p)
  have hfin : (eval p q '' (shortWords : Set (List (Fin p)))).Finite :=
    (Finset.finite_toSet shortWords).image (eval p q)
  obtain ⟨x, ⟨w₀, hw₀L, rfl⟩, hx_not⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨trimZeros w₀, hpad w₀ hw₀L, isCanonical_trimZeros w₀, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  apply hx_not
  refine ⟨trimZeros w₀, ?_, eval_trimZeros p q w₀⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨(trimZeros w₀).length, Finset.mem_range.mpr hlt, mem_wordsOfLength.mpr rfl⟩

/-- **Rational-base pumping theorem**: if `1 < q < p` with `Nat.Coprime p q`, and a language
`L : Language (Fin p)` is closed under leading-zero trimming, has infinite evaluation image
`eval p q '' L`, and has uniformly bounded $q$-power denominators on `L`, then `L` is not
regular. -/
theorem not_isRegular_padded_of_bdd_denom {p q : ℕ} (hq : 1 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (L : Language (Fin p))
    (hpad : ∀ w : List (Fin p), w ∈ L → trimZeros w ∈ L)
    (hinf : (eval p q '' L).Infinite)
    (hbdd : ∃ D : ℕ, ∀ w ∈ L, ∃ z : ℤ, (q : ℚ) ^ D * eval p q w = z) :
    ¬ L.IsRegular := by
  intro hreg
  obtain ⟨σ, _, M, hM⟩ := hreg
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  obtain ⟨w, hwL, hwcan, hwlen⟩ := exists_long_mem_of_infinite_image L hpad hinf (Fintype.card σ)
  have hw_acc : w ∈ M.accepts := by rwa [hM]
  obtain ⟨s₀, u, v, z, rfl, _, hv_ne, hu_eval, hv_eval, hz_acc⟩ :=
    M.evalFrom_split hwlen rfl
  have hpump : ∀ k : ℕ, u ++ (List.replicate k v).flatten ++ z ∈ L := by
    intro k
    rw [← hM, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
      hu_eval]
    have hvk : M.evalFrom s₀ (List.replicate k v).flatten = s₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, DFA.evalFrom_of_append, hv_eval, ih]
    rw [hvk]
    change M.evalFrom s₀ z ∈ M.accept
    rw [hz_acc]
    exact hw_acc
  let b : ℚ := (p : ℚ) / q
  have hb_gt : 1 < b := (one_lt_div (by exact_mod_cast hq0)).mpr (by exact_mod_cast hpq)
  let r : ℕ := v.length
  let s : ℕ := z.length
  have hr_pos : 0 < r := List.length_pos_of_ne_nil hv_ne
  have hbr_pos : 0 < b ^ r - 1 := sub_pos.mpr (one_lt_pow₀ hb_gt hr_pos.ne')
  have hbs_pos : 0 < b ^ s := pow_pos (zero_lt_one.trans hb_gt) s
  let C : ℚ := (b ^ r - 1) * eval p q u * b ^ s + eval p q v * b ^ s
  have hC_pos : 0 < C := by
    rcases eq_or_ne u [] with rfl | hu_ne
    · have hvcan : IsCanonical v := hwcan.prefix
      have hv_pos : 0 < eval p q v :=
        lt_of_lt_of_le (by positivity) (eval_ge_of_isCanonical hq0 hv_ne hvcan)
      simp only [C, eval_nil, mul_zero, zero_mul, zero_add]
      exact mul_pos hv_pos hbs_pos
    · have hucan : IsCanonical u := hwcan.prefix.prefix
      have hu_pos : 0 < eval p q u :=
        lt_of_lt_of_le (by positivity) (eval_ge_of_isCanonical hq0 hu_ne hucan)
      have hv_nonneg : 0 ≤ eval p q v := eval_nonneg p q v
      have h1 : 0 < (b ^ r - 1) * eval p q u * b ^ s :=
        mul_pos (mul_pos hbr_pos hu_pos) hbs_pos
      have h2 : 0 ≤ eval p q v * b ^ s := mul_nonneg hv_nonneg hbs_pos.le
      linarith
  obtain ⟨D, hD⟩ := hbdd
  have heval_k : ∀ k : ℕ, (b ^ r - 1) * eval p q (u ++ (List.replicate k v).flatten ++ z) =
      C * b ^ (k * r) + ((b ^ r - 1) * eval p q z - eval p q v * b ^ s) := by
    intro k
    have hlen_vk : (List.replicate k v).flatten.length = k * r := by simp [r]
    rw [eval_append, eval_append, hlen_vk]
    have hflat := eval_flatten_replicate_mul (q := q) v k
    change (b ^ r - 1) * (b ^ s * (b ^ (k * r) * eval p q u +
      eval p q (List.replicate k v).flatten) + eval p q z) = _
    calc (b ^ r - 1) * (b ^ s * (b ^ (k * r) * eval p q u +
          eval p q (List.replicate k v).flatten) + eval p q z)
        = (b ^ r - 1) * eval p q u * b ^ s * b ^ (k * r) +
            b ^ s * ((b ^ r - 1) * eval p q (List.replicate k v).flatten) +
            (b ^ r - 1) * eval p q z := by ring
      _ = (b ^ r - 1) * eval p q u * b ^ s * b ^ (k * r) +
            b ^ s * ((b ^ (k * r) - 1) * eval p q v) +
            (b ^ r - 1) * eval p q z := by rw [hflat]
      _ = C * b ^ (k * r) + ((b ^ r - 1) * eval p q z - eval p q v * b ^ s) := by
            dsimp [C]; ring
  let α : ℚ := (q : ℚ) ^ D * C
  have hα_pos : 0 < α := mul_pos (pow_pos (by exact_mod_cast hq0) D) hC_pos
  let A : ℕ := α.num.natAbs
  have hA_pos : 0 < A := Int.natAbs_pos.mpr (Rat.num_pos.mpr hα_pos).ne'
  have hα_mul : α * (α.den : ℚ) = (A : ℚ) := by
    have hnum : (α.num : ℚ) = (A : ℚ) := by
      have hz : (α.num : ℤ) = (A : ℤ) :=
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hα_pos.le)).symm
      exact_mod_cast hz
    exact (Rat.mul_den_eq_num α).trans hnum
  have hdvd_A : ∀ k : ℕ, q ^ (k * r) ≤ A := by
    intro k
    obtain ⟨z₀, hz₀⟩ := hD _ (hpump k)
    obtain ⟨z₁, hz₁⟩ := hD _ (hpump (k + 1))
    have hdiff_eval :
        eval p q (u ++ (List.replicate (k + 1) v).flatten ++ z) -
          eval p q (u ++ (List.replicate k v).flatten ++ z) =
        C * b ^ (k * r) := by
      apply mul_left_cancel₀ hbr_pos.ne'
      calc (b ^ r - 1) * (eval p q (u ++ (List.replicate (k + 1) v).flatten ++ z) -
              eval p q (u ++ (List.replicate k v).flatten ++ z))
          = (b ^ r - 1) * eval p q (u ++ (List.replicate (k + 1) v).flatten ++ z) -
              (b ^ r - 1) * eval p q (u ++ (List.replicate k v).flatten ++ z) := by ring
        _ = C * b ^ ((k + 1) * r) - C * b ^ (k * r) := by
              rw [heval_k (k + 1), heval_k k]; ring
        _ = (b ^ r - 1) * (C * b ^ (k * r)) := by rw [Nat.succ_mul, pow_add]; ring
    have hZ : ((z₁ - z₀ : ℤ) : ℚ) = α * b ^ (k * r) := by
      calc ((z₁ - z₀ : ℤ) : ℚ)
          = (z₁ : ℚ) - (z₀ : ℚ) := by push_cast; ring
        _ = (q : ℚ) ^ D * eval p q (u ++ (List.replicate (k + 1) v).flatten ++ z) -
              (q : ℚ) ^ D * eval p q (u ++ (List.replicate k v).flatten ++ z) := by rw [hz₁, hz₀]
        _ = (q : ℚ) ^ D * (eval p q (u ++ (List.replicate (k + 1) v).flatten ++ z) -
              eval p q (u ++ (List.replicate k v).flatten ++ z)) := by ring
        _ = (q : ℚ) ^ D * (C * b ^ (k * r)) := by rw [hdiff_eval]
        _ = α * b ^ (k * r) := by dsimp [α]; ring
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hz10_nonneg : 0 ≤ z₁ - z₀ := by
      have hpos1 : (0 : ℚ) < ((z₁ - z₀ : ℤ) : ℚ) := by
        rw [hZ]
        exact mul_pos hα_pos (pow_pos (zero_lt_one.trans hb_gt) _)
      exact_mod_cast hpos1.le
    have hmul_eq : A * p ^ (k * r) = q ^ (k * r) * (α.den * (z₁ - z₀).natAbs) := by
      have hnat : ((z₁ - z₀).natAbs : ℤ) = z₁ - z₀ := Int.natAbs_of_nonneg hz10_nonneg
      have h1 : (q : ℚ) ^ (k * r) ≠ 0 := pow_ne_zero (k * r) hq_ne
      have hb_mul : b ^ (k * r) * (q : ℚ) ^ (k * r) = (p : ℚ) ^ (k * r) := by
        dsimp [b]
        rw [div_pow, div_mul_cancel₀ _ h1]
      have hZ'' : ((z₁ - z₀ : ℤ) : ℚ) * (α.den : ℚ) * (q : ℚ) ^ (k * r) =
          (A : ℚ) * (p : ℚ) ^ (k * r) := by
        calc ((z₁ - z₀ : ℤ) : ℚ) * (α.den : ℚ) * (q : ℚ) ^ (k * r)
            = (α * b ^ (k * r)) * (α.den : ℚ) * (q : ℚ) ^ (k * r) := by rw [hZ]
          _ = (α * (α.den : ℚ)) * (b ^ (k * r) * (q : ℚ) ^ (k * r)) := by ring
          _ = (A : ℚ) * (p : ℚ) ^ (k * r) := by rw [hα_mul, hb_mul]
      have hZ_int : (z₁ - z₀) * (α.den : ℤ) * (q : ℤ) ^ (k * r) = (A : ℤ) * (p : ℤ) ^ (k * r) := by
        exact_mod_cast hZ''
      rw [← hnat] at hZ_int
      have hZ_nat : (z₁ - z₀).natAbs * α.den * q ^ (k * r) = A * p ^ (k * r) := by
        exact_mod_cast hZ_int
      calc A * p ^ (k * r)
          = (z₁ - z₀).natAbs * α.den * q ^ (k * r) := hZ_nat.symm
        _ = q ^ (k * r) * (α.den * (z₁ - z₀).natAbs) := by ring
    have hdvd : q ^ (k * r) ∣ A * p ^ (k * r) := ⟨_, hmul_eq⟩
    have hcop_kr : Nat.Coprime (q ^ (k * r)) (p ^ (k * r)) := hcop.symm.pow (k * r) (k * r)
    exact Nat.le_of_dvd hA_pos (hcop_kr.dvd_of_dvd_mul_right hdvd)
  have hbig := hdvd_A (A + 1)
  have hpow_ge : A + 1 < q ^ ((A + 1) * r) := by
    have h1 : A + 1 < 2 ^ (A + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (A + 1) ≤ q ^ (A + 1) := Nat.pow_le_pow_left hq (A + 1)
    have h3 : q ^ (A + 1) ≤ q ^ ((A + 1) * r) :=
      Nat.pow_le_pow_right hq0 (Nat.le_mul_of_pos_right (A + 1) hr_pos)
    omega
  omega

end PumpingNonRegularity

end PaperLib.RationalBase
