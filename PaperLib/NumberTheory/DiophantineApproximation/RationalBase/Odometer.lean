module

public import PaperLib.NumberTheory.DiophantineApproximation.RationalBase.Basic

/-!
# Rational-Base Odometer and Length-Jump Characterization

This module develops concatenation and LSE evaluation identities, the rational-base odometer digit
permutation, the general rational-base odometer theorem for adding `1` in base $p / q$ ($0 < q < p$,
$\gcd(p, q) = 1$), and the exact characterization of word-length jumps `|(rep p q (n + 1))|`.

## Main declarations

* `PaperLib.RationalBase.eval_append`, `PaperLib.RationalBase.eval_eq_sum_reverse`:
  word-concatenation identity and LSE-first sum formula for `PaperLib.RationalBase.eval`.
* `PaperLib.RationalBase.odometerDigit`, `PaperLib.RationalBase.odometerInv`,
  `PaperLib.RationalBase.odometerPerm`: modular digit shift $d \mapsto (d + q) \bmod p$, its
  inverse $d \mapsto (d + (p - q \bmod p)) \bmod p$, bundled permutation `odometerPerm`, and
  base-$3/2$ explicit transitions (`0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`).
* `PaperLib.RationalBase.eval_replicate_sub`,
  `PaperLib.RationalBase.eval_map_odometerDigit_of_forall_le`,
  `PaperLib.RationalBase.eval_odometer_split`: block evaluation of `p - q` runs and the $+1$
  evaluation shift on `u ++ [c] ++ v` with `c.val < p - q` and `∀ d ∈ v, p - q ≤ d.val`.
* `PaperLib.RationalBase.trimZeros_rep_succ_of_decomp`, `PaperLib.RationalBase.rep_succ_of_decomp`:
  General Rational-Base Odometer Theorem computing `rep p q (n + 1)` from a rightmost small-digit
  split.
* `PaperLib.RationalBase.exists_rightmost_lt_sub`, `PaperLib.RationalBase.rep_succ_of_forall_ge`,
  `PaperLib.RationalBase.length_rep_succ_eq_of_exists_lt`,
  `PaperLib.RationalBase.length_rep_lt_succ_iff`,
  `PaperLib.RationalBase.length_rep_succ_eq_add_one_iff`: rightmost small-digit decomposition and
  exact equivalence between length jumps and `∀ d ∈ rep p q n, p - q ≤ d.val`.
* Concrete witnesses: base-$3/2$ odometer transitions (`1 ↦ 2`, `2 ↦ 3`, `3 ↦ 4`, `4 ↦ 5`),
  base-$10$ carry (`99 ↦ 100`), and non-coprime `(4, 2)` sharpness (`[1, 0] ↦ [1, 2]`).

## References

* S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo 1 and rational base
  number systems*, Israel J. Math. **168** (2008), 53–91, `doi:10.1007/s11856-008-1056-4`.
-/

public section

namespace PaperLib.RationalBase

section EvalBridges

/-- Concatenation identity for `PaperLib.RationalBase.eval`, valid for all `p, q : ℕ` (including
`q = 0` under `x / 0 = 0`). -/
theorem eval_append (p q : ℕ) (u v : List (Fin p)) :
    eval p q (u ++ v) = ((p : ℚ) / q) ^ v.length * eval p q u + eval p q v := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil, List.length_nil, pow_zero, one_mul, eval_nil, add_zero]
  | append_singleton v' d ih =>
    rw [← List.append_assoc, eval_append_singleton, ih, eval_append_singleton,
      List.length_append, List.length_singleton, pow_succ']
    ring

/-- LSE-first finite-sum formula for `PaperLib.RationalBase.eval` when `0 < q`. -/
theorem eval_eq_sum_reverse (p : ℕ) {q : ℕ} (hq : 0 < q) (w : List (Fin p)) :
    eval p q w =
      ∑ i : Fin w.length,
        ((w.reverse[i.val]'(by simp)).val : ℚ) / q * ((p : ℚ) / q) ^ i.val := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [eval_eq_div_pow p hq w, scaledEval_eq_sum_reverse]
  push_cast
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqpow :
      (q : ℚ) ^ w.length = (q : ℚ) ^ (w.length - 1 - i.val) * q * (q : ℚ) ^ i.val := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [← div_eq_mul_inv, hqpow, div_pow]
  field_simp

end EvalBridges

section OdometerDigit

/-- Odometer digit shift in rational base `p / q`: `d ↦ (d + q) % p`. -/
@[expose]
def odometerDigit (p q : ℕ) (d : Fin p) : Fin p :=
  ⟨(d.val + q) % p, Nat.mod_lt _ (Fin.pos d)⟩

/-- Definitional unfolding of `PaperLib.RationalBase.odometerDigit`. -/
lemma odometerDigit_def (p q : ℕ) (d : Fin p) :
    odometerDigit p q d = ⟨(d.val + q) % p, Nat.mod_lt _ (Fin.pos d)⟩ := rfl

@[simp, grind =]
theorem val_odometerDigit (p q : ℕ) (d : Fin p) :
    (odometerDigit p q d).val = (d.val + q) % p := rfl

/-- When `d.val + q < p`, `odometerDigit p q d` adds `q` without modular wraparound. -/
theorem odometerDigit_of_add_lt {p q : ℕ} {d : Fin p} (h : d.val + q < p) :
    odometerDigit p q d = ⟨d.val + q, h⟩ := by
  ext
  rw [val_odometerDigit, Nat.mod_eq_of_lt h]

/-- When `q ≤ p` and `p - q ≤ d.val`, `odometerDigit p q d` wraps around to `d.val + q - p`. -/
theorem odometerDigit_of_sub_le {p q : ℕ} (hq : q ≤ p) {d : Fin p} (h : p - q ≤ d.val) :
    odometerDigit p q d = ⟨d.val + q - p, by omega⟩ := by
  ext
  rw [val_odometerDigit]
  have hsum : d.val + q = (d.val + q - p) + p := by omega
  conv_lhs => rw [hsum, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Inverse odometer digit shift in rational base `p / q`: `d ↦ (d + (p - q % p)) % p`. -/
@[expose]
def odometerInv (p q : ℕ) (d : Fin p) : Fin p :=
  ⟨(d.val + (p - q % p)) % p, Nat.mod_lt _ (Fin.pos d)⟩

/-- Definitional unfolding of `PaperLib.RationalBase.odometerInv`. -/
lemma odometerInv_def (p q : ℕ) (d : Fin p) :
    odometerInv p q d = ⟨(d.val + (p - q % p)) % p, Nat.mod_lt _ (Fin.pos d)⟩ := rfl

@[simp, grind =]
theorem val_odometerInv (p q : ℕ) (d : Fin p) :
    (odometerInv p q d).val = (d.val + (p - q % p)) % p := rfl

/-- For `q < p`, `odometerInv p q d` simplifies to `(d.val + (p - q)) % p`. -/
theorem odometerInv_of_lt {p q : ℕ} (hpq : q < p) (d : Fin p) :
    odometerInv p q d = ⟨(d.val + (p - q)) % p, Nat.mod_lt _ (Fin.pos d)⟩ := by
  ext
  rw [val_odometerInv, Nat.mod_eq_of_lt hpq]

/-- Left-inverse identity for `odometerInv` and `odometerDigit`. -/
@[simp]
theorem odometerInv_odometerDigit (p q : ℕ) (d : Fin p) :
    odometerInv p q (odometerDigit p q d) = d := by
  ext
  have hmod : q % p < p := Nat.mod_lt q (Fin.pos d)
  have hdiv : q = p * (q / p) + q % p := (Nat.div_add_mod q p).symm
  rw [val_odometerInv, val_odometerDigit, Nat.mod_add_mod]
  have hsum : d.val + q + (p - q % p) = d.val + p * (q / p + 1) := by
    rw [Nat.mul_add, mul_one]; omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

/-- Right-inverse identity for `odometerDigit` and `odometerInv`. -/
@[simp]
theorem odometerDigit_odometerInv (p q : ℕ) (d : Fin p) :
    odometerDigit p q (odometerInv p q d) = d := by
  ext
  have hmod : q % p < p := Nat.mod_lt q (Fin.pos d)
  have hdiv : q = p * (q / p) + q % p := (Nat.div_add_mod q p).symm
  rw [val_odometerDigit, val_odometerInv, Nat.mod_add_mod]
  have hsum : d.val + (p - q % p) + q = d.val + p * (q / p + 1) := by
    rw [Nat.mul_add, mul_one]; omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

/-- Bundled permutation of `Fin p` induced by the odometer digit shift when `q < p`. -/
@[expose]
def odometerPerm (p q : ℕ) (hpq : q < p) : Equiv.Perm (Fin p) where
  toFun := odometerDigit p q
  invFun := odometerInv p q
  left_inv d := by
    rw [odometerInv_of_lt hpq]
    ext
    simp only [val_odometerDigit]
    rw [Nat.mod_add_mod]
    have hsum : d.val + q + (p - q) = d.val + p := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt]
  right_inv := odometerDigit_odometerInv p q

@[simp]
theorem odometerPerm_apply (p q : ℕ) (hpq : q < p) (d : Fin p) :
    odometerPerm p q hpq d = odometerDigit p q d := rfl

@[simp]
theorem odometerPerm_symm_apply (p q : ℕ) (hpq : q < p) (d : Fin p) :
    (odometerPerm p q hpq).symm d = odometerInv p q d := rfl

/-- Base-$3/2$ odometer digit transition: `0 ↦ 2`. -/
theorem odometerDigit_three_two_zero :
    odometerDigit 3 2 ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
  ext; simp

/-- Base-$3/2$ odometer digit transition: `1 ↦ 0`. -/
theorem odometerDigit_three_two_one :
    odometerDigit 3 2 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp

/-- Base-$3/2$ odometer digit transition: `2 ↦ 1`. -/
theorem odometerDigit_three_two_two :
    odometerDigit 3 2 ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
  ext; simp

end OdometerDigit

section Odometer

/-- Evaluation of a block of `m` copies of digit `p - q` in base `p / q` (`0 < q < p`). -/
theorem eval_replicate_sub (p q m : ℕ) (hq : 0 < q) (hpq : q < p) :
    eval p q (List.replicate m ⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩) = ((p : ℚ) / q) ^ m - 1 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction m with
  | zero => rw [List.replicate_zero, eval_nil, pow_zero, sub_self]
  | succ m ih =>
    rw [List.replicate_succ, eval_cons, List.length_replicate, ih]
    have hcast : (((⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩ : Fin p).val : ℚ)) = (p : ℚ) - q := by
      simpa using Nat.cast_sub (R := ℚ) hpq.le
    rw [hcast, pow_succ']
    field_simp
    ring

/-- Evaluating an odometer-shifted suffix of digits `≥ p - q` satisfies
`eval p q (v.map (odometerDigit p q)) + ((p / q) ^ v.length - 1) = eval p q v`. -/
theorem eval_map_odometerDigit_of_forall_le {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {v : List (Fin p)} (hv : ∀ d ∈ v, p - q ≤ d.val) :
    eval p q (v.map (odometerDigit p q)) + (((p : ℚ) / q) ^ v.length - 1) = eval p q v := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← eval_replicate_sub p q v.length hq hpq]
  induction v using List.reverseRecOn with
  | nil => rw [List.map_nil, List.length_nil, List.replicate_zero, eval_nil, add_zero]
  | append_singleton u d ih =>
    have hu : ∀ x ∈ u, p - q ≤ x.val := fun x hx ↦ hv x (List.mem_append_left [d] hx)
    have hd : p - q ≤ d.val := hv d (by simp)
    have hdig : ((odometerDigit p q d).val : ℚ) +
        ((⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩ : Fin p).val : ℚ) = (d.val : ℚ) := by
      rw [odometerDigit_of_sub_le hpq.le hd]
      dsimp only
      exact_mod_cast (by omega : d.val + q - p + (p - q) = d.val)
    rw [List.map_append, List.map_singleton, List.length_append, List.length_singleton,
      List.replicate_succ', eval_append_singleton, eval_append_singleton, eval_append_singleton]
    calc ((p : ℚ) / q) * eval p q (u.map (odometerDigit p q)) +
          ((odometerDigit p q d).val : ℚ) / q +
          (((p : ℚ) / q) *
            eval p q (List.replicate u.length ⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩) +
            ((⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩ : Fin p).val : ℚ) / q)
        = ((p : ℚ) / q) * (eval p q (u.map (odometerDigit p q)) +
            eval p q (List.replicate u.length ⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩)) +
            (((odometerDigit p q d).val : ℚ) +
              ((⟨p - q, Nat.sub_lt (hq.trans hpq) hq⟩ : Fin p).val : ℚ)) / q := by
          field_simp; ring
      _ = ((p : ℚ) / q) * eval p q u + (d.val : ℚ) / q := by rw [ih hu, hdig]

/-- Splitting a word at `c < p - q` followed by a suffix `v` of digits `≥ p - q`, shifting `c`
and `v` by `odometerDigit p q` increases `eval p q` by exactly `1`. -/
theorem eval_odometer_split {p q : ℕ} (hq : 0 < q) (hpq : q < p) (u : List (Fin p))
    {c : Fin p} (hc : c.val < p - q) {v : List (Fin p)} (hv : ∀ d ∈ v, p - q ≤ d.val) :
    eval p q (u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)) =
      eval p q (u ++ [c] ++ v) + 1 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hc_add : c.val + q < p := by omega
  have hc_val : ((odometerDigit p q c).val : ℚ) = (c.val : ℚ) + q := by
    rw [odometerDigit_of_add_lt hc_add]
    push_cast
    rfl
  rw [eval_append p q (u ++ [odometerDigit p q c]), eval_append p q (u ++ [c]),
    List.length_map, eval_append_singleton, eval_append_singleton, hc_val]
  have hstep : ((p : ℚ) / q) * eval p q u + ((c.val : ℚ) + q) / q =
      (((p : ℚ) / q) * eval p q u + (c.val : ℚ) / q) + 1 := by
    field_simp; ring
  rw [hstep]
  calc ((p : ℚ) / q) ^ v.length *
        ((((p : ℚ) / q) * eval p q u + (c.val : ℚ) / q) + 1) +
        eval p q (v.map (odometerDigit p q))
      = ((p : ℚ) / q) ^ v.length * (((p : ℚ) / q) * eval p q u + (c.val : ℚ) / q) +
          (eval p q (v.map (odometerDigit p q)) + (((p : ℚ) / q) ^ v.length - 1)) + 1 := by
        ring
    _ = ((p : ℚ) / q) ^ v.length * (((p : ℚ) / q) * eval p q u + (c.val : ℚ) / q) +
          eval p q v + 1 := by
        rw [eval_map_odometerDigit_of_forall_le hq hpq hv]

/-- **General Rational-Base Odometer Theorem (trimmed form)**: if `0 < q < p`, `Nat.Coprime p q`,
and `trimZeros (u ++ [c] ++ v) = rep p q n` with `c.val < p - q` and `∀ d ∈ v, p - q ≤ d.val`,
then `u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)` trims to `rep p q (n + 1)`. -/
theorem trimZeros_rep_succ_of_decomp {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {u : List (Fin p)} {c : Fin p} {v : List (Fin p)}
    (hrep : trimZeros (u ++ [c] ++ v) = rep p q n) (hc : c.val < p - q)
    (hv : ∀ d ∈ v, p - q ≤ d.val) :
    trimZeros (u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)) = rep p q (n + 1) := by
  have hev_orig : eval p q (u ++ [c] ++ v) = (n : ℚ) := by
    rw [← eval_trimZeros, hrep, eval_rep hq hpq n]
  have hev_succ :
      eval p q (u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)) =
        ((n + 1 : ℕ) : ℚ) := by
    rw [eval_odometer_split hq hpq u hc hv, hev_orig]
    push_cast
    rfl
  exact trimZeros_eq_rep_of_eval_eq hq hpq hcop hev_succ

/-- **General Rational-Base Odometer Theorem (canonical form)**: under the hypotheses of
`trimZeros_rep_succ_of_decomp` together with `IsCanonical u`, we obtain the exact equality
`rep p q (n + 1) = u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)`. -/
theorem rep_succ_of_decomp {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {u : List (Fin p)} (hcu : IsCanonical u) {c : Fin p}
    {v : List (Fin p)} (hrep : trimZeros (u ++ [c] ++ v) = rep p q n) (hc : c.val < p - q)
    (hv : ∀ d ∈ v, p - q ≤ d.val) :
    rep p q (n + 1) = u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q) := by
  have htrim := trimZeros_rep_succ_of_decomp hq hpq hcop hrep hc hv
  have hcan : IsCanonical (u ++ [odometerDigit p q c] ++ v.map (odometerDigit p q)) := by
    cases u with
    | nil =>
      rw [List.nil_append, List.singleton_append, isCanonical_cons,
        odometerDigit_of_add_lt (by omega : c.val + q < p)]
      dsimp only
      omega
    | cons d u' =>
      rw [List.cons_append, List.cons_append, isCanonical_cons]
      exact (isCanonical_cons d u').mp hcu
  rw [← htrim, trimZeros_eq_self_iff.mpr hcan]

end Odometer

section LengthJump

/-- Every digit word `w : List (Fin p)` either has all digits `≥ p - q` or decomposes at its
rightmost digit `c < p - q` as `u ++ [c] ++ v` with all digits of `v` at least `p - q`. -/
theorem exists_rightmost_lt_sub (p q : ℕ) (w : List (Fin p)) :
    (∀ d ∈ w, p - q ≤ d.val) ∨
      ∃ u : List (Fin p), ∃ c : Fin p, ∃ v : List (Fin p),
        w = u ++ [c] ++ v ∧ c.val < p - q ∧ ∀ d ∈ v, p - q ≤ d.val := by
  induction w using List.reverseRecOn with
  | nil => left; intro d hd; simp at hd
  | append_singleton w' e ih =>
    rcases lt_or_ge e.val (p - q) with he | he
    · exact Or.inr ⟨w', e, [], by simp, he, fun d hd ↦ by simp at hd⟩
    · rcases ih with hw' | ⟨u, c, v, hEq, hc, hv⟩
      · left
        intro d hd
        rcases List.mem_append.mp hd with hmem | hmem
        · exact hw' d hmem
        · rw [List.mem_singleton.mp hmem]; exact he
      · refine Or.inr ⟨u, c, v ++ [e], ?_, hc, fun d hd ↦ ?_⟩
        · rw [hEq, List.append_assoc]
        · rcases List.mem_append.mp hd with hmem | hmem
          · exact hv d hmem
          · rw [List.mem_singleton.mp hmem]; exact he

/-- **Overflow odometer step**: when `0 < q < p`, `Nat.Coprime p q`, and every digit of
`rep p q n` is at least `p - q`, we have
`rep p q (n + 1) = ⟨q, hpq⟩ :: (rep p q n).map (odometerDigit p q)`. -/
theorem rep_succ_of_forall_ge {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (hge : ∀ d ∈ rep p q n, p - q ≤ d.val) :
    rep p q (n + 1) = ⟨q, hpq⟩ :: (rep p q n).map (odometerDigit p q) := by
  have hzero_lt : (⟨0, hq.trans hpq⟩ : Fin p).val < p - q := by
    dsimp only; omega
  have htrim :
      trimZeros ([] ++ [⟨0, hq.trans hpq⟩] ++ rep p q n) = rep p q n := by
    rw [List.nil_append, List.singleton_append, trimZeros_cons_zero _ rfl,
      trimZeros_eq_self_iff.mpr (isCanonical_rep p q n)]
  have hrep := rep_succ_of_decomp hq hpq hcop (isCanonical_nil p) htrim hzero_lt hge
  have hdig : odometerDigit p q ⟨0, hq.trans hpq⟩ = ⟨q, hpq⟩ := by
    rw [odometerDigit_of_add_lt (by dsimp only; omega)]
    simp
  rw [List.nil_append, List.singleton_append, hdig] at hrep
  exact hrep

/-- If `0 < q < p`, `Nat.Coprime p q`, and `rep p q n` contains at least one digit `< p - q`,
then `rep p q (n + 1)` has the same length as `rep p q n`. -/
theorem length_rep_succ_eq_of_exists_lt {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (hlt : ∃ d ∈ rep p q n, d.val < p - q) :
    (rep p q (n + 1)).length = (rep p q n).length := by
  rcases exists_rightmost_lt_sub p q (rep p q n) with hge | ⟨u, c, v, hEq, hc, hv⟩
  · obtain ⟨d, hd_mem, hd_lt⟩ := hlt
    exact False.elim (Nat.not_le_of_gt hd_lt (hge d hd_mem))
  · have hcan_rep : IsCanonical (u ++ [c] ++ v) := by
      rw [← hEq]; exact isCanonical_rep p q n
    have hcu : IsCanonical u := by
      rw [List.append_assoc] at hcan_rep
      exact hcan_rep.prefix
    have htrim : trimZeros (u ++ [c] ++ v) = rep p q n := by
      rw [← hEq, trimZeros_eq_self_iff.mpr (isCanonical_rep p q n)]
    have hsucc := rep_succ_of_decomp hq hpq hcop hcu htrim hc hv
    rw [hsucc, hEq]
    simp

/-- **Exact length-jump characterization (strict inequality)**: for `0 < q < p` and
`Nat.Coprime p q`, `(rep p q n).length < (rep p q (n + 1)).length` iff every digit of `rep p q n`
is at least `p - q`. -/
theorem length_rep_lt_succ_iff {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) :
    (rep p q n).length < (rep p q (n + 1)).length ↔ ∀ d ∈ rep p q n, p - q ≤ d.val := by
  constructor
  · intro hlt d hd
    by_contra hnot
    have heq := length_rep_succ_eq_of_exists_lt hq hpq hcop ⟨d, hd, Nat.lt_of_not_ge hnot⟩
    omega
  · intro hge
    rw [rep_succ_of_forall_ge hq hpq hcop hge, List.length_cons, List.length_map]
    omega

/-- **Exact length-jump characterization (`+1` equality)**: for `0 < q < p` and
`Nat.Coprime p q`, `(rep p q (n + 1)).length = (rep p q n).length + 1` iff every digit of
`rep p q n` is at least `p - q`. -/
theorem length_rep_succ_eq_add_one_iff {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) :
    (rep p q (n + 1)).length = (rep p q n).length + 1 ↔ ∀ d ∈ rep p q n, p - q ≤ d.val := by
  constructor
  · intro heq
    exact (length_rep_lt_succ_iff hq hpq hcop).mp (by omega)
  · intro hge
    rw [rep_succ_of_forall_ge hq hpq hcop hge, List.length_cons, List.length_map]

end LengthJump

section Witnesses

/-- Base-$3/2$ odometer length-jump witness `1 ↦ 2`: `rep 3 2 1 = [2]` jumps to
`rep 3 2 2 = [2, 1]`. -/
theorem rep_three_two_one_succ :
    rep 3 2 2 = ⟨2, by omega⟩ :: (rep 3 2 1).map (odometerDigit 3 2) ∧
      (rep 3 2 2).length = (rep 3 2 1).length + 1 := by
  have hge : ∀ d ∈ rep 3 2 1, 3 - 2 ≤ d.val := by
    rw [rep_three_two_one]; intro d hd
    rw [List.mem_singleton.mp hd]; decide
  have hcop : Nat.Coprime 3 2 := by decide
  exact ⟨rep_succ_of_forall_ge (by omega) (by omega) hcop hge,
    (length_rep_succ_eq_add_one_iff (by omega) (by omega) hcop).mpr hge⟩

/-- Base-$3/2$ odometer witness `2 ↦ 3`: `rep 3 2 2 = [2, 1]` jumps to
`rep 3 2 3 = [2, 1, 0]`. -/
theorem rep_three_two_two_succ :
    rep 3 2 3 = ⟨2, by omega⟩ :: (rep 3 2 2).map (odometerDigit 3 2) ∧
      (rep 3 2 3).length = (rep 3 2 2).length + 1 := by
  have hge : ∀ d ∈ rep 3 2 2, 3 - 2 ≤ d.val := by
    rw [rep_three_two_two]; intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · decide
    · rw [List.mem_singleton.mp hd']
  have hcop : Nat.Coprime 3 2 := by decide
  exact ⟨rep_succ_of_forall_ge (by omega) (by omega) hcop hge,
    (length_rep_succ_eq_add_one_iff (by omega) (by omega) hcop).mpr hge⟩

/-- Base-$3/2$ in-place odometer witness `3 ↦ 4`: `rep 3 2 3 = [2, 1, 0]` transitions to
`rep 3 2 4 = [2, 1, 2]` with unchanged length. -/
theorem rep_three_two_three_succ :
    rep 3 2 4 = [⟨2, by omega⟩, ⟨1, by omega⟩] ++ [odometerDigit 3 2 ⟨0, by omega⟩] ∧
      (rep 3 2 4).length = (rep 3 2 3).length := by
  refine ⟨?_, ?_⟩
  · rw [odometerDigit_three_two_zero, rep_three_two_four]; rfl
  · exact length_rep_succ_eq_of_exists_lt (by omega) (by omega) (by decide)
      ⟨⟨0, by omega⟩, by rw [rep_three_two_three]; simp, by decide⟩

/-- Base-$3/2$ odometer witness `4 ↦ 5`: `rep 3 2 4 = [2, 1, 2]` jumps to
`rep 3 2 5 = 2 :: (rep 3 2 4).map (odometerDigit 3 2)`. -/
theorem rep_three_two_four_succ :
    rep 3 2 5 = ⟨2, by omega⟩ :: (rep 3 2 4).map (odometerDigit 3 2) ∧
      (rep 3 2 5).length = (rep 3 2 4).length + 1 := by
  have hge : ∀ d ∈ rep 3 2 4, 3 - 2 ≤ d.val := by
    rw [rep_three_two_four]; intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  have hcop : Nat.Coprime 3 2 := by decide
  exact ⟨rep_succ_of_forall_ge (by omega) (by omega) hcop hge,
    (length_rep_succ_eq_add_one_iff (by omega) (by omega) hcop).mpr hge⟩

/-- Base-$3/2$ canonical representation of `5` is `[2, 1, 0, 1]`. -/
theorem rep_three_two_five :
    rep 3 2 5 = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] := by
  rw [rep_three_two_four_succ.1, rep_three_two_four, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil, odometerDigit_three_two_two, odometerDigit_three_two_one]

/-- Base-$10$ canonical representation of `99` is `[9, 9]`. -/
theorem rep_ten_ninety_nine : rep 10 1 99 = [⟨9, by omega⟩, ⟨9, by omega⟩] := by
  have h9 : rep 10 1 9 = [⟨9, by omega⟩] := by
    rw [rep_pos_rec (by omega) (by omega) (by omega)]; simp
  rw [rep_pos_rec (by omega) (by omega) (by omega)]
  have hdiv : (1 * 99) / 10 = 9 := rfl
  rw [hdiv, h9]; rfl

/-- Base-$10$ odometer witness `99 ↦ 100`: `rep 10 1 99 = [9, 9]` jumps to
`rep 10 1 100 = [1, 0, 0]`. -/
theorem rep_ten_hundred :
    rep 10 1 100 = [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] ∧
      (rep 10 1 100).length = (rep 10 1 99).length + 1 := by
  have hge : ∀ d ∈ rep 10 1 99, 10 - 1 ≤ d.val := by
    rw [rep_ten_ninety_nine]; intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · decide
    · rw [List.mem_singleton.mp hd']
  have hcop : Nat.Coprime 10 1 := by decide
  have hsucc := rep_succ_of_forall_ge (by omega) (by omega) hcop hge
  have h9 : odometerDigit 10 1 ⟨9, by omega⟩ = ⟨0, by omega⟩ := by ext; simp
  refine ⟨?_, (length_rep_succ_eq_add_one_iff (by omega) (by omega) hcop).mpr hge⟩
  rw [show (100 : ℕ) = 99 + 1 from rfl, hsucc, rep_ten_ninety_nine, List.map_cons,
    List.map_cons, List.map_nil, h9]

/-- Non-coprime `(4, 2)` sharpness witness: `eval_odometer_split` still holds on `[1, 0]`,
giving `[1, 2]` with `eval 4 2 [1, 2] = 2`, whereas `[1, 2] ≠ rep 4 2 2`. -/
theorem four_two_odometer_sharpness :
    eval 4 2 [⟨1, by omega⟩, ⟨2, by omega⟩] = 2 ∧
      [⟨1, by omega⟩, ⟨2, by omega⟩] ≠ rep 4 2 2 := by
  have hdig : odometerDigit 4 2 ⟨0, by omega⟩ = ⟨2, by omega⟩ :=
    odometerDigit_of_add_lt (by omega : 0 + 2 < 4)
  have hev := eval_odometer_split (by omega : 0 < 2) (by omega : 2 < 4) [⟨1, by omega⟩]
    (by decide : (⟨0, by omega⟩ : Fin 4).val < 4 - 2) (v := []) (fun d hd ↦ by simp at hd)
  simp only [List.map_nil, List.append_nil, List.cons_append, List.nil_append, hdig] at hev
  rw [eval_four_two_witness_left] at hev
  have hrep2 : rep 4 2 2 = [⟨2, by omega⟩, ⟨0, by omega⟩] := by
    rw [rep_pos_rec (by omega) (by omega) (by omega)]
    have hdiv : (2 * 2) / 4 = 1 := rfl
    rw [hdiv, rep_four_two_one]; rfl
  refine ⟨by linarith, ?_⟩
  rw [hrep2]
  decide

end Witnesses

end PaperLib.RationalBase
