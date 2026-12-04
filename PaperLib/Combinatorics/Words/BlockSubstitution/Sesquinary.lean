module

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.BlockSubstitution.RationalBase

/-!
# Rational-Base Block Substitutions, Sesquinary Thue–Morse Properties, and Open Problems

For integers $1 \le q < p$, the rational-base digit-sum sequence `PaperLib.Nat.ratBaseDigitSum p q`
is the unique right-infinite sequence on $\mathbb{N}$ starting at $0$ that is fixed by the
$q$-$p$-block substitution `PaperLib.Nat.ratBaseDigitSumSubst p q` sending
$(a_0, \dots, a_{q-1})$ to $(a_0, a_0 + 1, \dots, a_0 + p - 1)$. Reducing modulo $2$ intertwines
`ratBaseDigitSumSubst p q` with the binary $q$-$p$-block substitution
`PaperLib.Nat.ratBaseThueMorseSubst p q`, exhibiting `PaperLib.Nat.ratBaseThueMorse p q` as a
binary block-substitution fixed point.

Specializing to the sesquinary base $(p, q) = (3, 2)$ (`00, 01 ↦ 010` and `10, 11 ↦ 101`), we:
1. classify all fixed points of `PaperLib.Nat.sesquinaryThueMorseSubst` as
   `PaperLib.Nat.sesquinaryThueMorse` and its pointwise negation;
2. prove that `PaperLib.Nat.sesquinaryThueMorse` is mirror invariant
   (`PaperLib.InfiniteWord.IsBitComplInvariant`) via the iterated rational-base digit-sum shift
   identity and odd dyadic sesquinary digit sums;
3. exhibit the length-$15$ fifth power `(101)^5` at index $18$ of
   `PaperLib.Nat.sesquinaryThueMorse`, proving the critical-exponent lower bound
   $5 \le E(x_{3/2})$;
4. formulate the six canonical open conjectures of Dekking (2023) and Shallit on
   `PaperLib.Nat.sesquinaryThueMorse` together with their unconditional structural implications in
   Lean with standard Lean axioms.

## Main declarations

- `PaperLib.Nat.ratBaseDigitSumSubst`, `PaperLib.Nat.isFixedPoint_ratBaseDigitSumSubst`,
  `PaperLib.Nat.eq_ratBaseDigitSum_iff_isFixedPoint`:
  the $q$-$p$-block substitution on $\mathbb{N}$ and its unique fixed-point characterization of
  `PaperLib.Nat.ratBaseDigitSum p q`.
- `PaperLib.Nat.ratBaseThueMorseSubst`,
  `PaperLib.Nat.intertwines_ratBaseDigitSumSubst_ratBaseThueMorseSubst`,
  `PaperLib.Nat.isFixedPoint_ratBaseThueMorseSubst`:
  the binary $q$-$p$-block substitution intertwined by parity modulo $2$.
- `PaperLib.Nat.sesquinarySumSubst`, `PaperLib.Nat.sesquinaryThueMorseSubst`,
  `PaperLib.Nat.eq_sesquinaryDigitSum_iff_isFixedPoint`,
  `PaperLib.Nat.isFixedPoint_sesquinaryThueMorseSubst`,
  `PaperLib.Nat.isFixedPoint_sesquinaryThueMorseSubst_iff`:
  sesquinary $2$-$3$-block substitutions, explicit length-$2$ block evaluations, and complete
  fixed-point classification.
- `PaperLib.Nat.isBitComplInvariant_sesquinaryThueMorse`,
  `PaperLib.Nat.infSlice_sesquinaryThueMorse_eighteen_fifteen`,
  `PaperLib.Nat.isFactorOfInf_replicate_five_sesquinaryThueMorse`,
  `PaperLib.Nat.five_le_criticalExponent_sesquinaryThueMorse`:
  mirror invariance of `PaperLib.Nat.sesquinaryThueMorse`, explicit fifth-power factor `(101)^5`
  at offset $18$, and lower bound $5 \le E(x_{3/2})$.
- `PaperLib.Nat.DekkingSesquinaryReversalConjecture`,
  `PaperLib.Nat.DekkingSesquinaryUniformRecurrenceConjecture`,
  `PaperLib.Nat.DekkingSesquinaryFrequencyConjecture`,
  `PaperLib.Nat.DekkingSesquinaryFrequencyMirrorConjecture`,
  `PaperLib.Nat.DekkingSesquinaryFrequencyReversalConjecture`,
  `PaperLib.Nat.ShallitSesquinaryCriticalExponentConjecture`:
  open conjectures of Dekking and Shallit on `PaperLib.Nat.sesquinaryThueMorse` and their
  unconditional structural implications.

## References

* F. M. Dekking, *The Thue–Morse sequence in base 3/2*, `arXiv:2301.13563` (2023).
* S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo 1 and rational base number
  systems*, Israel Journal of Mathematics **168** (2008), 53–91,
  `doi:10.1007/s11856-008-1056-4`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press (2003), `doi:10.1017/cbo9780511546563`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Rational-Base Digit-Sum and Thue–Morse Block Substitutions -/

/-- The `q`-`p`-block substitution `Σ_{p,q}` on `ℕ` (`q ≥ 1`) sending each length-`q` block
`w : Fin q → ℕ` to `j ↦ w 0 + j.1` (`j : Fin p`). -/
def ratBaseDigitSumSubst (p q : ℕ) [NeZero q] : InfiniteWord.BlockSubst q p ℕ where
  rule w j := w 0 + j.1

/-- Explicit constructor formula for `ratBaseDigitSumSubst`. -/
theorem ratBaseDigitSumSubst_def (p q : ℕ) [NeZero q] :
    ratBaseDigitSumSubst p q = ⟨fun w j ↦ w 0 + j.1⟩ := by rfl

/-- Rule evaluation for `ratBaseDigitSumSubst`. -/
@[simp, grind =]
theorem ratBaseDigitSumSubst_rule (p q : ℕ) [NeZero q] (w : Fin q → ℕ) (j : Fin p) :
    (ratBaseDigitSumSubst p q).rule w j = w 0 + j.1 := by rfl

/-- For `1 ≤ q < p`, `ratBaseDigitSum p q` is a fixed point of `ratBaseDigitSumSubst p q`. -/
theorem isFixedPoint_ratBaseDigitSumSubst {p q : ℕ} [NeZero q] (hqp : q < p) :
    (ratBaseDigitSumSubst p q).IsFixedPoint (ratBaseDigitSum p q) := by
  rw [InfiniteWord.BlockSubst.isFixedPoint_iff]
  intro k j
  simp only [ratBaseDigitSumSubst_rule, Fin.val_zero, Nat.add_zero]
  exact ratBaseDigitSum_mul_add (NeZero.pos q) hqp j.isLt k

/-- **Unique fixed-point characterization of `ratBaseDigitSum`**: for `1 ≤ q < p`, a sequence
`z : ℕ → ℕ` equals `ratBaseDigitSum p q` if and only if `z 0 = 0` and `z` is a fixed point of
`ratBaseDigitSumSubst p q`. -/
theorem eq_ratBaseDigitSum_iff_isFixedPoint {p q : ℕ} [NeZero q] (hqp : q < p) {z : ℕ → ℕ} :
    z = ratBaseDigitSum p q ↔ z 0 = 0 ∧ (ratBaseDigitSumSubst p q).IsFixedPoint z := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨ratBaseDigitSum_zero p q, isFixedPoint_ratBaseDigitSumSubst hqp⟩
  · rintro ⟨hz0, hfix⟩
    have hq : 0 < q := NeZero.pos q
    have hp : 0 < p := hq.trans hqp
    rw [InfiniteWord.BlockSubst.isFixedPoint_iff] at hfix
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_zero_or_pos n with rfl | hn
      · rw [hz0, ratBaseDigitSum_zero]
      · let j : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
        have hstep : z (p * (n / p) + j.1) = z (q * (n / p)) + j.1 := by
          simpa only [ratBaseDigitSumSubst_rule, Fin.val_zero, Nat.add_zero] using
            hfix (n / p) j
        calc
          z n = z (p * (n / p) + j.1) := congrArg z (Nat.div_add_mod n p).symm
          _ = z (q * (n / p)) + j.1 := hstep
          _ = ratBaseDigitSum p q (q * (n / p)) + j.1 := by
            rw [ih (q * (n / p)) (ratBaseStep_lt hq hqp hn)]
          _ = ratBaseDigitSum p q (p * (n / p) + j.1) :=
            (ratBaseDigitSum_mul_add hq hqp j.isLt (n / p)).symm
          _ = ratBaseDigitSum p q n := congrArg (ratBaseDigitSum p q) (Nat.div_add_mod n p)

/-- The binary `q`-`p`-block substitution `κ_{p,q}` on `Bool` (`q ≥ 1`) sending an input block
`w : Fin q → Bool` to `j ↦ decide (((if w 0 then 1 else 0) + j.1) % 2 = 1)` (`j : Fin p`). -/
def ratBaseThueMorseSubst (p q : ℕ) [NeZero q] : InfiniteWord.BlockSubst q p Bool where
  rule w j := decide (((if w 0 then 1 else 0) + j.1) % 2 = 1)

/-- Explicit constructor formula for `ratBaseThueMorseSubst`. -/
theorem ratBaseThueMorseSubst_def (p q : ℕ) [NeZero q] :
    ratBaseThueMorseSubst p q =
      ⟨fun w j ↦ decide (((if w 0 then 1 else 0) + j.1) % 2 = 1)⟩ := by rfl

/-- Rule evaluation for `ratBaseThueMorseSubst`. -/
@[simp, grind =]
theorem ratBaseThueMorseSubst_rule (p q : ℕ) [NeZero q] (w : Fin q → Bool) (j : Fin p) :
    (ratBaseThueMorseSubst p q).rule w j =
      decide (((if w 0 then 1 else 0) + j.1) % 2 = 1) := by rfl

/-- Parity modulo `2` (`a ↦ decide (a % 2 = 1)`) intertwines `ratBaseDigitSumSubst p q` and
`ratBaseThueMorseSubst p q`. -/
theorem intertwines_ratBaseDigitSumSubst_ratBaseThueMorseSubst (p q : ℕ) [NeZero q] :
    (ratBaseDigitSumSubst p q).Intertwines (ratBaseThueMorseSubst p q)
      (fun a ↦ decide (a % 2 = 1)) := by
  rw [InfiniteWord.BlockSubst.intertwines_iff]
  intro w j
  simp only [ratBaseDigitSumSubst_rule, ratBaseThueMorseSubst_rule, Function.comp_apply]
  rcases Nat.mod_two_eq_zero_or_one (w 0) with hw | hw <;>
    rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
    simp [Nat.add_mod, hw, hj]

/-- For `1 ≤ q < p`, `ratBaseThueMorse p q` is a fixed point of `ratBaseThueMorseSubst p q`. -/
theorem isFixedPoint_ratBaseThueMorseSubst {p q : ℕ} [NeZero q] (hqp : q < p) :
    (ratBaseThueMorseSubst p q).IsFixedPoint (ratBaseThueMorse p q) := by
  have h := (intertwines_ratBaseDigitSumSubst_ratBaseThueMorseSubst p q).isFixedPoint_comp
    (isFixedPoint_ratBaseDigitSumSubst hqp)
  have heq : (fun a ↦ decide (a % 2 = 1)) ∘ ratBaseDigitSum p q = ratBaseThueMorse p q := by
    funext n
    exact (ratBaseThueMorse_def p q n).symm
  rwa [heq] at h

/-! ### 2. Sesquinary (`2`-`3`) Block Substitutions, Mirror Invariance, and Fifth Power -/

/-- The sesquinary `2`-`3`-block substitution on `ℕ` sending `(a₀, a₁)` to `(a₀, a₀ + 1, a₀ + 2)`.
-/
def sesquinarySumSubst : InfiniteWord.BlockSubst 2 3 ℕ := ratBaseDigitSumSubst 3 2

/-- Explicit formula for `sesquinarySumSubst`. -/
theorem sesquinarySumSubst_def : sesquinarySumSubst = ratBaseDigitSumSubst 3 2 := by rfl

/-- The sesquinary `2`-`3`-block substitution on `Bool` (`00, 01 ↦ 010` and `10, 11 ↦ 101`). -/
def sesquinaryThueMorseSubst : InfiniteWord.BlockSubst 2 3 Bool := ratBaseThueMorseSubst 3 2

/-- Explicit formula for `sesquinaryThueMorseSubst`. -/
theorem sesquinaryThueMorseSubst_def :
    sesquinaryThueMorseSubst = ratBaseThueMorseSubst 3 2 := by rfl

/-- On any `2`-letter input block `w : Fin 2 → Bool`, `sesquinaryThueMorseSubst.wordRule w` equals
`[w 0, !w 0, w 0]`. -/
@[simp, grind =]
theorem wordRule_sesquinaryThueMorseSubst (w : Fin 2 → Bool) :
    sesquinaryThueMorseSubst.wordRule w = [w 0, !w 0, w 0] := by
  rw [InfiniteWord.BlockSubst.wordRule_def, sesquinaryThueMorseSubst_def]
  cases h : w 0 <;> simp [List.ofFn_succ, h]

/-- Block evaluation `00 ↦ 010` for `sesquinaryThueMorseSubst`. -/
@[simp, grind =]
theorem expandTrunc_sesquinaryThueMorseSubst_false_false :
    sesquinaryThueMorseSubst.expandTrunc [false, false] = [false, true, false] := by decide

/-- Block evaluation `01 ↦ 010` for `sesquinaryThueMorseSubst`. -/
@[simp, grind =]
theorem expandTrunc_sesquinaryThueMorseSubst_false_true :
    sesquinaryThueMorseSubst.expandTrunc [false, true] = [false, true, false] := by decide

/-- Block evaluation `10 ↦ 101` for `sesquinaryThueMorseSubst`. -/
@[simp, grind =]
theorem expandTrunc_sesquinaryThueMorseSubst_true_false :
    sesquinaryThueMorseSubst.expandTrunc [true, false] = [true, false, true] := by decide

/-- Block evaluation `11 ↦ 101` for `sesquinaryThueMorseSubst`. -/
@[simp, grind =]
theorem expandTrunc_sesquinaryThueMorseSubst_true_true :
    sesquinaryThueMorseSubst.expandTrunc [true, true] = [true, false, true] := by decide

/-- Unique fixed-point characterization of `sesquinaryDigitSum` under `sesquinarySumSubst`. -/
theorem eq_sesquinaryDigitSum_iff_isFixedPoint {z : ℕ → ℕ} :
    z = sesquinaryDigitSum ↔ z 0 = 0 ∧ sesquinarySumSubst.IsFixedPoint z := by
  have hsum : sesquinaryDigitSum = ratBaseDigitSum 3 2 := funext sesquinaryDigitSum_def
  rw [hsum, sesquinarySumSubst_def]
  exact eq_ratBaseDigitSum_iff_isFixedPoint (p := 3) (q := 2) (by decide)

/-- `sesquinaryThueMorse` is a fixed point of `sesquinaryThueMorseSubst`. -/
theorem isFixedPoint_sesquinaryThueMorseSubst :
    sesquinaryThueMorseSubst.IsFixedPoint sesquinaryThueMorse := by
  have htm : sesquinaryThueMorse = ratBaseThueMorse 3 2 := funext sesquinaryThueMorse_def
  rw [htm, sesquinaryThueMorseSubst_def]
  exact isFixedPoint_ratBaseThueMorseSubst (p := 3) (q := 2) (by decide)

private lemma intertwines_not_sesquinaryThueMorseSubst :
    sesquinaryThueMorseSubst.Intertwines sesquinaryThueMorseSubst (!·) := by
  rw [InfiniteWord.BlockSubst.intertwines_iff, sesquinaryThueMorseSubst_def]
  intro w j
  simp only [ratBaseThueMorseSubst_rule]
  fin_cases j <;> rcases Bool.dichotomy (w 0) with hw | hw <;> simp [hw]

private lemma eq_sesquinaryThueMorse_of_isFixedPoint_of_zero {z : ℕ → Bool}
    (hfix : sesquinaryThueMorseSubst.IsFixedPoint z) (hz0 : z 0 = false) :
    z = sesquinaryThueMorse := by
  have htm := isFixedPoint_sesquinaryThueMorseSubst
  rw [InfiniteWord.BlockSubst.isFixedPoint_iff] at hfix htm
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · rw [hz0, sesquinaryThueMorse_zero]
    · let j : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
      have hdiv : 3 * (n / 3) + j.1 = n := Nat.div_add_mod n 3
      have hlt : 2 * (n / 3) < n := ratBaseStep_lt (by decide) (by decide) hn
      have hz_step := hfix (n / 3) j
      have htm_step := htm (n / 3) j
      rw [← hdiv, hz_step, htm_step, sesquinaryThueMorseSubst_def, ratBaseThueMorseSubst_rule,
        ratBaseThueMorseSubst_rule]
      simp only [Fin.val_zero, Nat.add_zero, ih (2 * (n / 3)) hlt]

/-- Complete classification of fixed points of `sesquinaryThueMorseSubst`: a binary sequence `z` is
fixed by `sesquinaryThueMorseSubst` iff `z` is `sesquinaryThueMorse` or its pointwise negation. -/
theorem isFixedPoint_sesquinaryThueMorseSubst_iff {z : ℕ → Bool} :
    sesquinaryThueMorseSubst.IsFixedPoint z ↔
      z = sesquinaryThueMorse ∨ z = fun n ↦ !sesquinaryThueMorse n := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · cases hz0 : z 0
    · exact Or.inl (eq_sesquinaryThueMorse_of_isFixedPoint_of_zero hfix hz0)
    · right
      have hnot_fix : sesquinaryThueMorseSubst.IsFixedPoint ((!·) ∘ z) :=
        intertwines_not_sesquinaryThueMorseSubst.isFixedPoint_comp hfix
      have hnot0 : ((!·) ∘ z) 0 = false := by simp [hz0]
      have heq := eq_sesquinaryThueMorse_of_isFixedPoint_of_zero hnot_fix hnot0
      funext n
      simpa using congrArg (!·) (congrFun heq n)
  · rintro (rfl | rfl)
    · exact isFixedPoint_sesquinaryThueMorseSubst
    · exact intertwines_not_sesquinaryThueMorseSubst.isFixedPoint_comp
        isFixedPoint_sesquinaryThueMorseSubst

/-- **Mirror invariance of the sesquinary Thue–Morse sequence**: every finite factor `w` of
`sesquinaryThueMorse` has its bitwise complement `w.bitCompl` also occurring as a factor of
`sesquinaryThueMorse`. -/
theorem isBitComplInvariant_sesquinaryThueMorse :
    InfiniteWord.IsBitComplInvariant sesquinaryThueMorse := by
  rw [InfiniteWord.isBitComplInvariant_iff]
  intro w hw
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp hw
  let k := i + w.length
  obtain ⟨Q, hQ⟩ := exists_sesquinaryDigitSum_two_pow_mul_odd k
  rw [← hi]
  refine List.isFactorOfInf_iff.mpr ⟨3 ^ k * Q + i, ?_⟩
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · simp [List.bitCompl_def]
  · rw [List.length_infSlice] at hj₁
    have hlen : (List.infSlice sesquinaryThueMorse i w.length).bitCompl.length = w.length := by
      simp [List.bitCompl_def]
    have : j < w.length := hlen ▸ hj₁
    have hstep : (ratBaseStep 3 2)^[k] (i + j) = 0 :=
      iterate_ratBaseStep_eq_zero_of_le (by decide) (by decide) (by omega)
    have hsum :
        sesquinaryDigitSum (3 ^ k * Q + i + j) =
          sesquinaryDigitSum (2 ^ k * Q) + sesquinaryDigitSum (i + j) := by
      rw [Nat.add_assoc, sesquinaryDigitSum_def, sesquinaryDigitSum_def, sesquinaryDigitSum_def]
      exact ratBaseDigitSum_pow_mul_add (by decide) (by decide) hstep Q
    have hflip : sesquinaryThueMorse (3 ^ k * Q + i + j) = !sesquinaryThueMorse (i + j) := by
      rw [sesquinaryThueMorse_def, sesquinaryThueMorse_def, ratBaseThueMorse_def,
        ratBaseThueMorse_def, ← sesquinaryDigitSum_def, ← sesquinaryDigitSum_def, hsum]
      rcases Nat.mod_two_eq_zero_or_one (sesquinaryDigitSum (i + j)) with hs | hs <;>
        simp [Nat.add_mod, hQ, hs]
    rw [List.getElem_infSlice, hflip]
    simp [List.bitCompl_def, List.getElem_infSlice]

/-- Explicit fifth-power factor `(101)^5` of length `15` starting at index `18` of
`sesquinaryThueMorse`. -/
theorem infSlice_sesquinaryThueMorse_eighteen_fifteen :
    List.infSlice sesquinaryThueMorse 18 15 = (List.replicate 5 [true, false, true]).flatten := by
  have ht2 : sesquinaryThueMorse 2 = false := by
    simpa using sesquinaryThueMorse_three_mul_add_two 0
  have ht4 : sesquinaryThueMorse 4 = true := by
    simpa [ht2] using sesquinaryThueMorse_three_mul_add_one 1
  have ht6 : sesquinaryThueMorse 6 = true := by
    simpa [ht4] using sesquinaryThueMorse_three_mul 2
  have ht8 : sesquinaryThueMorse 8 = true := by
    simpa [ht4] using sesquinaryThueMorse_three_mul_add_two 2
  have ht10 : sesquinaryThueMorse 10 = false := by
    simpa [ht6] using sesquinaryThueMorse_three_mul_add_one 3
  have ht12 : sesquinaryThueMorse 12 = true := by
    simpa [ht8] using sesquinaryThueMorse_three_mul 4
  have ht14 : sesquinaryThueMorse 14 = true := by
    simpa [ht8] using sesquinaryThueMorse_three_mul_add_two 4
  have ht16 : sesquinaryThueMorse 16 = true := by
    simpa [ht10] using sesquinaryThueMorse_three_mul_add_one 5
  have ht18 : sesquinaryThueMorse 18 = true := by
    simpa [ht12] using sesquinaryThueMorse_three_mul 6
  have ht19 : sesquinaryThueMorse 19 = false := by
    simpa [ht12] using sesquinaryThueMorse_three_mul_add_one 6
  have ht20 : sesquinaryThueMorse 20 = true := by
    simpa [ht12] using sesquinaryThueMorse_three_mul_add_two 6
  have ht21 : sesquinaryThueMorse 21 = true := by
    simpa [ht14] using sesquinaryThueMorse_three_mul 7
  have ht22 : sesquinaryThueMorse 22 = false := by
    simpa [ht14] using sesquinaryThueMorse_three_mul_add_one 7
  have ht23 : sesquinaryThueMorse 23 = true := by
    simpa [ht14] using sesquinaryThueMorse_three_mul_add_two 7
  have ht24 : sesquinaryThueMorse 24 = true := by
    simpa [ht16] using sesquinaryThueMorse_three_mul 8
  have ht25 : sesquinaryThueMorse 25 = false := by
    simpa [ht16] using sesquinaryThueMorse_three_mul_add_one 8
  have ht26 : sesquinaryThueMorse 26 = true := by
    simpa [ht16] using sesquinaryThueMorse_three_mul_add_two 8
  have ht27 : sesquinaryThueMorse 27 = true := by
    simpa [ht18] using sesquinaryThueMorse_three_mul 9
  have ht28 : sesquinaryThueMorse 28 = false := by
    simpa [ht18] using sesquinaryThueMorse_three_mul_add_one 9
  have ht29 : sesquinaryThueMorse 29 = true := by
    simpa [ht18] using sesquinaryThueMorse_three_mul_add_two 9
  have ht30 : sesquinaryThueMorse 30 = true := by
    simpa [ht20] using sesquinaryThueMorse_three_mul 10
  have ht31 : sesquinaryThueMorse 31 = false := by
    simpa [ht20] using sesquinaryThueMorse_three_mul_add_one 10
  have ht32 : sesquinaryThueMorse 32 = true := by
    simpa [ht20] using sesquinaryThueMorse_three_mul_add_two 10
  rw [List.infSlice_eq_ofFn]
  simp [List.ofFn_succ, ht18, ht19, ht20, ht21, ht22, ht23, ht24, ht25, ht26, ht27, ht28, ht29,
    ht30, ht31, ht32]

/-- The fifth power `(List.replicate 5 [true, false, true]).flatten` occurs as a factor of
`sesquinaryThueMorse`. -/
theorem isFactorOfInf_replicate_five_sesquinaryThueMorse :
    List.IsFactorOfInf (List.replicate 5 [true, false, true]).flatten sesquinaryThueMorse :=
  List.isFactorOfInf_iff.mpr ⟨18, infSlice_sesquinaryThueMorse_eighteen_fifteen⟩

/-- **Fifth-power lower bound on the critical exponent of `sesquinaryThueMorse`**:
`5 ≤ criticalExponent sesquinaryThueMorse`. -/
theorem five_le_criticalExponent_sesquinaryThueMorse :
    (5 : ENNReal) ≤ InfiniteWord.criticalExponent sesquinaryThueMorse :=
  InfiniteWord.le_criticalExponent_of_replicate_flatten (List.cons_ne_nil true _)
    isFactorOfInf_replicate_five_sesquinaryThueMorse

/-! ### 3. Open Conjectures of Dekking and Shallit and Unconditional Structural Implications -/

/-- **Dekking's sesquinary reversal conjecture**: `sesquinaryThueMorse` is reversal invariant, i.e.,
for every finite factor `w` of `sesquinaryThueMorse`, `w.reverse` also occurs in
`sesquinaryThueMorse` (F. M. Dekking, *"The Thue–Morse sequence in base 3/2"*, J. Integer Seq. 26
(2023), Art. 23.2.3, arXiv:2301.13563). -/
def DekkingSesquinaryReversalConjecture : Prop :=
  InfiniteWord.IsReversalInvariant sesquinaryThueMorse

/-- Definitional unfolding of `DekkingSesquinaryReversalConjecture`. -/
theorem dekkingSesquinaryReversalConjecture_def :
    DekkingSesquinaryReversalConjecture = InfiniteWord.IsReversalInvariant sesquinaryThueMorse := by
  rfl

/-- Logical unfolding equivalence for `DekkingSesquinaryReversalConjecture`. -/
@[simp, grind =]
theorem dekkingSesquinaryReversalConjecture_iff :
    DekkingSesquinaryReversalConjecture ↔ InfiniteWord.IsReversalInvariant sesquinaryThueMorse := by
  exact Iff.rfl

/-- **Dekking's sesquinary uniform recurrence conjecture**: `sesquinaryThueMorse` is uniformly
recurrent (F. M. Dekking, *"The Thue–Morse sequence in base 3/2"*, J. Integer Seq. 26 (2023),
Art. 23.2.3, arXiv:2301.13563). -/
def DekkingSesquinaryUniformRecurrenceConjecture : Prop :=
  _root_.InfiniteWord.IsUniformlyRecurrentOneSided sesquinaryThueMorse

/-- Definitional unfolding of `DekkingSesquinaryUniformRecurrenceConjecture`. -/
theorem dekkingSesquinaryUniformRecurrenceConjecture_def :
    DekkingSesquinaryUniformRecurrenceConjecture =
      _root_.InfiniteWord.IsUniformlyRecurrentOneSided sesquinaryThueMorse := by rfl

/-- Logical unfolding equivalence for `DekkingSesquinaryUniformRecurrenceConjecture`. -/
@[simp, grind =]
theorem dekkingSesquinaryUniformRecurrenceConjecture_iff :
    DekkingSesquinaryUniformRecurrenceConjecture ↔
      _root_.InfiniteWord.IsUniformlyRecurrentOneSided sesquinaryThueMorse := by exact Iff.rfl

/-- **Dekking's sesquinary factor-frequency conjecture**: every binary word `w : List Bool` admits a
limiting factor frequency in `sesquinaryThueMorse`, with `[false, false]` having frequency `1 / 10`
and `[false, true]` having frequency `4 / 10` (F. M. Dekking, *"The Thue–Morse sequence in base
3/2"*, J. Integer Seq. 26 (2023), Art. 23.2.3, arXiv:2301.13563). -/
def DekkingSesquinaryFrequencyConjecture : Prop :=
  (∀ w : List Bool, ∃ μ : ℝ, InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ) ∧
    InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, false] (1 / 10) ∧
    InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, true] (4 / 10)

/-- Definitional unfolding of `DekkingSesquinaryFrequencyConjecture`. -/
theorem dekkingSesquinaryFrequencyConjecture_def :
    DekkingSesquinaryFrequencyConjecture =
      ((∀ w : List Bool, ∃ μ : ℝ, InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, false] (1 / 10) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, true] (4 / 10)) := by rfl

/-- Logical unfolding equivalence for `DekkingSesquinaryFrequencyConjecture`. -/
@[grind =]
theorem dekkingSesquinaryFrequencyConjecture_iff :
    DekkingSesquinaryFrequencyConjecture ↔
      (∀ w : List Bool, ∃ μ : ℝ, InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, false] (1 / 10) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, true] (4 / 10) := by exact Iff.rfl

/-- Equivalence between quantifying over all binary words and quantifying over occurring factors in
`DekkingSesquinaryFrequencyConjecture` (since non-occurring words automatically have frequency
`0`). -/
theorem dekkingSesquinaryFrequencyConjecture_iff_isFactorOfInf :
    DekkingSesquinaryFrequencyConjecture ↔
      (∀ w : List Bool, List.IsFactorOfInf w sesquinaryThueMorse →
        ∃ μ : ℝ, InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, false] (1 / 10) ∧
        InfiniteWord.HasWordFrequency sesquinaryThueMorse [false, true] (4 / 10) := by
  rw [dekkingSesquinaryFrequencyConjecture_iff]
  refine and_congr_left fun _ ↦ ⟨fun h w _ ↦ h w, fun h w ↦ ?_⟩
  by_cases hw : List.IsFactorOfInf w sesquinaryThueMorse
  · exact h w hw
  · exact ⟨0, InfiniteWord.hasWordFrequency_zero_of_not_isFactorOfInf hw⟩

/-- **Dekking's sesquinary frequency mirror-invariance conjecture**: limiting factor frequencies in
`sesquinaryThueMorse` are invariant under bitwise complementation `w ↦ w.bitCompl` (F. M. Dekking,
*"The Thue–Morse sequence in base 3/2"*, J. Integer Seq. 26 (2023), Art. 23.2.3,
arXiv:2301.13563). -/
def DekkingSesquinaryFrequencyMirrorConjecture : Prop :=
  ∀ (w : List Bool) (μ : ℝ),
    InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
      InfiniteWord.HasWordFrequency sesquinaryThueMorse w.bitCompl μ

/-- Definitional unfolding of `DekkingSesquinaryFrequencyMirrorConjecture`. -/
theorem dekkingSesquinaryFrequencyMirrorConjecture_def :
    DekkingSesquinaryFrequencyMirrorConjecture =
      ∀ (w : List Bool) (μ : ℝ),
        InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
          InfiniteWord.HasWordFrequency sesquinaryThueMorse w.bitCompl μ := by rfl

/-- Logical unfolding equivalence for `DekkingSesquinaryFrequencyMirrorConjecture`. -/
@[grind =]
theorem dekkingSesquinaryFrequencyMirrorConjecture_iff :
    DekkingSesquinaryFrequencyMirrorConjecture ↔
      ∀ (w : List Bool) (μ : ℝ),
        InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
          InfiniteWord.HasWordFrequency sesquinaryThueMorse w.bitCompl μ := by exact Iff.rfl

/-- **Dekking's sesquinary frequency reversal-invariance conjecture**: limiting factor frequencies
in `sesquinaryThueMorse` are invariant under word reversal `w ↦ w.reverse` (F. M. Dekking, *"The
Thue–Morse sequence in base 3/2"*, J. Integer Seq. 26 (2023), Art. 23.2.3, arXiv:2301.13563). -/
def DekkingSesquinaryFrequencyReversalConjecture : Prop :=
  ∀ (w : List Bool) (μ : ℝ),
    InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
      InfiniteWord.HasWordFrequency sesquinaryThueMorse w.reverse μ

/-- Definitional unfolding of `DekkingSesquinaryFrequencyReversalConjecture`. -/
theorem dekkingSesquinaryFrequencyReversalConjecture_def :
    DekkingSesquinaryFrequencyReversalConjecture =
      ∀ (w : List Bool) (μ : ℝ),
        InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
          InfiniteWord.HasWordFrequency sesquinaryThueMorse w.reverse μ := by rfl

/-- Logical unfolding equivalence for `DekkingSesquinaryFrequencyReversalConjecture`. -/
@[grind =]
theorem dekkingSesquinaryFrequencyReversalConjecture_iff :
    DekkingSesquinaryFrequencyReversalConjecture ↔
      ∀ (w : List Bool) (μ : ℝ),
        InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ ↔
          InfiniteWord.HasWordFrequency sesquinaryThueMorse w.reverse μ := by exact Iff.rfl

/-- **Shallit's sesquinary critical-exponent conjecture**: the critical exponent of
`sesquinaryThueMorse` equals `5` (posed by J. Shallit; see F. M. Dekking, *"The Thue–Morse sequence
in base 3/2"*, J. Integer Seq. 26 (2023), Art. 23.2.3, arXiv:2301.13563). -/
def ShallitSesquinaryCriticalExponentConjecture : Prop :=
  InfiniteWord.criticalExponent sesquinaryThueMorse = 5

/-- Definitional unfolding of `ShallitSesquinaryCriticalExponentConjecture`. -/
theorem shallitSesquinaryCriticalExponentConjecture_def :
    ShallitSesquinaryCriticalExponentConjecture =
      (InfiniteWord.criticalExponent sesquinaryThueMorse = 5) := by rfl

/-- Logical unfolding equivalence for `ShallitSesquinaryCriticalExponentConjecture`. -/
@[simp, grind =]
theorem shallitSesquinaryCriticalExponentConjecture_iff :
    ShallitSesquinaryCriticalExponentConjecture ↔
      InfiniteWord.criticalExponent sesquinaryThueMorse = 5 := by exact Iff.rfl

/-- Under `DekkingSesquinaryFrequencyConjecture`, `[false]` has limiting factor frequency `1 / 2` in
`sesquinaryThueMorse`. -/
theorem hasWordFrequency_sesquinaryThueMorse_false_of_frequencyConjecture
    (hC3 : DekkingSesquinaryFrequencyConjecture) :
    InfiniteWord.HasWordFrequency sesquinaryThueMorse [false] (1 / 2) := by
  have hsum := InfiniteWord.HasWordFrequency.bool_append_add (w := [false]) hC3.2.1 hC3.2.2
  convert hsum using 1
  norm_num

/-- Under `DekkingSesquinaryFrequencyConjecture`, `[true]` has limiting factor frequency `1 / 2` in
`sesquinaryThueMorse`. -/
theorem hasWordFrequency_sesquinaryThueMorse_true_of_frequencyConjecture
    (hC3 : DekkingSesquinaryFrequencyConjecture) :
    InfiniteWord.HasWordFrequency sesquinaryThueMorse [true] (1 / 2) := by
  have h0 := hasWordFrequency_sesquinaryThueMorse_false_of_frequencyConjecture hC3
  obtain ⟨μ₁, h1⟩ := hC3.1 [true]
  have hnil := InfiniteWord.HasWordFrequency.bool_append_add (w := []) h0 h1
  have hsum : (1 / 2 : ℝ) + μ₁ = 1 :=
    hnil.unique (InfiniteWord.hasWordFrequency_nil sesquinaryThueMorse)
  have hμ₁ : μ₁ = 1 / 2 := by linarith
  rwa [← hμ₁]

/-- Under `DekkingSesquinaryFrequencyConjecture` together with either
`DekkingSesquinaryFrequencyMirrorConjecture` or `DekkingSesquinaryFrequencyReversalConjecture`,
`[true, false]` has limiting frequency `4 / 10` and `[true, true]` has limiting frequency `1 / 10`
in `sesquinaryThueMorse`. -/
theorem hasWordFrequency_sesquinaryThueMorse_true_pair_of_mirror_or_reversal
    (hC3 : DekkingSesquinaryFrequencyConjecture)
    (hSym : DekkingSesquinaryFrequencyMirrorConjecture ∨
      DekkingSesquinaryFrequencyReversalConjecture) :
    InfiniteWord.HasWordFrequency sesquinaryThueMorse [true, false] (4 / 10) ∧
      InfiniteWord.HasWordFrequency sesquinaryThueMorse [true, true] (1 / 10) := by
  rcases hSym with hC4 | hC5
  · exact ⟨(hC4 [false, true] (4 / 10)).mp hC3.2.2, (hC4 [false, false] (1 / 10)).mp hC3.2.1⟩
  · have h10 : InfiniteWord.HasWordFrequency sesquinaryThueMorse [true, false] (4 / 10) :=
      (hC5 [false, true] (4 / 10)).mp hC3.2.2
    obtain ⟨μ₁₁, h11⟩ := hC3.1 [true, true]
    have h1 := hasWordFrequency_sesquinaryThueMorse_true_of_frequencyConjecture hC3
    have hsum : (4 / 10 : ℝ) + μ₁₁ = 1 / 2 :=
      (InfiniteWord.HasWordFrequency.bool_append_add (w := [true]) h10 h11).unique h1
    have hμ₁₁ : μ₁₁ = 1 / 10 := by linarith
    exact ⟨h10, hμ₁₁ ▸ h11⟩

/-- Under `DekkingSesquinaryUniformRecurrenceConjecture` and `DekkingSesquinaryFrequencyConjecture`,
every occurring factor of `sesquinaryThueMorse` admits a strictly positive limiting frequency. -/
theorem exists_pos_hasWordFrequency_of_uniformRecurrence_of_frequencyConjecture
    (hC2 : DekkingSesquinaryUniformRecurrenceConjecture)
    (hC3 : DekkingSesquinaryFrequencyConjecture)
    {w : List Bool} (hw : List.IsFactorOfInf w sesquinaryThueMorse) :
    ∃ μ : ℝ, 0 < μ ∧ InfiniteWord.HasWordFrequency sesquinaryThueMorse w μ := by
  obtain ⟨μ, hμ⟩ := hC3.1 w
  exact ⟨μ, hμ.pos_of_isUniformlyRecurrentOneSided hC2 hw, hμ⟩

/-- Together, `DekkingSesquinaryUniformRecurrenceConjecture`,
`DekkingSesquinaryFrequencyConjecture`, and `DekkingSesquinaryFrequencyReversalConjecture` imply
`DekkingSesquinaryReversalConjecture`. -/
theorem dekkingSesquinaryReversalConjecture_of_uniformRecurrence_of_frequency_of_reversal
    (hC2 : DekkingSesquinaryUniformRecurrenceConjecture)
    (hC3 : DekkingSesquinaryFrequencyConjecture)
    (hC5 : DekkingSesquinaryFrequencyReversalConjecture) :
    DekkingSesquinaryReversalConjecture := by
  exact InfiniteWord.isReversalInvariant_of_isUniformlyRecurrentOneSided hC2
    (fun w _ ↦ hC3.1 w) (fun w μ hμ ↦ (hC5 w μ).mp hμ)

/-- Under `ShallitSesquinaryCriticalExponentConjecture`, `5` is the greatest integer `k : ℕ` for
which `(List.replicate k u).flatten` (`u ≠ []`) occurs as a factor of `sesquinaryThueMorse`. -/
theorem isGreatest_replicate_sesquinaryThueMorse_of_shallitConjecture
    (hC6 : ShallitSesquinaryCriticalExponentConjecture) :
    IsGreatest
      { k : ℕ | ∃ u : List Bool,
        u ≠ [] ∧ List.IsFactorOfInf (List.replicate k u).flatten sesquinaryThueMorse } 5 := by
  refine ⟨⟨[true, false, true], List.cons_ne_nil _ _,
    isFactorOfInf_replicate_five_sesquinaryThueMorse⟩, fun k ⟨u, hu, hfac⟩ ↦ ?_⟩
  have hle := InfiniteWord.le_criticalExponent_of_replicate_flatten hu hfac
  rw [shallitSesquinaryCriticalExponentConjecture_def.mp hC6] at hle
  exact Nat.cast_le.mp (by simpa using hle : (k : ENNReal) ≤ ((5 : ℕ) : ENNReal))

/-- Under `ShallitSesquinaryCriticalExponentConjecture`, `5` is the greatest integer `k : ℕ` for
which `sesquinaryThueMorse` contains a nonempty `k`-power (`PaperLib.List.IsWordPower k w`,
`w ≠ []`). -/
theorem isGreatest_isWordPower_sesquinaryThueMorse_of_shallitConjecture
    (hC6 : ShallitSesquinaryCriticalExponentConjecture) :
    IsGreatest
      { k : ℕ | ∃ w : List Bool,
        w ≠ [] ∧ PaperLib.List.IsWordPower k w ∧
          List.IsFactorOfInf w sesquinaryThueMorse } 5 := by
  refine InfiniteWord.isGreatest_wordPower_of_criticalExponent_eq (K := 5)
    (by simpa using hC6) ?_
  exact ⟨(List.replicate 5 [true, false, true]).flatten, by decide,
    PaperLib.List.isWordPower_iff.mpr ⟨[true, false, true], rfl⟩,
    isFactorOfInf_replicate_five_sesquinaryThueMorse⟩

/-- Under `ShallitSesquinaryCriticalExponentConjecture`, no nonempty `6`-th power
`(List.replicate 6 u).flatten` (`u ≠ []`) occurs as a factor of `sesquinaryThueMorse`. -/
theorem not_isFactorOfInf_replicate_six_sesquinaryThueMorse_of_shallitConjecture
    (hC6 : ShallitSesquinaryCriticalExponentConjecture) {u : List Bool} (hu : u ≠ []) :
    ¬ List.IsFactorOfInf (List.replicate 6 u).flatten sesquinaryThueMorse := fun hfac ↦ by
  have hle : 6 ≤ 5 :=
    (isGreatest_replicate_sesquinaryThueMorse_of_shallitConjecture hC6).2 ⟨u, hu, hfac⟩
  omega

end PaperLib.Nat
