module

import PaperLib.Algebra.ContinuedFractions.Comparison
public import PaperLib.NumberTheory.ContinuedFractions.MinkowskiQuestionMark.Basic

/-!
# Folding Lemmas and Interval Bracketing for Minkowski's Question Mark Function

Develops the Euler–Muir continuant and Galois reversal calculus for trailing-`1` splitting, the
Gayfulin–Shulga folding lemma in both parity cases, a general continued-fraction digit sandwich
lemma on fundamental cylinders, and Shulga's interval-folding corollary for finite and infinite
extensions of continued fractions with a large partial quotient:

1. **Trailing-1 splitting and folded transfer matrices**: exact formulas for
   `continuantMatrix (b' ++ [1])` and `continuantMatrix (1 :: b'.reverse)` over any ring /
   commutative ring (`b' := b.dropLast ++ [b.getLast hb - 1]`), plus exact entry evaluations of the
   folded transfer matrix `M(b' ++ [1, z] ++ b.reverse)`.
2. **Canonical rational continued fractions and reduced-fraction matching**: extraction of canonical
   finite simple continued fractions (`2 ≤ b.getLast`) for rationals in `(0, 1)` and coprime
   continuant denominator identification against dyadic rationals `u / 2 ^ M`.
3. **Continued-fraction digit sandwich lemma**: cylinder-interior bracketing for any real or
   rational `Z` strictly between `finEvalList 0 (p ++ x :: xs)` and
   `finEvalList 0 (p ++ y :: ys)`, pinning down the prefix digits of `Z` and bounding its next
   partial quotient between `min x y` and `max x y`.
4. **Gayfulin–Shulga folding and Shulga's interval-folding corollary**: exact folded continued
   fractions for `?(finEvalList 0 (a ++ [a.sum + s]))` in both parity cases
   `(a.length + 1) % 2 = b.length % 2` and `(a.length + 2) % 2 = b.length % 2`, extension to
   arbitrary finite suffixes `c` (`PaperLib.Real.shulga_interval_folding_fin`) and infinite
   sequences `seq` (`PaperLib.Real.shulga_interval_folding_inf`), dyadic surjectivity on `ℚ`, and
   concrete witnesses including the `[2, 2]` boundary case `?(√2 - 1) = 2 / 5`.

## Main declarations

- `PaperLib.GenContFract.continuantMatrix_one_one_eq`,
  `PaperLib.GenContFract.continuantMatrix_trailing_one_eq_mul`,
  `PaperLib.GenContFract.continuantMatrix_trailing_one`,
  `PaperLib.GenContFract.continuantMatrix_one_cons_reverse_dropLast`,
  `PaperLib.GenContFract.continuant_trailing_one_concat`,
  `PaperLib.GenContFract.continuantMatrix_folded_entries`: trailing-`1` splitting and folded
  transfer-matrix entry identities.
- `PaperLib.GenContFract.finEvalList_zero_eq_div_continuant`,
  `PaperLib.GenContFract.isCoprime_continuant_tail_self`,
  `PaperLib.GenContFract.continuant_eq_of_finEvalList_eq_div`,
  `PaperLib.GenContFract.continuant_dvd_of_finEvalList_eq_div`,
  `PaperLib.GenContFract.exists_canonical_finEvalList_of_mem_Ioo_rat`: canonical rational
  continued-fraction extraction and coprime continuant matching.
- `PaperLib.GenContFract.finEvalList_append_mem_closedCylinder`,
  `PaperLib.GenContFract.finEvalList_append_mem_openCylinder`,
  `PaperLib.GenContFract.cfDigit_between_finEvalList`,
  `PaperLib.GenContFract.exists_finEvalList_between`: cylinder membership and
  continued-fraction digit sandwich lemmas.
- `PaperLib.Real.exists_rat_minkowskiQuestion_eq_div_two_pow`,
  `PaperLib.Real.not_exists_div_two_pow_minkowskiQuestion_of_irrational`: dyadic surjectivity
  on `ℚ` and non-dyadicity of irrational values of `minkowskiQuestion`.
- `PaperLib.Real.gayfulinShulga_folding_even`, `PaperLib.Real.gayfulinShulga_folding_odd`,
  `PaperLib.Real.gayfulinShulga_folding`: Gayfulin–Shulga folding lemma in both parity cases.
- `PaperLib.Real.shulga_interval_folding_fin`,
  `PaperLib.Real.shulga_interval_folding_strictBetween`,
  `PaperLib.Real.shulga_interval_folding_inf`: Shulga's interval-folding corollaries.

## References

* R. Salem, *On Some Singular Monotonic Functions Which Are Strictly Increasing*, Trans. Amer.
  Math. Soc. **53** (1943), 427–439, `doi:10.1090/s0002-9947-1943-0007929-6`.
* C. Series, *The Modular Surface and Continued Fractions*, J. London Math. Soc. **31** (1985),
  69–80, `doi:10.1112/jlms/s2-31.1.69`.
* D. Gayfulin and N. Shulga, *Diophantine properties of fixed points of Minkowski question mark
  function*, Acta Arith. **195** (2020), 367–382, `doi:10.4064/aa181209-18-9`.
-/

public section

open Filter GenContFract Set

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Trailing-1 Splitting Matrix and Folded Transfer Matrices -/

section TrailingOneMatrix

private def shearMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => -1

private lemma simpStepMatrix_sub_one_mul_one {R : Type*} [Ring R] (c : R) :
    simpStepMatrix (c - 1) * simpStepMatrix (1 : R) = simpStepMatrix c * shearMatrix R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private lemma shearMatrix_mul_simpStepMatrix {R : Type*} [Ring R] (z : R) :
    shearMatrix R * simpStepMatrix z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => z + 1
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any ring `R`, the `(1, 1)` entry of `continuantMatrix b` for nonempty `b` equals `0`
when `b.length = 1` and `continuant b.tail.dropLast` otherwise. -/
theorem continuantMatrix_one_one_eq {R : Type*} [Ring R] {b : List R} (hb : b ≠ []) :
    continuantMatrix b 1 1 = if b.length = 1 then 0 else continuant b.tail.dropLast := by
  rcases b with _ | ⟨b₀, rest⟩
  · exact absurd rfl hb
  · rcases rest.eq_nil_or_concat with rfl | ⟨tl, z, rfl⟩
    · simp
    · rw [List.concat_eq_append]
      have hlen : (b₀ :: (tl ++ [z])).length ≠ 1 := by simp
      simp only [hlen, ↓reduceIte, List.tail_cons,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil z []), List.dropLast_singleton,
        List.append_nil]
      simpa [List.cons_append] using continuantMatrix_one_one b₀ tl z

private lemma continuantMatrix_trailing_one_eq_shear {R : Type*} [Ring R] {b : List R}
    (hb : b ≠ []) :
    continuantMatrix (b.dropLast ++ [b.getLast hb - 1, 1]) =
      continuantMatrix b * shearMatrix R := by
  have hsplit : b = b.dropLast ++ [b.getLast hb] := (List.dropLast_concat_getLast hb).symm
  have hlist : b.dropLast ++ [b.getLast hb - 1, 1] =
      b.dropLast ++ ([b.getLast hb - 1] ++ [1]) := by simp
  rw [hlist, continuantMatrix_append, continuantMatrix_append, continuantMatrix_singleton,
    continuantMatrix_singleton, simpStepMatrix_sub_one_mul_one, ← mul_assoc,
    ← continuantMatrix_singleton (b.getLast hb), ← continuantMatrix_append, ← hsplit]

/-- Factorized trailing-`1` splitting formula over any ring `R`: replacing the last entry `b_k`
of nonempty `b` with `b_k - 1, 1` multiplies `continuantMatrix b` on the right by
`[[1, 1], [0, -1]]`. -/
theorem continuantMatrix_trailing_one_eq_mul {R : Type*} [Ring R] {b : List R} (hb : b ≠ []) :
    continuantMatrix (b.dropLast ++ [b.getLast hb - 1, 1]) =
      continuantMatrix b * Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : R)
        | 0, 1 => (1 : R)
        | 1, 0 => (0 : R)
        | 1, 1 => (-1 : R) :=
  continuantMatrix_trailing_one_eq_shear hb

/-- Explicit trailing-`1` splitting matrix: over any ring `R` and nonempty `b : List R`,
`continuantMatrix (b.dropLast ++ [b.getLast hb - 1, 1])` has entries
`[[K(b), K(b) - K(b.dropLast)], [K(b.tail), K(b.tail) - (1, 1)-entry]]`. -/
theorem continuantMatrix_trailing_one {R : Type*} [Ring R] {b : List R} (hb : b ≠ []) :
    continuantMatrix (b.dropLast ++ [b.getLast hb - 1, 1]) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => continuant b
        | 0, 1 => continuant b - continuant b.dropLast
        | 1, 0 => continuant b.tail
        | 1, 1 => continuant b.tail - if b.length = 1 then 0 else continuant b.tail.dropLast := by
  rw [continuantMatrix_trailing_one_eq_shear hb]
  ext i j
  have h00 : continuantMatrix b 0 0 = continuant b := continuantMatrix_zero_zero b
  have h01 : continuantMatrix b 0 1 = continuant b.dropLast :=
    continuantMatrix_zero_one_eq_dropLast hb
  have h10 : continuantMatrix b 1 0 = continuant b.tail := continuantMatrix_one_zero_eq_tail hb
  have h11 : continuantMatrix b 1 1 = if b.length = 1 then 0 else continuant b.tail.dropLast :=
    continuantMatrix_one_one_eq hb
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, sub_eq_add_neg, shearMatrix]

/-- Reversed trailing-`1` splitting matrix over any commutative ring `R`:
`M(1 :: b'.reverse) = M(b', 1)ᵀ`. -/
theorem continuantMatrix_one_cons_reverse_dropLast {R : Type*} [CommRing R] {b : List R}
    (hb : b ≠ []) :
    continuantMatrix (1 :: (b.dropLast ++ [b.getLast hb - 1]).reverse) =
      (continuantMatrix (b.dropLast ++ [b.getLast hb - 1, 1])).transpose := by
  have hrev : (b.dropLast ++ [b.getLast hb - 1, 1]).reverse =
      1 :: (b.dropLast ++ [b.getLast hb - 1]).reverse := by
    have hsplit : b.dropLast ++ [b.getLast hb - 1, 1] =
        (b.dropLast ++ [b.getLast hb - 1]) ++ [1] := by simp
    rw [hsplit, List.reverse_append, List.reverse_singleton, List.singleton_append]
  rw [← hrev, transpose_continuantMatrix]

/-- Continuant of `[b', 1, z]` over any ring `R`:
`K(b' ++ [1, z]) = K(b) * z + (K(b) - K(b.dropLast))`. -/
theorem continuant_trailing_one_concat {R : Type*} [Ring R] {b : List R} (hb : b ≠ []) (z : R) :
    continuant (b.dropLast ++ [b.getLast hb - 1, 1, z]) =
      continuant b * z + (continuant b - continuant b.dropLast) := by
  have hlist : b.dropLast ++ [b.getLast hb - 1, 1, z] =
      (b.dropLast ++ [b.getLast hb - 1, 1]) ++ [z] := by simp
  rw [← continuantMatrix_zero_zero, hlist, continuantMatrix_append, continuantMatrix_singleton,
    Matrix.mul_apply, Fin.sum_univ_two, continuantMatrix_trailing_one hb]
  simp

/-- Folded transfer matrix entry formulas over any commutative ring `R`: for nonempty `b` and `z`,
letting `b' := b.dropLast ++ [b.getLast hb - 1]` and
`M₁ := continuantMatrix (b' ++ [1, z] ++ b.reverse)`, gives
`M₁ 0 0 = (z + 1) * K(b) ^ 2`, `M₁ 1 0 = (z + 1) * K(b.tail) * K(b) + (-1) ^ (b.length + 1)`,
and `M₁ 0 1 = (z + 1) * K(b.tail) * K(b) + (-1) ^ b.length`, with the reversed product
`continuantMatrix (b ++ [z, 1] ++ b'.reverse)` equal to `M₁.transpose`. -/
theorem continuantMatrix_folded_entries {R : Type*} [CommRing R] {b : List R} (hb : b ≠ [])
    (z : R) :
    let b' := b.dropLast ++ [b.getLast hb - 1]
    let M₁ := continuantMatrix (b' ++ [1, z] ++ b.reverse)
    let M₂ := continuantMatrix (b ++ [z, 1] ++ b'.reverse)
    M₁ 0 0 = (z + 1) * continuant b ^ 2 ∧
      M₁ 1 0 = (z + 1) * continuant b.tail * continuant b + (-1) ^ (b.length + 1) ∧
      M₁ 0 1 = (z + 1) * continuant b.tail * continuant b + (-1) ^ b.length ∧
      M₂ = M₁.transpose := by
  dsimp only
  let b' := b.dropLast ++ [b.getLast hb - 1]
  have hsplit1 : b' ++ [1, z] ++ b.reverse = (b' ++ [1]) ++ ([z] ++ b.reverse) := by simp [b']
  have hmid : continuantMatrix (b' ++ [1, z] ++ b.reverse) =
      continuantMatrix b * (shearMatrix R * simpStepMatrix z) * (continuantMatrix b).transpose := by
    rw [hsplit1, continuantMatrix_append (b' ++ [1]), continuantMatrix_append [z] b.reverse,
      continuantMatrix_singleton, show b' ++ [1] = b.dropLast ++ [b.getLast hb - 1, 1] by simp [b'],
      continuantMatrix_trailing_one_eq_shear hb, transpose_continuantMatrix]
    simp only [mul_assoc]
  have hdet : continuantMatrix b 0 0 * continuantMatrix b 1 1 -
      continuantMatrix b 0 1 * continuantMatrix b 1 0 = (-1 : R) ^ b.length := by
    have h := det_continuantMatrix b
    rwa [Matrix.det_fin_two] at h
  have h00 : continuantMatrix b 0 0 = continuant b := continuantMatrix_zero_zero b
  have h10 : continuantMatrix b 1 0 = continuant b.tail := continuantMatrix_one_zero_eq_tail hb
  have hrev_eq : b ++ [z, 1] ++ b'.reverse = (b' ++ [1, z] ++ b.reverse).reverse := by
    simp [b', List.reverse_append]
  have hM2 : continuantMatrix (b ++ [z, 1] ++ b'.reverse) =
      (continuantMatrix (b' ++ [1, z] ++ b.reverse)).transpose := by
    rw [hrev_eq, transpose_continuantMatrix]
  have hM1_entries :
      continuantMatrix (b' ++ [1, z] ++ b.reverse) 0 0 = (z + 1) * continuant b ^ 2 ∧
      continuantMatrix (b' ++ [1, z] ++ b.reverse) 1 0 =
        (z + 1) * continuant b.tail * continuant b + (-1) ^ (b.length + 1) ∧
      continuantMatrix (b' ++ [1, z] ++ b.reverse) 0 1 =
        (z + 1) * continuant b.tail * continuant b + (-1) ^ b.length := by
    rw [hmid, shearMatrix_mul_simpStepMatrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      h00, h10] at hdet ⊢
    refine ⟨by ring, ?_, by linear_combination hdet⟩
    rw [pow_succ']; linear_combination -hdet
  exact ⟨hM1_entries.1, hM1_entries.2.1, hM1_entries.2.2, hM2⟩

end TrailingOneMatrix

/-! ### Canonical Rational Continued Fractions and Coprime Continuant Matching -/

section CanonicalRationalCF

private lemma cast_nat_continuant {R : Type*} [CommSemiring R] (l : List ℕ) :
    ((continuant l : ℕ) : R) = continuant (l.map (Nat.cast : ℕ → R)) :=
  map_continuant (Nat.castRingHom R) l

private lemma dropLast_map_cast {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => congrArg (f x :: ·) (dropLast_map_cast f (y :: rest))

private lemma getLast_map_cast {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    (l.map f).getLast (by simpa using hl) = f (l.getLast hl) := by
  rcases l.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
  · exact absurd rfl hl
  · simp

/-- Exact quotient formula `finEvalList 0 b = continuant b.tail / continuant b` for any nonempty
positive integer list `b`. -/
theorem finEvalList_zero_eq_div_continuant {b : List ℕ} (hb : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d) :
    finEvalList 0 b = ((continuant b.tail : ℕ) : ℝ) / ((continuant b : ℕ) : ℝ) := by
  rw [finEvalList_eq_div_continuant 0 hb1, Int.cast_zero]
  cases b with
  | nil => exact absurd rfl hb
  | cons b₀ rest =>
    have hmap : ((b₀ : ℝ) :: rest.map (Nat.cast : ℕ → ℝ)) = (b₀ :: rest).map Nat.cast := rfl
    rw [List.map_cons, continuant_cons_cons, zero_mul, zero_add, List.tail_cons,
      ← cast_nat_continuant (R := ℝ) rest, hmap, ← cast_nat_continuant (R := ℝ) (b₀ :: rest)]

/-- Universal coprimality of `((continuant b.tail : ℕ) : ℤ)` and `((continuant b : ℕ) : ℤ)` for
nonempty `b : List ℕ`. -/
theorem isCoprime_continuant_tail_self {b : List ℕ} (hb : b ≠ []) :
    IsCoprime ((continuant b.tail : ℕ) : ℤ) ((continuant b : ℕ) : ℤ) := by
  cases b with
  | nil => exact absurd rfl hb
  | cons b₀ rest =>
    rw [List.tail_cons, cast_nat_continuant (R := ℤ) rest,
      cast_nat_continuant (R := ℤ) (b₀ :: rest), List.map_cons]
    exact (isCoprime_continuant_cons (b₀ : ℤ) _).symm

private lemma coprime_int_two_pow_of_odd {u : ℤ} (hu : Odd u) (M : ℕ) :
    IsCoprime u ((2 : ℤ) ^ M) := by
  obtain ⟨k, hk⟩ := hu
  exact IsCoprime.pow_right (⟨1, -k, by linear_combination hk⟩ : IsCoprime u 2)

private lemma continuant_dvd_of_finEvalList_aux {b : List ℕ} (hb : b ≠ [])
    (hb1 : ∀ d ∈ b, 1 ≤ d) {u : ℤ} {M : ℕ}
    (heq : finEvalList 0 b = (u : ℝ) / (2 : ℝ) ^ M) :
    ((continuant b.tail : ℕ) : ℤ) * (2 : ℤ) ^ M = u * ((continuant b : ℕ) : ℤ) ∧
      continuant b ∣ 2 ^ M := by
  have hq_pos : 0 < continuant b :=
    continuant_pos fun d hd ↦ Nat.one_le_cast.mpr (hb1 d hd)
  have hdiv : ((continuant b.tail : ℕ) : ℝ) / ((continuant b : ℕ) : ℝ) = (u : ℝ) / (2 : ℝ) ^ M := by
    rwa [← finEvalList_zero_eq_div_continuant hb hb1]
  have hcross : ((continuant b.tail : ℕ) : ℤ) * (2 : ℤ) ^ M = u * ((continuant b : ℕ) : ℤ) := by
    have hq_ne : ((continuant b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have h2_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
    exact_mod_cast (div_eq_div_iff hq_ne h2_ne).mp hdiv
  have hdvd : ((continuant b : ℕ) : ℤ) ∣ (2 : ℤ) ^ M :=
    (isCoprime_continuant_tail_self hb).symm.dvd_of_dvd_mul_left ⟨u, hcross.trans (mul_comm _ _)⟩
  exact ⟨hcross, Int.ofNat_dvd.mp hdvd⟩

/-- Reduced-fraction matching: if `finEvalList 0 b = u / 2 ^ M` with `b ≠ []`, positive entries,
and `IsCoprime u (2 ^ M)`, then `continuant b = 2 ^ M` and `((continuant b.tail : ℕ) : ℤ) = u`. -/
theorem continuant_eq_of_finEvalList_eq_div {b : List ℕ} (hb : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    {u : ℤ} {M : ℕ} (hcop : IsCoprime u ((2 : ℤ) ^ M))
    (heq : finEvalList 0 b = (u : ℝ) / (2 : ℝ) ^ M) :
    continuant b = 2 ^ M ∧ ((continuant b.tail : ℕ) : ℤ) = u := by
  obtain ⟨hcross, hnat1⟩ := continuant_dvd_of_finEvalList_aux hb hb1 heq
  have hdvd2 : (2 : ℤ) ^ M ∣ ((continuant b : ℕ) : ℤ) :=
    hcop.symm.dvd_of_dvd_mul_left ⟨((continuant b.tail : ℕ) : ℤ), hcross.symm.trans (mul_comm _ _)⟩
  have hq_eq : continuant b = 2 ^ M := Nat.dvd_antisymm hnat1 (Int.ofNat_dvd.mp hdvd2)
  refine ⟨hq_eq, ?_⟩
  have h2_ne_int : (2 : ℤ) ^ M ≠ 0 := by positivity
  rw [hq_eq, Nat.cast_pow, Nat.cast_ofNat] at hcross
  exact mul_right_cancel₀ h2_ne_int hcross

/-- Divisibility of reduced denominators: if `finEvalList 0 b = u / 2 ^ M` for nonempty positive `b`
and integer `u`, then `continuant b ∣ 2 ^ M`. -/
theorem continuant_dvd_of_finEvalList_eq_div {b : List ℕ} (hb : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    {u : ℤ} {M : ℕ} (heq : finEvalList 0 b = (u : ℝ) / (2 : ℝ) ^ M) :
    continuant b ∣ 2 ^ M :=
  (continuant_dvd_of_finEvalList_aux hb hb1 heq).2

/-- Canonical rational continued-fraction extraction: every rational `r ∈ (0, 1)` admits a
nonempty finite simple continued fraction `finEvalList 0 b = r` with positive entries and
`2 ≤ b.getLast`. -/
theorem exists_canonical_finEvalList_of_mem_Ioo_rat {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ (b : List ℕ) (hb : b ≠ []), (∀ d ∈ b, 1 ≤ d) ∧ 2 ≤ b.getLast hb ∧
      finEvalList 0 b = (r : ℝ) := by
  have haux : ∀ n : ℕ, ∀ q : ℚ, q.den = n → 0 < q → q < 1 →
      ∃ (b : List ℕ) (hb : b ≠ []), (∀ d ∈ b, 1 ≤ d) ∧ 2 ≤ b.getLast hb ∧
        finEvalList 0 b = (q : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hden hq0 hq1
      let a : ℤ := ⌊q⁻¹⌋
      have ha1 : 1 ≤ a := Int.le_floor.mpr (by exact_mod_cast ((one_lt_inv₀ hq0).mpr hq1).le)
      let d : ℕ := a.toNat
      have hd1 : 1 ≤ d := by omega
      have hd_cast : (d : ℤ) = a := Int.toNat_of_nonneg (by omega)
      let q' : ℚ := q⁻¹ - (d : ℚ)
      have hq'0 : 0 ≤ q' := by
        dsimp only [q', d]; rw [← Int.cast_natCast, hd_cast]; exact Int.fract_nonneg q⁻¹
      have hq'1 : q' < 1 := by
        dsimp only [q', d]; rw [← Int.cast_natCast, hd_cast]; exact Int.fract_lt_one q⁻¹
      rcases eq_or_lt_of_le hq'0 with hzero | hq'_pos
      · have hq_inv : q⁻¹ = (d : ℚ) := by linarith [hzero.symm]
        have hd2 : 2 ≤ d := by
          exact_mod_cast (show (1 : ℚ) < d by rw [← hq_inv]; exact (one_lt_inv₀ hq0).mpr hq1)
        refine ⟨[d], List.cons_ne_nil d [], fun v hv ↦ (List.mem_singleton.mp hv) ▸ hd1,
          by simpa using hd2, ?_⟩
        rw [finEvalList_cons, finEvalList_nil, Int.cast_zero, zero_add, Int.cast_natCast]
        have h1 : (q : ℝ)⁻¹ = (d : ℝ) := by exact_mod_cast hq_inv
        rw [← h1, inv_inv]
      · have hq'_den : q'.den < n := by
          have h1 : q'.den = (q⁻¹).den := by
            dsimp only [q', d]; rw [← Int.cast_natCast]; exact Rat.sub_intCast_den q⁻¹ _
          have h2 : (q⁻¹).den = q.num.natAbs := Rat.den_inv_of_ne_zero hq0.ne'
          have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
          have hnum_lt : q.num < (q.den : ℤ) := by
            exact_mod_cast (div_lt_one (Nat.cast_pos (α := ℚ).mpr q.pos)).mp
              ((Rat.num_div_den q).symm ▸ hq1)
          rw [h1, h2, ← hden]; omega
        obtain ⟨b', hb'_ne, hb'1, hb'_last, hb'_eq⟩ := ih q'.den hq'_den q' rfl hq'_pos hq'1
        refine ⟨d :: b', List.cons_ne_nil d b', fun v hv ↦
            (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hd1) (hb'1 v),
          by rwa [List.getLast_cons hb'_ne], ?_⟩
        rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, Int.cast_natCast,
          hb'_eq, show (d : ℝ) + (q' : ℝ) = (q : ℝ)⁻¹ by exact_mod_cast (by dsimp [q']; ring),
          inv_inv]
  exact haux r.den r rfl hr0 hr1

end CanonicalRationalCF

/-! ### Continued-Fraction Digit Sandwich Lemma -/

section DigitSandwich

private def listSeq (p : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if _h : i < p.length then p[i] else 1

private lemma listSeq_eq_of_lt {p : List ℕ} {i : ℕ} (hi : i < p.length) :
    listSeq p (i + 1) = p[i] := by
  simp [listSeq, hi]

private lemma finEvalList_zero_nonneg {c : List ℕ} (hc : ∀ d ∈ c, 1 ≤ d) :
    0 ≤ finEvalList 0 c := by
  rw [finEvalList_def, Int.cast_zero, zero_add]
  exact finEvalTail_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    exact Nat.cast_pos.mpr (hc d hd)

private lemma finEvalList_zero_pos_of_ne_nil {c : List ℕ} (hc_ne : c ≠ [])
    (hc : ∀ d ∈ c, 1 ≤ d) : 0 < finEvalList 0 c := by
  rw [finEvalList_def, Int.cast_zero, zero_add]
  exact finEvalTail_pos_of_ne_nil (by simpa using hc_ne) fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    exact Nat.cast_pos.mpr (hc d hd)

private lemma finEvalList_zero_le_one {c : List ℕ} (hc : ∀ d ∈ c, 1 ≤ d) :
    finEvalList 0 c ≤ 1 := by
  cases c with
  | nil => simp
  | cons w ws =>
    have hw : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr (hc w List.mem_cons_self)
    have hws : 0 ≤ finEvalList 0 ws :=
      finEvalList_zero_nonneg fun d hd ↦ hc d (List.mem_cons_of_mem w hd)
    rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, Int.cast_natCast]
    exact inv_le_one_of_one_le₀ (by linarith)

private lemma finEvalList_zero_lt_one_of_ne_one {c : List ℕ} (hc_ne : c ≠ [])
    (hc : ∀ d ∈ c, 1 ≤ d) (hc1 : c ≠ [1]) : finEvalList 0 c < 1 := by
  rcases c with _ | ⟨w, _ | ⟨u, us⟩⟩
  · exact absurd rfl hc_ne
  · have hw1 : w ≠ 1 := fun h ↦ hc1 (by subst h; rfl)
    have hw2 : (2 : ℝ) ≤ w := by
      have := hc w List.mem_cons_self
      exact_mod_cast (by omega : 2 ≤ w)
    rw [finEvalList_cons, finEvalList_nil, Int.cast_zero, zero_add, Int.cast_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · have hw : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr (hc w List.mem_cons_self)
    have htail : 0 < finEvalList 0 (u :: us) :=
      finEvalList_zero_pos_of_ne_nil (List.cons_ne_nil u us)
        fun d hd ↦ hc d (List.mem_cons_of_mem w hd)
    rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, Int.cast_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma seq_pos_of_prefix {p : List ℕ} {a : ℕ → ℕ} (hp : ∀ d ∈ p, 1 ≤ d)
    (ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i]) :
    ∀ j, 1 ≤ j → j ≤ p.length → 1 ≤ a j := fun j hj1 hj2 ↦ by
  have hi : j - 1 < p.length := by omega
  have h := ha (j - 1) hi
  rw [show j - 1 + 1 = j by omega] at h
  rw [h]
  exact hp _ (List.getElem_mem hi)

private lemma finEvalList_append_eq_cylinderParamEval {p c : List ℕ} {a : ℕ → ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hc : ∀ d ∈ c, 1 ≤ d)
    (ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i]) :
    finEvalList 0 (p ++ c) = cylinderParamEval a p.length (finEvalList 0 c) := by
  have hmap : (List.range p.length).map (fun i ↦ (a (i + 1) : ℝ)) =
      p.map (Nat.cast : ℕ → ℝ) := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < p.length := by simpa using h1
    simp [ha i hi]
  rw [cylinderParamEval_eq_foldr (seq_pos_of_prefix hp ha) (finEvalList_zero_nonneg hc), hmap,
    finEvalList_def, finEvalList_def, Int.cast_zero, zero_add, zero_add, List.map_append,
    finEvalTail_append]

/-- Any finite extension `finEvalList 0 (p ++ c)` with positive entries lies in the closed
fundamental cylinder `closedCylinder a p.length` for every sequence `a` extending `p`. -/
theorem finEvalList_append_mem_closedCylinder {p c : List ℕ} {a : ℕ → ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hc : ∀ d ∈ c, 1 ≤ d)
    (ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i]) :
    finEvalList 0 (p ++ c) ∈ closedCylinder a p.length := by
  rw [finEvalList_append_eq_cylinderParamEval hp hc ha,
    closedCylinder_eq_image (seq_pos_of_prefix hp ha)]
  exact ⟨finEvalList 0 c, ⟨finEvalList_zero_nonneg hc, finEvalList_zero_le_one hc⟩, rfl⟩

/-- Any nontrivial finite extension `finEvalList 0 (p ++ c)` (`c ≠ []`, `c ≠ [1]`, entries `≥ 1`)
lies in the open fundamental cylinder `openCylinder a p.length` for every sequence `a` extending
`p`. -/
theorem finEvalList_append_mem_openCylinder {p c : List ℕ} {a : ℕ → ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hc_ne : c ≠ []) (hc : ∀ d ∈ c, 1 ≤ d) (hc1 : c ≠ [1])
    (ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i]) :
    finEvalList 0 (p ++ c) ∈ openCylinder a p.length := by
  rw [finEvalList_append_eq_cylinderParamEval hp hc ha,
    openCylinder_eq_image (seq_pos_of_prefix hp ha)]
  exact ⟨finEvalList 0 c,
    ⟨finEvalList_zero_pos_of_ne_nil hc_ne hc, finEvalList_zero_lt_one_of_ne_one hc_ne hc hc1⟩, rfl⟩

private lemma lt_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} (hm : StrictMonoOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hfab : f a < f b) : a < b := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hfab
  · exact not_lt_of_gt (hm hb ha hlt) hfab

private lemma lt_of_strictAntiOn {f : ℝ → ℝ} {s : Set ℝ} (hm : StrictAntiOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hfab : f a < f b) : b < a := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hfab
  · exact not_lt_of_gt (hm ha hb hlt) hfab

private lemma cfDigit_between_root {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) {us vs : List ℕ}
    (hus : ∀ d ∈ us, 1 ≤ d) (hvs : ∀ d ∈ vs, 1 ≤ d) {t : ℝ} (ht0 : 0 < t)
    (hlo : finEvalList 0 (u :: us) < t) (hhi : t < finEvalList 0 (v :: vs)) :
    v ≤ cfDigit t 1 ∧ cfDigit t 1 ≤ u := by
  have hus0 := finEvalList_zero_nonneg hus
  have hus1 := finEvalList_zero_le_one hus
  have hvs0 := finEvalList_zero_nonneg hvs
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hlo_inv : ((u : ℝ) + 1)⁻¹ ≤ finEvalList 0 (u :: us) := by
    rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, Int.cast_natCast]
    exact inv_anti₀ (by linarith) (by linarith)
  have hhi_inv : finEvalList 0 (v :: vs) ≤ (v : ℝ)⁻¹ := by
    rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, Int.cast_natCast]
    exact inv_anti₀ hv_pos (by linarith)
  have h1 : ((u : ℝ) + 1)⁻¹ < t := lt_of_le_of_lt hlo_inv hlo
  have h2 : t < (v : ℝ)⁻¹ := lt_of_lt_of_le hhi hhi_inv
  have hinv_lo : (v : ℝ) < t⁻¹ := (lt_inv_comm₀ ht0 hv_pos).mp h2
  have hinv_hi : t⁻¹ < (u : ℝ) + 1 := (inv_lt_comm₀ (by linarith) ht0).mp h1
  have hfl_lo : (v : ℤ) ≤ gaussDigit t := by
    rw [gaussDigit_eq_floor_inv, Int.le_floor]; exact_mod_cast hinv_lo.le
  have hfl_hi : gaussDigit t < (u : ℤ) + 1 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_lt]; exact_mod_cast hinv_hi
  rw [cfDigit_succ, Function.iterate_zero_apply]
  omega

private lemma cfDigit_between_finEvalList_aux {p xs ys : List ℕ} {x y : ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxs : ∀ d ∈ xs, 1 ≤ d) (hys : ∀ d ∈ ys, 1 ≤ d) {Z : ℝ}
    (hlo : finEvalList 0 (p ++ x :: xs) < Z) (hhi : Z < finEvalList 0 (p ++ y :: ys)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, Z = cylinderParamEval (listSeq p) p.length t ∧
      Z ∈ Ioo (0 : ℝ) 1 ∧ (∀ (i : ℕ) (hi : i < p.length), cfDigit Z (i + 1) = p[i]) ∧
      (min x y ≤ cfDigit t 1 ∧ cfDigit t 1 ≤ max x y) ∧ gaussMap^[p.length] Z = t := by
  let a := listSeq p
  have ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i] := fun i hi ↦ listSeq_eq_of_lt hi
  have ha_pos := seq_pos_of_prefix hp ha
  have hx_mem : ∀ d ∈ x :: xs, 1 ≤ d := fun d hd ↦
    (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hx) (hxs d)
  have hy_mem : ∀ d ∈ y :: ys, 1 ≤ d := fun d hd ↦
    (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hy) (hys d)
  have hX_cl := finEvalList_append_mem_closedCylinder hp hx_mem ha
  have hY_cl := finEvalList_append_mem_closedCylinder hp hy_mem ha
  rw [closedCylinder_def, mem_Icc] at hX_cl hY_cl
  have hZ_open : Z ∈ openCylinder a p.length := by
    rw [openCylinder_def, mem_Ioo]; exact ⟨lt_of_le_of_lt hX_cl.1 hlo, lt_of_lt_of_le hhi hY_cl.2⟩
  have hZ_Ioo : Z ∈ Ioo (0 : ℝ) 1 := openCylinder_subset_Ioo_zero_one ha_pos hZ_open
  have hZ_dig := (cfDigit_eq_of_mem_openCylinder ha_pos hZ_open).2
  have hZ_img := hZ_open; rw [openCylinder_eq_image ha_pos] at hZ_img
  obtain ⟨t, ht, hZt⟩ := hZ_img
  have hgm := (cfDigit_eq_of_cylinderParamEval ha_pos ht.1.le ht.2 (Or.inr (Or.inl ht.1))).1
  rw [hZt] at hgm
  have hX_eq := finEvalList_append_eq_cylinderParamEval hp hx_mem ha
  have hY_eq := finEvalList_append_eq_cylinderParamEval hp hy_mem ha
  have hX0 := finEvalList_zero_nonneg hx_mem
  have hY0 := finEvalList_zero_nonneg hy_mem
  have hbounds : min x y ≤ cfDigit t 1 ∧ cfDigit t 1 ≤ max x y := by
    rcases Nat.even_or_odd p.length with he | ho
    · have hm := strictMonoOn_cylinderParamEval_of_even ha_pos he
      have hb := cfDigit_between_root hx hy hxs hys ht.1
        (lt_of_strictMonoOn hm hX0 ht.1.le (by rwa [← hX_eq, hZt]))
        (lt_of_strictMonoOn hm ht.1.le hY0 (by rwa [← hY_eq, hZt]))
      omega
    · have hm := strictAntiOn_cylinderParamEval_of_odd ha_pos ho
      have hb := cfDigit_between_root hy hx hys hxs ht.1
        (lt_of_strictAntiOn hm ht.1.le hY0 (by rwa [← hY_eq, hZt]))
        (lt_of_strictAntiOn hm hX0 ht.1.le (by rwa [← hX_eq, hZt]))
      omega
  refine ⟨t, ht, hZt.symm, hZ_Ioo, fun i hi ↦ ?_, hbounds, hgm⟩
  have h1 := hZ_dig (i + 1) (by omega) (by omega); rwa [ha i hi] at h1

/-- **Continued-fraction digit sandwich lemma** (`\label{lem:qm-cf-bracketing}`): if `Z : ℝ` is
strictly bracketed between `finEvalList 0 (p ++ x :: xs)` and `finEvalList 0 (p ++ y :: ys)` with
positive entries, then `Z ∈ (0, 1)`, the first `p.length` canonical partial quotients of `Z` match
`p`, the `(p.length + 1)`-st digit lies in `[min x y, max x y]`, and
`0 < gaussMap^[p.length] Z < 1`. -/
theorem cfDigit_between_finEvalList {p xs ys : List ℕ} {x y : ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxs : ∀ d ∈ xs, 1 ≤ d) (hys : ∀ d ∈ ys, 1 ≤ d) {Z : ℝ}
    (hlo : finEvalList 0 (p ++ x :: xs) < Z) (hhi : Z < finEvalList 0 (p ++ y :: ys)) :
    Z ∈ Ioo (0 : ℝ) 1 ∧ (∀ (i : ℕ) (hi : i < p.length), cfDigit Z (i + 1) = p[i]) ∧
      (min x y ≤ cfDigit Z (p.length + 1) ∧ cfDigit Z (p.length + 1) ≤ max x y) ∧
      (0 < gaussMap^[p.length] Z ∧ gaussMap^[p.length] Z < 1) := by
  obtain ⟨t, ht, _, hZ_Ioo, hdig, hb, hgm⟩ :=
    cfDigit_between_finEvalList_aux hp hx hy hxs hys hlo hhi
  have hdig_next : cfDigit Z (p.length + 1) = cfDigit t 1 := by
    simp only [cfDigit_succ, Function.iterate_zero_apply, hgm]
  rw [← hdig_next] at hb
  exact ⟨hZ_Ioo, hdig, hb, hgm ▸ ht⟩

private lemma cfDigit_one_canonical_cons {z : ℕ} {d : List ℕ}
    (hd : ∀ v ∈ d, 1 ≤ v) (hd_last : ∀ hne : d ≠ [], 2 ≤ d.getLast hne) :
    cfDigit (finEvalList 0 (z :: d)) 1 = z := by
  have h0 : 0 ≤ finEvalList 0 d := finEvalList_zero_nonneg hd
  have h1 : finEvalList 0 d < 1 := by
    by_cases hne : d = []
    · subst hne; simp
    · exact finEvalList_zero_lt_one_of_ne_one hne hd fun h ↦
        by have := hd_last hne; simp [h] at this
  have heval : finEvalList 0 (z :: d) = gaussBranch ((z : ℤ) : ℝ) (finEvalList 0 d) := by
    rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, gaussBranch_eq_inv]
  rw [cfDigit_succ, Function.iterate_zero_apply, heval, gaussDigit_gaussBranch (z : ℤ) h0 h1,
    Int.toNat_natCast]

/-- Rational canonical sandwich lemma: if `Z = (r : ℝ)` for some `r : ℚ` lies strictly between
`finEvalList 0 (p ++ x :: xs)` and `finEvalList 0 (p ++ y :: ys)` with positive entries, then `Z`
admits a canonical expansion `finEvalList 0 (p ++ z :: d)` with `z = cfDigit Z (p.length + 1)`,
`min x y ≤ z ≤ max x y`, `∀ v ∈ d, 1 ≤ v`, `2 ≤ d.getLast` when `d ≠ []`, and `2 ≤ z` when
`d = []`. -/
theorem exists_finEvalList_between {p xs ys : List ℕ} {x y : ℕ}
    (hp : ∀ d ∈ p, 1 ≤ d) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxs : ∀ d ∈ xs, 1 ≤ d) (hys : ∀ d ∈ ys, 1 ≤ d) {Z : ℝ}
    (hr : ∃ r : ℚ, (r : ℝ) = Z)
    (hlo : finEvalList 0 (p ++ x :: xs) < Z) (hhi : Z < finEvalList 0 (p ++ y :: ys)) :
    ∃ z : ℕ, ∃ d : List ℕ, z = cfDigit Z (p.length + 1) ∧
      min x y ≤ z ∧ z ≤ max x y ∧ (∀ v ∈ d, 1 ≤ v) ∧
      (∀ hd : d ≠ [], 2 ≤ d.getLast hd) ∧ (d = [] → 2 ≤ z) ∧
      Z = finEvalList 0 (p ++ z :: d) := by
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨t, ht, hZt, _, _, hb, hgm⟩ := cfDigit_between_finEvalList_aux hp hx hy hxs hys hlo hhi
  let a := listSeq p
  have ha : ∀ (i : ℕ) (hi : i < p.length), a (i + 1) = p[i] := fun i hi ↦ listSeq_eq_of_lt hi
  have ha_pos := seq_pos_of_prefix hp ha
  have hden_pos := cylinderParamEval_den_pos ha_pos ht.1.le
  have hcas : (cfNumZeroPrev a p.length : ℝ) * (cfDenSeq a p.length : ℝ) -
      (cfNumSeqInt 0 a p.length : ℝ) * (cfDenPrev a p.length : ℝ) = (-1 : ℝ) ^ p.length := by
    exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub a p.length
  have hmul : (r : ℝ) * ((cfDenSeq a p.length : ℝ) + t * (cfDenPrev a p.length : ℝ)) =
      (cfNumSeqInt 0 a p.length : ℝ) + t * (cfNumZeroPrev a p.length : ℝ) := by
    rw [hZt, cylinderParamEval_def]; exact div_mul_cancel₀ _ hden_pos.ne'
  have hprod : ((cfNumZeroPrev a p.length : ℝ) - (r : ℝ) * (cfDenPrev a p.length : ℝ)) *
      ((cfDenSeq a p.length : ℝ) + t * (cfDenPrev a p.length : ℝ)) = (-1 : ℝ) ^ p.length := by
    linear_combination hcas - (cfDenPrev a p.length : ℝ) * hmul
  have hden_ne : (cfNumZeroPrev a p.length : ℝ) - (r : ℝ) * (cfDenPrev a p.length : ℝ) ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_mul] at hprod; exact pow_ne_zero p.length (by norm_num) hprod.symm
  let t_rat : ℚ := ((cfNumZeroPrev a p.length : ℚ) - r * (cfDenPrev a p.length : ℚ))⁻¹ *
    (r * (cfDenSeq a p.length : ℚ) - (cfNumSeqInt 0 a p.length : ℚ))
  have ht_rat : (t_rat : ℝ) = t := by
    have ht_eq : ((cfNumZeroPrev a p.length : ℝ) - (r : ℝ) * (cfDenPrev a p.length : ℝ))⁻¹ *
        ((r : ℝ) * (cfDenSeq a p.length : ℝ) - (cfNumSeqInt 0 a p.length : ℝ)) = t := by
      rw [inv_mul_eq_iff_eq_mul₀ hden_ne]; linarith
    rw [← ht_eq]; push_cast [t_rat]; rfl
  obtain ⟨c, hc_ne, hc1, hc_last, hceq⟩ := exists_canonical_finEvalList_of_mem_Ioo_rat
    (by exact_mod_cast ht_rat.symm ▸ ht.1) (by exact_mod_cast ht_rat.symm ▸ ht.2)
  rcases c with _ | ⟨z, d⟩
  · exact absurd rfl hc_ne
  · have hd1 : ∀ v ∈ d, 1 ≤ v := fun v hv ↦ hc1 v (List.mem_cons_of_mem z hv)
    have hd_last : ∀ hd_ne : d ≠ [], 2 ≤ d.getLast hd_ne := fun hd_ne ↦ by
      rwa [← List.getLast_cons hd_ne]
    have hd_nil : d = [] → 2 ≤ z := fun hnil ↦ by subst hnil; simpa using hc_last
    have hct : finEvalList 0 (z :: d) = t := hceq.trans ht_rat
    have hdig_z : cfDigit t 1 = z := by rw [← hct]; exact cfDigit_one_canonical_cons hd1 hd_last
    have hdig_Z : cfDigit (r : ℝ) (p.length + 1) = z := by
      simpa only [cfDigit_succ, Function.iterate_zero_apply, hgm] using hdig_z
    rw [hdig_z] at hb
    refine ⟨z, d, hdig_Z.symm, hb.1, hb.2, hd1, hd_last, hd_nil, ?_⟩
    rw [finEvalList_append_eq_cylinderParamEval hp hc1 ha, hct, ← hZt]

end DigitSandwich

end PaperLib.GenContFract

namespace PaperLib.Real

open _root_.Real PaperLib.GenContFract

/-! ### Dyadic Surjectivity and Gayfulin–Shulga Folding Lemma -/

section DyadicAndFolding

/-- Every dyadic rational `u / 2 ^ m` (`u : ℤ`, `m : ℕ`) is the value `minkowskiQuestion r` at
some rational `r : ℚ`. -/
theorem exists_rat_minkowskiQuestion_eq_div_two_pow (u : ℤ) (m : ℕ) :
    ∃ r : ℚ, minkowskiQuestion (r : ℝ) = (u : ℝ) / (2 : ℝ) ^ m := by
  have hunit : ∀ k : ℕ, ∀ v : ℤ, 0 ≤ v → v ≤ (2 : ℤ) ^ k →
      ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ minkowskiQuestion (q : ℝ) = (v : ℝ) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro v hv0 hv1
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨1, zero_le_one, le_rfl, by simp⟩
    | succ k ih =>
      intro v hv0 hv1
      by_cases hle : v ≤ (2 : ℤ) ^ k
      · obtain ⟨q, hq0, hq1, hqm⟩ := ih v hv0 hle
        refine ⟨q / (q + 1), div_nonneg hq0 (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        rw [show ((q / (q + 1) : ℚ) : ℝ) = (q : ℝ) / ((q : ℝ) + 1) by push_cast; rfl,
          minkowskiQuestion_div_add_one (by exact_mod_cast hq0) (by exact_mod_cast hq1),
          hqm, pow_succ, div_div]
      · let v' : ℤ := (2 : ℤ) ^ (k + 1) - v
        have hv'1 : v' ≤ (2 : ℤ) ^ k := by dsimp only [v']; rw [pow_succ'] at hv1 ⊢; omega
        obtain ⟨q, hq0, hq1, hqm⟩ := ih v' (by dsimp only [v']; omega) hv'1
        refine ⟨1 / (q + 1), div_nonneg zero_le_one (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        rw [show ((1 / (q + 1) : ℚ) : ℝ) = 1 / ((q : ℝ) + 1) by push_cast; rfl,
          minkowskiQuestion_inv_add_one (by exact_mod_cast hq0) (by exact_mod_cast hq1),
          hqm, pow_succ,
          show (v' : ℝ) = (2 : ℝ) ^ (k + 1) - (v : ℝ) by dsimp only [v']; push_cast; rfl,
          pow_succ]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k]; ring
  let d : ℤ := (2 : ℤ) ^ m
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  obtain ⟨q, _, _, hqm⟩ := hunit m (u % d) (Int.emod_nonneg u hd_pos.ne')
    (Int.emod_lt_of_pos u hd_pos).le
  refine ⟨q + ((u / d : ℤ) : ℚ), ?_⟩
  rw [show ((q + ((u / d : ℤ) : ℚ) : ℚ) : ℝ) = (q : ℝ) + ((u / d : ℤ) : ℝ) by push_cast; rfl,
    minkowskiQuestion_add_intCast, hqm]
  have hdiv_real : (2 : ℝ) ^ m * ((u / d : ℤ) : ℝ) + ((u % d : ℤ) : ℝ) = (u : ℝ) := by
    exact_mod_cast (by linarith [Int.emod_def u d] : d * (u / d) + u % d = u)
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]; linarith

/-- No irrational real number maps under `minkowskiQuestion` to a dyadic rational `u / 2 ^ m`. -/
theorem not_exists_div_two_pow_minkowskiQuestion_of_irrational {x : ℝ} (hx : Irrational x) :
    ¬ ∃ (u : ℤ) (m : ℕ), minkowskiQuestion x = (u : ℝ) / (2 : ℝ) ^ m := by
  rintro ⟨u, m, h⟩
  obtain ⟨r, hr⟩ := exists_rat_minkowskiQuestion_eq_div_two_pow u m
  have hxr : x = (r : ℝ) := strictMono_minkowskiQuestion.injective (h.trans hr.symm)
  exact hx ⟨r, hxr.symm⟩

private lemma two_le_sum_of_ne_nil_ne_singleton_one {a : List ℕ} (ha_ne : a ≠ [])
    (ha1 : ∀ d ∈ a, 1 ≤ d) (ha_not1 : a ≠ [1]) : 2 ≤ a.sum := by
  rcases a with _ | ⟨a₀, _ | ⟨a₁, rest⟩⟩
  · exact absurd rfl ha_ne
  · have h0 := ha1 a₀ List.mem_cons_self
    have hne : a₀ ≠ 1 := fun h ↦ ha_not1 (by subst h; rfl)
    simp; omega
  · have h0 := ha1 a₀ List.mem_cons_self
    have h1 := ha1 a₁ (List.mem_cons_of_mem a₀ List.mem_cons_self)
    simp; omega

private lemma two_pow_succ_sub_one_bounds (s : ℕ) :
    1 ≤ 2 ^ (s + 1) - 1 ∧ 2 ^ (s + 1) - 1 ≤ 2 ^ (s + 2) - 1 := by
  have h1 : 2 ≤ 2 ^ (s + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have h2 : 2 ^ (s + 1) ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  omega

private lemma dropLast_map_natCast :
    ∀ l : List ℕ, (l.map (Nat.cast : ℕ → ℤ)).dropLast = l.dropLast.map (Nat.cast : ℕ → ℤ)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => congrArg ((x : ℤ) :: ·) (dropLast_map_natCast (y :: rest))

private lemma getLast_map_natCast {l : List ℕ} (hl : l ≠ []) :
    (l.map (Nat.cast : ℕ → ℤ)).getLast (by simpa using hl) = (l.getLast hl : ℤ) := by
  rcases l.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
  · exact absurd rfl hl
  · simp

private lemma continuant_nat_cast_int (l : List ℕ) :
    continuant (l.map (Nat.cast : ℕ → ℤ)) = ((continuant l : ℕ) : ℤ) :=
  (map_continuant (Nat.castRingHom ℤ) l).symm

private lemma folded_lists_one_le {b : List ℕ} (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne) (s : ℕ) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let z := 2 ^ (s + 1) - 1
    (∀ v ∈ b' ++ [1, z] ++ b.reverse, 1 ≤ v) ∧ (∀ v ∈ b ++ [z, 1] ++ b'.reverse, 1 ≤ v) := by
  dsimp only
  have hz1 : 1 ≤ 2 ^ (s + 1) - 1 := (two_pow_succ_sub_one_bounds s).1
  have hb'1 : ∀ v ∈ b.dropLast ++ [b.getLast hb_ne - 1], 1 ≤ v := fun v hv ↦
    (List.mem_append.mp hv).elim (fun h ↦ hb1 v (List.dropLast_subset b h))
      fun h ↦ by rw [List.mem_singleton.mp h]; omega
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases List.mem_append.mp hv with h12 | h3
    · exact (List.mem_append.mp h12).elim (hb'1 v) fun h ↦
        (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ le_rfl) fun h' ↦ by
          rw [List.mem_singleton.mp h']; exact hz1
    · exact hb1 v (List.mem_reverse.mp h3)
  · rcases List.mem_append.mp hv with h12 | h3
    · exact (List.mem_append.mp h12).elim (hb1 v) fun h ↦
        (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ hz1) fun h' ↦ by rw [List.mem_singleton.mp h']
    · exact hb'1 v (List.mem_reverse.mp h3)

private lemma gayfulinShulga_core {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let z := 2 ^ (s + 1) - 1
    ((a.length + 1) % 2 = b.length % 2 →
      minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
        finEvalList 0 (b' ++ [1, z] ++ b.reverse)) ∧
    ((a.length + 2) % 2 = b.length % 2 →
      minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
        finEvalList 0 (b ++ [z, 1] ++ b'.reverse)) := by
  dsimp only
  let S := a.sum
  have hS : 2 ≤ S := two_le_sum_of_ne_nil_ne_singleton_one ha_ne ha1 ha_not1
  obtain ⟨u, hodd, _, _, heval⟩ :=
    exists_odd_mul_div_two_pow_minkowskiQuestion ha_ne ha1 ha_not1
  obtain ⟨hq_eq, hp_eq⟩ := continuant_eq_of_finEvalList_eq_div hb_ne hb1
    (coprime_int_two_pow_of_odd hodd (S - 1)) (hb_eq ▸ heval)
  have hq_eval : minkowskiQuestion (finEvalList 0 (a ++ [S + s])) =
      ((u * (2 : ℤ) ^ (S + s) + (-1 : ℤ) ^ a.length : ℤ) : ℝ) / (2 : ℝ) ^ (2 * S + s - 1) := by
    have has1 : ∀ d ∈ a ++ [S + s], 1 ≤ d := fun d hd ↦
      (List.mem_append.mp hd).elim (ha1 d) fun h ↦ by rw [List.mem_singleton.mp h]; omega
    rw [minkowskiQuestion_finEvalList has1, List.length_append, List.length_singleton,
      Finset.sum_range_succ]
    have hpre : ∑ k ∈ Finset.range a.length,
        (-1 : ℝ) ^ k / (2 : ℝ) ^ (((a ++ [S + s]).take (k + 1)).sum - 1) =
        minkowskiQuestion (finEvalList 0 a) := by
      rw [minkowskiQuestion_finEvalList ha1]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [List.take_append_of_le_length (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
    rw [hpre, heval, List.take_of_length_le (by simp), List.sum_append, List.sum_singleton]
    have hexp : 2 * S + s - 1 = (S - 1) + (S + s) := by omega
    have h2S1 : (2 : ℝ) ^ (S - 1) ≠ 0 := by positivity
    have h2Ss : (2 : ℝ) ^ (S + s) ≠ 0 := by positivity
    dsimp only [S] at hexp h2S1 h2Ss ⊢
    rw [show a.sum + (a.sum + s) - 1 = 2 * a.sum + s - 1 by omega, hexp, pow_add (2 : ℝ)]
    push_cast; field_simp [h2S1, h2Ss]
  let b' := b.dropLast ++ [b.getLast hb_ne - 1]
  let z := 2 ^ (s + 1) - 1
  obtain ⟨hl1_pos, hl2_pos⟩ := folded_lists_one_le hb_ne hb1 hb_last s
  let bz : List ℤ := b.map (Nat.cast : ℕ → ℤ)
  have hbz_ne : bz ≠ [] := by simp [bz, hb_ne]
  have hbz_len : bz.length = b.length := by simp [bz]
  have hbz'_eq : b'.map (Nat.cast : ℕ → ℤ) = bz.dropLast ++ [bz.getLast hbz_ne - 1] := by
    rw [List.map_append, List.map_singleton, dropLast_map_natCast, getLast_map_natCast hb_ne]
    congr 1; congr 1; exact Nat.cast_pred (by omega)
  have hbz_cont : continuant bz = (2 : ℤ) ^ (S - 1) := by
    rw [continuant_nat_cast_int, hq_eq]; norm_cast
  have hbz_tail : continuant bz.tail = u := by
    rw [← List.map_tail, continuant_nat_cast_int, hp_eq]
  obtain ⟨hM00, hM10, hM01, hM2⟩ := continuantMatrix_folded_entries hbz_ne (z : ℤ)
  rw [← hbz'_eq] at hM00 hM10 hM01 hM2
  have hz_add : (z : ℤ) + 1 = (2 : ℤ) ^ (s + 1) := by
    dsimp only [z]; exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
  have hden_int : (2 : ℤ) ^ (s + 1) * continuant bz ^ 2 = (2 : ℤ) ^ (2 * S + s - 1) := by
    rw [hbz_cont, ← pow_mul, ← pow_add]; congr 1; omega
  have hmul_int : (2 : ℤ) ^ (s + 1) * continuant bz.tail * continuant bz =
      u * (2 : ℤ) ^ (S + s) := by
    rw [hbz_tail, hbz_cont, mul_right_comm, ← pow_add,
      show s + 1 + (S - 1) = S + s by omega, mul_comm]
  rw [hz_add] at hM00 hM10 hM01; rw [hden_int] at hM00; rw [hmul_int, hbz_len] at hM10 hM01
  let l₁ := b' ++ [1, z] ++ b.reverse
  let l₂ := b ++ [z, 1] ++ b'.reverse
  have hl1_ne : l₁ ≠ [] := by simp [l₁]
  have hl2_ne : l₂ ≠ [] := by simp [l₂, hb_ne]
  have hl1_map : l₁.map (Nat.cast : ℕ → ℤ) =
      b'.map (Nat.cast : ℕ → ℤ) ++ [1, (z : ℤ)] ++ bz.reverse := by simp [l₁, bz, List.map_reverse]
  have hl2_map : l₂.map (Nat.cast : ℕ → ℤ) =
      bz ++ [(z : ℤ), 1] ++ (b'.map (Nat.cast : ℕ → ℤ)).reverse := by
    simp [l₂, bz, List.map_reverse]
  have hl1_cont : ((continuant l₁ : ℕ) : ℤ) = (2 : ℤ) ^ (2 * S + s - 1) := by
    rw [← continuant_nat_cast_int, hl1_map, ← continuantMatrix_zero_zero, hM00]
  have hl1_tail : ((continuant l₁.tail : ℕ) : ℤ) =
      u * (2 : ℤ) ^ (S + s) + (-1 : ℤ) ^ (b.length + 1) := by
    rw [← continuant_nat_cast_int, List.map_tail,
      ← continuantMatrix_one_zero_eq_tail (by simp [l₁] : l₁.map (Nat.cast : ℕ → ℤ) ≠ []),
      hl1_map, hM10]
  have hl2_cont : ((continuant l₂ : ℕ) : ℤ) = (2 : ℤ) ^ (2 * S + s - 1) := by
    rw [← continuant_nat_cast_int, hl2_map, ← continuantMatrix_zero_zero, hM2,
      Matrix.transpose_apply, hM00]
  have hl2_tail : ((continuant l₂.tail : ℕ) : ℤ) = u * (2 : ℤ) ^ (S + s) + (-1 : ℤ) ^ b.length := by
    rw [← continuant_nat_cast_int, List.map_tail,
      ← continuantMatrix_one_zero_eq_tail (by simp [l₂, hb_ne] : l₂.map (Nat.cast : ℕ → ℤ) ≠ []),
      hl2_map, hM2, Matrix.transpose_apply, hM01]
  refine ⟨fun hpar ↦ ?_, fun hpar ↦ ?_⟩
  · have hsign : (-1 : ℤ) ^ (b.length + 1) = (-1 : ℤ) ^ a.length := by
      rw [← Nat.div_add_mod (b.length + 1) 2, ← Nat.div_add_mod a.length 2,
        (by omega : (b.length + 1) % 2 = a.length % 2)]; simp [pow_add, pow_mul]
    rw [hq_eval, finEvalList_zero_eq_div_continuant hl1_ne hl1_pos,
      ← Int.cast_natCast (continuant l₁.tail), ← Int.cast_natCast (continuant l₁),
      hl1_tail, hl1_cont, hsign]; push_cast; rfl
  · have hsign : (-1 : ℤ) ^ b.length = (-1 : ℤ) ^ a.length := by
      rw [← Nat.div_add_mod b.length 2, ← Nat.div_add_mod a.length 2,
        (by omega : b.length % 2 = a.length % 2)]; simp [pow_add, pow_mul]
    rw [hq_eval, finEvalList_zero_eq_div_continuant hl2_ne hl2_pos,
      ← Int.cast_natCast (continuant l₂.tail), ← Int.cast_natCast (continuant l₂),
      hl2_tail, hl2_cont, hsign]; push_cast; rfl

/-- **Gayfulin–Shulga folding lemma (even parity difference `n ≡ k mod 2`)**: if
`?(finEvalList 0 a) = finEvalList 0 b` with `b` in canonical form (`2 ≤ b.getLast`) and
`(a.length + 1) % 2 = b.length % 2`, then
`?(finEvalList 0 (a ++ [a.sum + s])) = finEvalList 0 (b' ++ [1, 2 ^ (s + 1) - 1] ++ b.reverse)`,
where `b' := b.dropLast ++ [b.getLast hb_ne - 1]`. -/
theorem gayfulinShulga_folding_even {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ)
    (hpar : (a.length + 1) % 2 = b.length % 2) :
    minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
      finEvalList 0 ((b.dropLast ++ [b.getLast hb_ne - 1]) ++ [1, 2 ^ (s + 1) - 1] ++ b.reverse) :=
  (gayfulinShulga_core ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s).1 hpar

/-- **Gayfulin–Shulga folding lemma (odd parity difference `n ≡ k + 1 mod 2`)**: if
`?(finEvalList 0 a) = finEvalList 0 b` with `b` in canonical form (`2 ≤ b.getLast`) and
`(a.length + 2) % 2 = b.length % 2`, then
`?(finEvalList 0 (a ++ [a.sum + s])) = finEvalList 0 (b ++ [2 ^ (s + 1) - 1, 1] ++ b'.reverse)`,
where `b' := b.dropLast ++ [b.getLast hb_ne - 1]`. -/
theorem gayfulinShulga_folding_odd {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ)
    (hpar : (a.length + 2) % 2 = b.length % 2) :
    minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
      finEvalList 0 (b ++ [2 ^ (s + 1) - 1, 1] ++ (b.dropLast ++ [b.getLast hb_ne - 1]).reverse) :=
  (gayfulinShulga_core ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s).2 hpar

/-- **Gayfulin–Shulga folding lemma** (`\label{lem:qm-gayfulin-shulga-folding}`): positivity of all
partial quotients in both folded templates together with both parity cases. -/
theorem gayfulinShulga_folding {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let z := 2 ^ (s + 1) - 1
    (∀ v ∈ b' ++ [1, z] ++ b.reverse, 1 ≤ v) ∧
      (∀ v ∈ b ++ [z, 1] ++ b'.reverse, 1 ≤ v) ∧
      ((a.length + 1) % 2 = b.length % 2 →
        minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
          finEvalList 0 (b' ++ [1, z] ++ b.reverse)) ∧
      ((a.length + 2) % 2 = b.length % 2 →
        minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) =
          finEvalList 0 (b ++ [z, 1] ++ b'.reverse)) :=
  let hpos := folded_lists_one_le hb_ne hb1 hb_last s
  let hcore := gayfulinShulga_core ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s
  ⟨hpos.1, hpos.2, hcore.1, hcore.2⟩

end DyadicAndFolding

/-! ### Shulga's Interval-Folding Corollary -/

section IntervalFolding

private lemma finEvalList_append_congr {p l₁ l₂ : List ℕ}
    (heq : finEvalList 0 l₁ = finEvalList 0 l₂) :
    finEvalList 0 (p ++ l₁) = finEvalList 0 (p ++ l₂) := by
  rw [finEvalList_def, finEvalList_def, Int.cast_zero, zero_add, zero_add, List.map_append,
    List.map_append, finEvalTail_append, finEvalTail_append]
  have h0 : finEvalTail (l₁.map (Nat.cast : ℕ → ℝ)) =
      finEvalTail (l₂.map (Nat.cast : ℕ → ℝ)) := by simpa [finEvalList_def] using heq
  rw [h0]

private lemma exists_canonical_finEvalList_eq {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ v ∈ l, 1 ≤ v) (hle : l ≠ [1]) :
    ∃ (d : List ℕ) (hd : d ≠ []), (∀ v ∈ d, 1 ≤ v) ∧ 2 ≤ d.getLast hd ∧
      finEvalList 0 l = finEvalList 0 d := by
  by_cases hlast : 2 ≤ l.getLast hne
  · exact ⟨l, hne, hl, hlast, rfl⟩
  · have hlast1 : l.getLast hne = 1 := by have := hl _ (List.getLast_mem hne); omega
    have hlen : 2 ≤ l.length := by
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact absurd rfl hne
      · have hlastx : x = 1 := by simpa using hlast1
        exact absurd (by subst hlastx; rfl) hle
      · simp
    have hdl_ne : l.dropLast ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp at this; omega
    let p := l.dropLast.dropLast
    let u := l.dropLast.getLast hdl_ne
    have hl_eq : l = p ++ [u, 1] := by
      have h1 := (List.dropLast_concat_getLast hne).symm
      rwa [hlast1, ← List.dropLast_concat_getLast hdl_ne, List.append_assoc] at h1
    have hu1 : 1 ≤ u := hl u (hl_eq ▸ by simp)
    refine ⟨p ++ [u + 1], by simp, fun v hv ↦ ?_, by simp; omega, ?_⟩
    · rcases List.mem_append.mp hv with h1 | h2
      · exact hl v (hl_eq ▸ List.mem_append_left _ h1)
      · rw [List.mem_singleton.mp h2]; omega
    · rw [hl_eq, finEvalList_append_collapse]

private lemma odd_three_le_not_dvd_two_pow {q M : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q) :
    ¬ q ∣ 2 ^ M := by
  intro hdvd
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  obtain ⟨k, _, rfl⟩ := hdvd
  rcases k with _ | k
  · omega
  · exact (Nat.not_even_iff_odd.mpr hq_odd) (by rw [pow_succ]; exact even_two.mul_left _)

private lemma folding_strict_endpoints {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let z₀ := 2 ^ (s + 1) - 1
    let z₁ := 2 ^ (s + 2) - 1
    let p := if (a.length + 1) % 2 = b.length % 2 then b' ++ [1] else b
    let t₀ := if (a.length + 1) % 2 = b.length % 2 then b.reverse else 1 :: b'.reverse
    (∀ d ∈ p, 1 ≤ d) ∧ t₀ ≠ [] ∧ (∀ d ∈ t₀, 1 ≤ d) ∧
      minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s])) = finEvalList 0 (p ++ z₀ :: t₀) ∧
      minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s + 1])) =
        finEvalList 0 (p ++ z₁ :: t₀) := by
  dsimp only
  let b' := b.dropLast ++ [b.getLast hb_ne - 1]
  have hb'1 : ∀ v ∈ b', 1 ≤ v := fun v hv ↦
    (List.mem_append.mp hv).elim (fun h ↦ hb1 v (List.dropLast_subset b h))
      fun h ↦ by rw [List.mem_singleton.mp h]; omega
  have hfold0 := gayfulinShulga_folding ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s
  have hfold1 := gayfulinShulga_folding ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq (s + 1)
  dsimp only at hfold0 hfold1
  by_cases hpar : (a.length + 1) % 2 = b.length % 2
  · simp only [hpar, ↓reduceIte]
    refine ⟨fun d hd ↦ ?_, by simp [hb_ne], fun d hd ↦ hb1 d (List.mem_reverse.mp hd), ?_, ?_⟩
    · rcases List.mem_append.mp hd with h1 | h2
      · exact hb'1 d h1
      · rw [List.mem_singleton.mp h2]
    · simpa [List.append_assoc] using hfold0.2.2.1 hpar
    · simpa [List.append_assoc, Nat.add_assoc] using hfold1.2.2.1 hpar
  · have hpar2 : (a.length + 2) % 2 = b.length % 2 := by omega
    simp only [hpar, ↓reduceIte]
    refine ⟨hb1, List.cons_ne_nil 1 b'.reverse, fun d hd ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact le_rfl
      · exact hb'1 d (List.mem_reverse.mp hd')
    · simpa [List.append_assoc] using hfold0.2.2.2 hpar2
    · simpa [List.append_assoc, Nat.add_assoc] using hfold1.2.2.2 hpar2

private lemma finEvalList_large_between {a c : List ℕ} (ha1 : ∀ d ∈ a, 1 ≤ d) (hS : 2 ≤ a.sum)
    (hc_ne : c ≠ []) (hc1 : ∀ v ∈ c, 1 ≤ v) (hc_one : c ≠ [1]) (s : ℕ) :
    min (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1])) <
      finEvalList 0 (a ++ [a.sum + s] ++ c) ∧
    finEvalList 0 (a ++ [a.sum + s] ++ c) <
      max (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1])) := by
  have hc_pos := finEvalList_zero_pos_of_ne_nil hc_ne hc1
  have hc_lt1 := finEvalList_zero_lt_one_of_ne_one hc_ne hc1 hc_one
  have hγ_tail : finEvalList 0 (a ++ [a.sum + s] ++ c) =
      finEvalTail (a.map (Nat.cast : ℕ → ℝ) ++ [((a.sum + s : ℕ) : ℝ) + finEvalList 0 c]) := by
    have h1 : a ++ [a.sum + s] ++ c = a ++ (a.sum + s) :: c := by simp
    rw [h1, finEvalList_def, Int.cast_zero, zero_add, List.map_append, List.map_cons,
      finEvalTail_append, finEvalTail_append, finEvalTail_cons, finEvalTail_cons,
      finEvalTail_nil, gaussBranch_zero_right, gaussBranch_eq_inv, finEvalList_def,
      Int.cast_zero, zero_add]
  have hθ0_tail : finEvalList 0 (a ++ [a.sum + s]) =
      finEvalTail (a.map (Nat.cast : ℕ → ℝ) ++ [((a.sum + s : ℕ) : ℝ)]) := by
    rw [finEvalList_def, Int.cast_zero, zero_add, List.map_append, List.map_singleton]
  have hθ1_tail : finEvalList 0 (a ++ [a.sum + s + 1]) =
      finEvalTail (a.map (Nat.cast : ℕ → ℝ) ++ [((a.sum + s + 1 : ℕ) : ℝ)]) := by
    rw [finEvalList_def, Int.cast_zero, zero_add, List.map_append, List.map_singleton]
  have ha_real : ∀ x ∈ a.map (Nat.cast : ℕ → ℝ), (0 : ℝ) < x := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩; exact Nat.cast_pos.mpr (ha1 d hd)
  have hS_pos : (0 : ℝ) < ((a.sum + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a.sum + s)
  have hSc_pos : (0 : ℝ) < ((a.sum + s : ℕ) : ℝ) + finEvalList 0 c := by linarith
  have hS1_pos : (0 : ℝ) < ((a.sum + s + 1 : ℕ) : ℝ) := by positivity
  have hlt_tail : ((a.sum + s : ℕ) : ℝ) < ((a.sum + s : ℕ) : ℝ) + finEvalList 0 c ∧
      ((a.sum + s : ℕ) : ℝ) + finEvalList 0 c < ((a.sum + s + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rcases Nat.even_or_odd a.length with he | ho
  · have he' : Even (a.map (Nat.cast : ℕ → ℝ)).length := by simpa using he
    have hlo := (finEvalTail_append_singleton_lt_iff_of_even ha_real he' hS1_pos hSc_pos).mpr
      hlt_tail.2
    have hhi := (finEvalTail_append_singleton_lt_iff_of_even ha_real he' hSc_pos hS_pos).mpr
      hlt_tail.1
    rw [← hθ1_tail] at hlo; rw [← hγ_tail] at hlo hhi; rw [← hθ0_tail] at hhi
    exact ⟨lt_of_le_of_lt (min_le_right _ _) hlo, lt_of_lt_of_le hhi (le_max_left _ _)⟩
  · have ho' : Odd (a.map (Nat.cast : ℕ → ℝ)).length := by simpa using ho
    have hlo := (finEvalTail_append_singleton_lt_iff_of_odd ha_real ho' hS_pos hSc_pos).mpr
      hlt_tail.1
    have hhi := (finEvalTail_append_singleton_lt_iff_of_odd ha_real ho' hSc_pos hS1_pos).mpr
      hlt_tail.2
    rw [← hθ0_tail] at hlo; rw [← hγ_tail] at hlo hhi; rw [← hθ1_tail] at hhi
    exact ⟨lt_of_le_of_lt (min_le_left _ _) hlo, lt_of_lt_of_le hhi (le_max_right _ _)⟩

private lemma shulga_strict_branch {p t₀ : List ℕ} {z₀ z₁ s : ℕ} {γ : ℝ}
    (hp : ∀ d ∈ p, 1 ≤ d) (ht0 : ∀ d ∈ t₀, 1 ≤ d)
    (hz0 : 1 ≤ z₀) (hz1 : 1 ≤ z₁)
    (hmin : min z₀ z₁ = 2 ^ (s + 1) - 1) (hmax : max z₀ z₁ = 2 ^ (s + 2) - 1)
    (hlo : finEvalList 0 (p ++ z₀ :: t₀) < minkowskiQuestion γ)
    (hhi : minkowskiQuestion γ < finEvalList 0 (p ++ z₁ :: t₀)) :
    minkowskiQuestion γ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ (i : ℕ) (hi : i < p.length), cfDigit (minkowskiQuestion γ) (i + 1) = p[i]) ∧
      (2 ^ (s + 1) - 1 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1) ∧
        cfDigit (minkowskiQuestion γ) (p.length + 1) ≤ 2 ^ (s + 2) - 1) ∧
      (0 < gaussMap^[p.length] (minkowskiQuestion γ) ∧
        gaussMap^[p.length] (minkowskiQuestion γ) < 1) ∧
      ((∃ r : ℚ, (r : ℝ) = minkowskiQuestion γ) →
        ∃ d : List ℕ, (∀ v ∈ d, 1 ≤ v) ∧ (∀ hd : d ≠ [], 2 ≤ d.getLast hd) ∧
          (d = [] → 2 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1)) ∧
          minkowskiQuestion γ =
            finEvalList 0 (p ++ cfDigit (minkowskiQuestion γ) (p.length + 1) :: d)) := by
  have hres := cfDigit_between_finEvalList hp hz0 hz1 ht0 ht0 hlo hhi
  rw [hmin, hmax] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, fun hrat ↦ ?_⟩
  obtain ⟨z, d, hz_eq, _, _, hd1, hd_last, hd_nil, hzeq⟩ :=
    exists_finEvalList_between hp hz0 hz1 ht0 ht0 hrat hlo hhi
  rw [← hz_eq]
  exact ⟨d, hd1, hd_last, hd_nil, hzeq⟩

/-- **Shulga's interval-folding property for arbitrary strictly bracketed points**: if `γ : ℝ`
lies strictly between `finEvalList 0 (a ++ [a.sum + s])` and
`finEvalList 0 (a ++ [a.sum + s + 1])`, then `minkowskiQuestion γ ∈ (0, 1)` matches the folded
prefix `p` (`b' ++ [1]` when `(a.length + 1) % 2 = b.length % 2`, or `b` when
`(a.length + 2) % 2 = b.length % 2`), with next partial quotient `z` satisfying
`2 ^ (s + 1) - 1 ≤ z ≤ 2 ^ (s + 2) - 1` and tail
`0 < gaussMap^[p.length] (minkowskiQuestion γ) < 1`, and whenever `minkowskiQuestion γ` is
rational it admits a canonical finite representation `finEvalList 0 (p ++ z :: d)` (with `d`
possibly empty). -/
theorem shulga_interval_folding_strictBetween {a b : List ℕ} (ha_ne : a ≠ [])
    (ha1 : ∀ d ∈ a, 1 ≤ d) (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ) {γ : ℝ}
    (hγ : min (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1])) < γ ∧
      γ < max (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1]))) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let p := if (a.length + 1) % 2 = b.length % 2 then b' ++ [1] else b
    minkowskiQuestion γ ∈ Ioo (0 : ℝ) 1 ∧
      (∀ (i : ℕ) (hi : i < p.length), cfDigit (minkowskiQuestion γ) (i + 1) = p[i]) ∧
      (2 ^ (s + 1) - 1 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1) ∧
        cfDigit (minkowskiQuestion γ) (p.length + 1) ≤ 2 ^ (s + 2) - 1) ∧
      (0 < gaussMap^[p.length] (minkowskiQuestion γ) ∧
        gaussMap^[p.length] (minkowskiQuestion γ) < 1) ∧
      ((∃ r : ℚ, (r : ℝ) = minkowskiQuestion γ) →
        ∃ d : List ℕ, (∀ v ∈ d, 1 ≤ v) ∧ (∀ hd : d ≠ [], 2 ≤ d.getLast hd) ∧
          (d = [] → 2 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1)) ∧
          minkowskiQuestion γ =
            finEvalList 0 (p ++ cfDigit (minkowskiQuestion γ) (p.length + 1) :: d)) := by
  dsimp only
  let θ₀ := finEvalList 0 (a ++ [a.sum + s])
  let θ₁ := finEvalList 0 (a ++ [a.sum + s + 1])
  have hθ : θ₀ < θ₁ ∨ θ₁ < θ₀ := lt_or_gt_of_ne fun h ↦ by
    have hmin : min θ₀ θ₁ = θ₀ := by simp [h]
    have hmax : max θ₀ θ₁ = θ₀ := by simp [h]
    linarith [hγ.1, hγ.2]
  obtain ⟨hp, _, ht0, hq0, hq1⟩ :=
    folding_strict_endpoints ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s
  obtain ⟨hz0_pos, hz_le⟩ := two_pow_succ_sub_one_bounds s
  have hz1_pos : 1 ≤ 2 ^ (s + 2) - 1 := le_trans hz0_pos hz_le
  rcases hθ with hlt | hlt
  · have hlo := hq0 ▸ strictMono_minkowskiQuestion ((min_eq_left hlt.le) ▸ hγ.1)
    have hhi := hq1 ▸ strictMono_minkowskiQuestion ((max_eq_right hlt.le) ▸ hγ.2)
    exact shulga_strict_branch hp ht0 hz0_pos hz1_pos (min_eq_left hz_le)
      (max_eq_right hz_le) hlo hhi
  · have hlo := hq1 ▸ strictMono_minkowskiQuestion ((min_eq_right hlt.le) ▸ hγ.1)
    have hhi := hq0 ▸ strictMono_minkowskiQuestion ((max_eq_left hlt.le) ▸ hγ.2)
    exact shulga_strict_branch hp ht0 hz1_pos hz0_pos (min_eq_right hz_le)
      (max_eq_left hz_le) hlo hhi

/-- **Shulga's interval-folding corollary (finite extensions)** (`\label{cor:qm-interval-folding}`):
for any nonempty finite positive tail `c`,
`minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s] ++ c))` has a canonical folded continued
fraction with `2 ^ (s + 1) - 1 ≤ z ≤ 2 ^ (s + 2) - 1` and nonempty canonical tail `d`
(`2 ≤ d.getLast`), matching `b' ++ [1, z] ++ d` when `(a.length + 1) % 2 = b.length % 2` and
`b ++ z :: d` when `(a.length + 2) % 2 = b.length % 2`. -/
theorem shulga_interval_folding_fin {a b c : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ)
    (hc_ne : c ≠ []) (hc1 : ∀ v ∈ c, 1 ≤ v) :
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    ∃ (z : ℕ) (d : List ℕ) (hd_ne : d ≠ []),
      2 ^ (s + 1) - 1 ≤ z ∧ z ≤ 2 ^ (s + 2) - 1 ∧
      (∀ v ∈ d, 1 ≤ v) ∧ 2 ≤ d.getLast hd_ne ∧
      ((a.length + 1) % 2 = b.length % 2 →
        minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s] ++ c)) =
          finEvalList 0 (b' ++ [1, z] ++ d)) ∧
      ((a.length + 2) % 2 = b.length % 2 →
        minkowskiQuestion (finEvalList 0 (a ++ [a.sum + s] ++ c)) =
          finEvalList 0 (b ++ z :: d)) := by
  dsimp only
  let b' := b.dropLast ++ [b.getLast hb_ne - 1]
  have hb'1 : ∀ v ∈ b', 1 ≤ v := fun v hv ↦
    (List.mem_append.mp hv).elim (fun h ↦ hb1 v (List.dropLast_subset b h))
      fun h ↦ by rw [List.mem_singleton.mp h]; omega
  obtain ⟨_, hz_le⟩ := two_pow_succ_sub_one_bounds s
  by_cases hc_one : c = [1]
  · subst hc_one
    have hcol : finEvalList 0 (a ++ [a.sum + s] ++ [1]) =
        finEvalList 0 (a ++ [a.sum + (s + 1)]) := by
      simpa [List.append_assoc, Nat.add_assoc] using finEvalList_append_collapse 0 a (a.sum + s)
    have hfold := gayfulinShulga_folding ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq (s + 1)
    dsimp only at hfold
    by_cases hpar : (a.length + 1) % 2 = b.length % 2
    · have hrev_ne : b.reverse ≠ [] := by simp [hb_ne]
      have hrev_not1 : b.reverse ≠ [1] := fun h ↦ by
        have hhead := congrArg List.head? h
        rw [List.head?_reverse, List.getLast?_eq_some_getLast hb_ne] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead; omega
      obtain ⟨d, hd_ne, hd1, hd_last, hdeq⟩ := exists_canonical_finEvalList_eq hrev_ne
        (fun v hv ↦ hb1 v (List.mem_reverse.mp hv)) hrev_not1
      refine ⟨2 ^ (s + 2) - 1, d, hd_ne, hz_le, le_rfl, hd1, hd_last, fun _ ↦ ?_, fun h2 ↦ ?_⟩
      · rw [hcol, hfold.2.2.1 hpar, show s + 1 + 1 = s + 2 by omega,
          show b' ++ [1, 2 ^ (s + 2) - 1] ++ b.reverse =
            (b' ++ [1, 2 ^ (s + 2) - 1]) ++ b.reverse by rfl,
          show b' ++ [1, 2 ^ (s + 2) - 1] ++ d = (b' ++ [1, 2 ^ (s + 2) - 1]) ++ d by rfl]
        exact finEvalList_append_congr hdeq
      · omega
    · have hpar2 : (a.length + 2) % 2 = b.length % 2 := by omega
      have hraw_ne : 1 :: b'.reverse ≠ [] := List.cons_ne_nil 1 b'.reverse
      have hraw_not1 : 1 :: b'.reverse ≠ [1] := fun h ↦ by
        have hlen := congrArg List.length h
        simp [b'] at hlen
      have hraw1 : ∀ v ∈ 1 :: b'.reverse, 1 ≤ v := fun v hv ↦
        (List.mem_cons.mp hv).elim (fun h ↦ h ▸ le_rfl) fun h ↦ hb'1 v (List.mem_reverse.mp h)
      obtain ⟨d, hd_ne, hd1, hd_last, hdeq⟩ :=
        exists_canonical_finEvalList_eq hraw_ne hraw1 hraw_not1
      refine ⟨2 ^ (s + 2) - 1, d, hd_ne, hz_le, le_rfl, hd1, hd_last, fun h1 ↦ absurd h1 hpar,
        fun _ ↦ ?_⟩
      rw [hcol, hfold.2.2.2 hpar2, show s + 1 + 1 = s + 2 by omega,
        show b ++ [2 ^ (s + 2) - 1, 1] ++ b'.reverse =
          (b ++ [2 ^ (s + 2) - 1]) ++ (1 :: b'.reverse) by simp,
        show b ++ (2 ^ (s + 2) - 1) :: d = (b ++ [2 ^ (s + 2) - 1]) ++ d by simp]
      exact finEvalList_append_congr hdeq
  · have hS_sum : 2 ≤ a.sum := two_le_sum_of_ne_nil_ne_singleton_one ha_ne ha1 ha_not1
    let l := a ++ [a.sum + s] ++ c
    have hl_ne : l ≠ [] := by simp [l]
    have hl_pos : ∀ v ∈ l, 1 ≤ v := fun v hv ↦ by
      rcases List.mem_append.mp hv with h12 | h3
      · exact (List.mem_append.mp h12).elim (ha1 v) fun h ↦ by
          rw [List.mem_singleton.mp h]; omega
      · exact hc1 v h3
    have hl_not1 : l ≠ [1] := fun h ↦ by
      have := congrArg List.length h; simp [l] at this
      have := List.length_pos_of_ne_nil ha_ne; have := List.length_pos_of_ne_nil hc_ne; omega
    obtain ⟨u, _, _, _, hγ_dyadic⟩ :=
      exists_odd_mul_div_two_pow_minkowskiQuestion hl_ne hl_pos hl_not1
    have hγ_rat : ∃ r : ℚ, (r : ℝ) = minkowskiQuestion (finEvalList 0 l) :=
      ⟨(u : ℚ) / (2 : ℚ) ^ (l.sum - 1), by rw [hγ_dyadic]; push_cast; rfl⟩
    have hbetween := finEvalList_large_between ha1 hS_sum hc_ne hc1 hc_one s
    have hstrict :=
      shulga_interval_folding_strictBetween ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s hbetween
    dsimp only at hstrict
    obtain ⟨d, hd1, hd_last, _, hzeq⟩ := hstrict.2.2.2.2 hγ_rat
    set z := cfDigit (minkowskiQuestion (finEvalList 0 l))
      ((if (a.length + 1) % 2 = b.length % 2 then b' ++ [1] else b).length + 1)
    have hz_lo : 2 ^ (s + 1) - 1 ≤ z := hstrict.2.2.1.1
    have hz_hi : z ≤ 2 ^ (s + 2) - 1 := hstrict.2.2.1.2
    have hz1 : 1 ≤ z := le_trans (two_pow_succ_sub_one_bounds s).1 hz_lo
    obtain ⟨u0, hodd0, _, _, heval0⟩ :=
      exists_odd_mul_div_two_pow_minkowskiQuestion ha_ne ha1 ha_not1
    have hqk_eq : continuant b = 2 ^ (a.sum - 1) :=
      (continuant_eq_of_finEvalList_eq_div hb_ne hb1
        (coprime_int_two_pow_of_odd hodd0 (a.sum - 1)) (hb_eq ▸ heval0)).1
    have hqk_even : Even (continuant b) := by
      rw [hqk_eq, show a.sum - 1 = (a.sum - 2) + 1 by omega, pow_succ]
      exact even_two.mul_left _
    have hqk_ge2 : 2 ≤ continuant b := by
      rw [hqk_eq]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a.sum - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hcop_int : IsCoprime ((continuant b.dropLast : ℕ) : ℤ) ((continuant b : ℕ) : ℤ) := by
      have hsplit : b = b.dropLast ++ [b.getLast hb_ne] := (List.dropLast_concat_getLast hb_ne).symm
      have hb_int := isCoprime_continuant_concat
        (b.dropLast.map (Nat.cast : ℕ → ℤ)) (b.getLast hb_ne : ℤ)
      rw [← List.map_singleton, ← List.map_append, ← hsplit, continuant_nat_cast_int,
        continuant_nat_cast_int] at hb_int
      exact hb_int.symm
    have hqprev_odd : Odd (continuant b.dropLast) := by
      by_contra hnot
      obtain ⟨k1, hk1⟩ := even_iff_two_dvd.mp hqk_even
      obtain ⟨k2, hk2⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      obtain ⟨c1, c2, hbez⟩ := hcop_int
      have h1 : (2 : ℤ) * (c1 * (k2 : ℤ) + c2 * (k1 : ℤ)) = 1 := by
        calc (2 : ℤ) * (c1 * (k2 : ℤ) + c2 * (k1 : ℤ))
            = c1 * ((2 * k2 : ℕ) : ℤ) + c2 * ((2 * k1 : ℕ) : ℤ) := by push_cast; ring
          _ = c1 * ((continuant b.dropLast : ℕ) : ℤ) + c2 * ((continuant b : ℕ) : ℤ) := by
              rw [hk2, hk1]
          _ = 1 := hbez
      omega
    have hqprev_le : continuant b.dropLast ≤ continuant b :=
      continuant_dropLast_le_continuant (R := ℕ) hb1
    have hd_ne : d ≠ [] := by
      intro hnil; subst hnil
      by_cases hpar : (a.length + 1) % 2 = b.length % 2
      · simp only [hpar, ↓reduceIte] at hzeq
        have hpz_eq : b' ++ [1] ++ [z] = b.dropLast ++ [b.getLast hb_ne - 1, 1, z] := by simp [b']
        have hpz_pos : ∀ v ∈ b' ++ [1] ++ [z], 1 ≤ v := fun v hv ↦
          (List.mem_append.mp hv).elim
            (fun h ↦ (List.mem_append.mp h).elim (hb'1 v) fun h' ↦ by rw [List.mem_singleton.mp h'])
            fun h ↦ by rw [List.mem_singleton.mp h]; exact hz1
        have hdvd :=
          continuant_dvd_of_finEvalList_eq_div (by simp) hpz_pos (hzeq.symm.trans hγ_dyadic)
        have hcont_val : continuant (b' ++ [1] ++ [z]) =
            continuant b * z + (continuant b - continuant b.dropLast) := by
          have hz_int := continuant_trailing_one_concat (R := ℤ)
            (show b.map (Nat.cast : ℕ → ℤ) ≠ [] by simpa using hb_ne) (z : ℤ)
          rw [dropLast_map_natCast, getLast_map_natCast hb_ne, continuant_nat_cast_int,
            continuant_nat_cast_int] at hz_int
          have hcast_lhs : continuant (b.dropLast.map (Nat.cast : ℕ → ℤ) ++
              [(b.getLast hb_ne : ℤ) - 1, 1, (z : ℤ)]) =
              ((continuant (b' ++ [1] ++ [z]) : ℕ) : ℤ) := by
            rw [hpz_eq, ← continuant_nat_cast_int, List.map_append, List.map_cons,
              List.map_cons, List.map_singleton]
            congr 1; congr 1; rw [Nat.cast_pred (by omega)]; rfl
          have hcast_rhs : ((continuant b : ℕ) : ℤ) * (z : ℤ) +
              (((continuant b : ℕ) : ℤ) - ((continuant b.dropLast : ℕ) : ℤ)) =
              ((continuant b * z + (continuant b - continuant b.dropLast) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hqprev_le]; rfl
          rw [hcast_lhs, hcast_rhs] at hz_int; exact_mod_cast hz_int
        have h3 : 3 ≤ continuant (b' ++ [1] ++ [z]) := by
          rw [hcont_val]
          have hmul : 2 ≤ continuant b * z :=
            (show 2 = 2 * 1 by norm_num).trans_le (Nat.mul_le_mul hqk_ge2 hz1)
          have hlt_prev : continuant b.dropLast < continuant b :=
            lt_of_le_of_ne hqprev_le fun h ↦ (Nat.not_even_iff_odd.mpr hqprev_odd) (h ▸ hqk_even)
          omega
        have hodd_c : Odd (continuant (b' ++ [1] ++ [z])) := by
          rw [hcont_val]
          obtain ⟨k1, hk1⟩ := even_iff_two_dvd.mp hqk_even
          obtain ⟨k2, hk2⟩ := hqprev_odd
          exact (hqk_even.mul_right z).add_odd ⟨k1 - k2 - 1, by omega⟩
        exact odd_three_le_not_dvd_two_pow h3 hodd_c hdvd
      · simp only [hpar, ↓reduceIte] at hzeq
        have hpz_pos : ∀ v ∈ b ++ [z], 1 ≤ v := fun v hv ↦
          (List.mem_append.mp hv).elim (hb1 v) fun h ↦ by rw [List.mem_singleton.mp h]; exact hz1
        have hdvd :=
          continuant_dvd_of_finEvalList_eq_div (by simp) hpz_pos (hzeq.symm.trans hγ_dyadic)
        have hcont_val : continuant (b ++ [z]) = continuant b * z + continuant b.dropLast :=
          continuant_concat hb_ne z
        have h3 : 3 ≤ continuant (b ++ [z]) := by
          rw [hcont_val]
          have hmul : 2 ≤ continuant b * z :=
            (show 2 = 2 * 1 by norm_num).trans_le (Nat.mul_le_mul hqk_ge2 hz1)
          have hqprev_pos : 1 ≤ continuant b.dropLast :=
            one_le_continuant fun v hv ↦ hb1 v (List.dropLast_subset b hv)
          omega
        exact odd_three_le_not_dvd_two_pow h3
          (hcont_val ▸ (hqk_even.mul_right z).add_odd hqprev_odd) hdvd
    refine ⟨z, d, hd_ne, hz_lo, hz_hi, hd1, hd_last hd_ne, fun hpar ↦ ?_, fun hpar2 ↦ ?_⟩
    · simp only [hpar, ↓reduceIte] at hzeq; simpa [b', List.append_assoc] using hzeq
    · have hpar1 : ¬ ((a.length + 1) % 2 = b.length % 2) := by omega
      simp only [hpar1, ↓reduceIte] at hzeq; exact hzeq

/-- **Shulga's interval-folding corollary (infinite extensions)**
(`\label{cor:qm-interval-folding}`): for any infinite regular continued fraction
`γ = infEvalInt 0 seq` extending `a ++ [a.sum + s]`, `minkowskiQuestion γ ∈ (0, 1)` is not a
dyadic rational `u / 2 ^ m`, shares the folded prefix `p` (`b' ++ [1]` when
`(a.length + 1) % 2 = b.length % 2`, or `b` when `(a.length + 2) % 2 = b.length % 2`) with
`2 ^ (s + 1) - 1 ≤ z ≤ 2 ^ (s + 2) - 1`, and either admits a canonical finite tail (possibly empty,
as for `[2, 2]`) when `?(γ) ∈ ℚ` or an infinite positive-integer tail when `?(γ) ∉ ℚ`. -/
theorem shulga_interval_folding_inf {a b : List ℕ} (ha_ne : a ≠ []) (ha1 : ∀ d ∈ a, 1 ≤ d)
    (ha_not1 : a ≠ [1]) (hb_ne : b ≠ []) (hb1 : ∀ d ∈ b, 1 ≤ d)
    (hb_last : 2 ≤ b.getLast hb_ne)
    (hb_eq : minkowskiQuestion (finEvalList 0 a) = finEvalList 0 b) (s : ℕ)
    {seq : ℕ → ℕ} (hseq : ∀ i, 1 ≤ i → 1 ≤ seq i)
    (hpre : ∀ (i : ℕ) (hi : i < a.length), seq (i + 1) = a[i])
    (hs_eq : seq (a.length + 1) = a.sum + s) :
    let γ := infEvalInt 0 seq
    let b' := b.dropLast ++ [b.getLast hb_ne - 1]
    let p := if (a.length + 1) % 2 = b.length % 2 then b' ++ [1] else b
    minkowskiQuestion γ ∈ Ioo (0 : ℝ) 1 ∧
      (¬ ∃ (u : ℤ) (m : ℕ), minkowskiQuestion γ = (u : ℝ) / (2 : ℝ) ^ m) ∧
      (∀ (i : ℕ) (hi : i < p.length), cfDigit (minkowskiQuestion γ) (i + 1) = p[i]) ∧
      (2 ^ (s + 1) - 1 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1) ∧
        cfDigit (minkowskiQuestion γ) (p.length + 1) ≤ 2 ^ (s + 2) - 1) ∧
      (0 < gaussMap^[p.length] (minkowskiQuestion γ) ∧
        gaussMap^[p.length] (minkowskiQuestion γ) < 1) ∧
      (¬ Irrational (minkowskiQuestion γ) →
        ∃ d : List ℕ, (∀ v ∈ d, 1 ≤ v) ∧ (∀ hd : d ≠ [], 2 ≤ d.getLast hd) ∧
          (d = [] → 2 ≤ cfDigit (minkowskiQuestion γ) (p.length + 1)) ∧
          minkowskiQuestion γ =
            finEvalList 0 (p ++ cfDigit (minkowskiQuestion γ) (p.length + 1) :: d)) ∧
      (Irrational (minkowskiQuestion γ) →
        (∀ j, 1 ≤ j → 1 ≤ cfDigit (minkowskiQuestion γ) j) ∧
          minkowskiQuestion γ = infEvalInt 0 (cfDigit (minkowskiQuestion γ))) := by
  dsimp only
  let γ := infEvalInt 0 seq
  have hmap_a : (List.range a.length).map (fun i ↦ seq (i + 1)) = a :=
    List.ext_getElem (by simp) fun i h1 _ ↦ by simp [hpre i (by simpa using h1)]
  have hn_fin : finEvalInt 0 seq (a.length + 1) = finEvalList 0 (a ++ [a.sum + s]) := by
    rw [finEvalInt_def, List.range_succ, List.map_append, List.map_singleton, hs_eq, hmap_a]
  have hn_upd : finEvalInt 0 (Function.update seq (a.length + 1) (seq (a.length + 1) + 1))
      (a.length + 1) = finEvalList 0 (a ++ [a.sum + s + 1]) := by
    have hmap_upd :
        (List.range a.length).map
          (fun i ↦ Function.update seq (a.length + 1) (seq (a.length + 1) + 1) (i + 1)) = a :=
      List.ext_getElem (by simp) fun i h1 _ ↦ by
        have hi : i < a.length := by simpa using h1
        simp [Function.update_of_ne (by omega : i + 1 ≠ a.length + 1), hpre i hi]
    rw [finEvalInt_def, List.range_succ, List.map_append, List.map_singleton, Function.update_self,
      hmap_upd, hs_eq]
  have hbetween :
      min (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1])) < γ ∧
      γ < max (finEvalList 0 (a ++ [a.sum + s])) (finEvalList 0 (a ++ [a.sum + s + 1])) := by
    rcases Nat.even_or_odd (a.length + 1) with he | ho
    · obtain ⟨h1, h2⟩ := infEvalInt_mem_Ioo_of_even 0 hseq (n := a.length + 1) (by omega) he
      rw [hn_fin] at h1; rw [hn_upd] at h2
      rw [min_eq_left (lt_trans h1 h2).le, max_eq_right (lt_trans h1 h2).le]; exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := infEvalInt_mem_Ioo_of_odd 0 hseq (n := a.length + 1) (by omega) ho
      rw [hn_upd] at h1; rw [hn_fin] at h2
      rw [min_eq_right (lt_trans h1 h2).le, max_eq_left (lt_trans h1 h2).le]; exact ⟨h1, h2⟩
  have hstrict :=
    shulga_interval_folding_strictBetween ha_ne ha1 ha_not1 hb_ne hb1 hb_last hb_eq s hbetween
  dsimp only at hstrict
  have hnot_dyad :=
    not_exists_div_two_pow_minkowskiQuestion_of_irrational (irrational_infEvalInt 0 hseq)
  refine ⟨hstrict.1, hnot_dyad, hstrict.2.1, hstrict.2.2.1, hstrict.2.2.2.1, fun hnot_irr ↦ ?_,
    fun hirr_q ↦ ?_⟩
  · exact hstrict.2.2.2.2 (by rw [Irrational, not_not] at hnot_irr; exact hnot_irr)
  · have hmemIco := Ioo_subset_Ico_self hstrict.1
    have hdig1 := (irrational_iff_forall_one_le_cfDigit hmemIco).mp hirr_q
    exact ⟨hdig1, eq_infEvalInt_of_one_le_cfDigit hmemIco hdig1⟩

end IntervalFolding

/-! ### Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- Concrete folding witnesses:
- Parity 1 (`a = [1, 1, 1]`, `b = [1, 3]`, `s = 0`,
  `([1, 1, 1].length + 1) % 2 = [1, 3].length % 2`):
  `?(finEvalList 0 [1, 1, 1, 3]) = finEvalList 0 [1, 2, 1, 1, 3, 1] = 23 / 32`.
- Parity 2 (`a = [2]`, `b = [2]`, `s = 0`, `([2].length + 2) % 2 = [2].length % 2`):
  `?(finEvalList 0 [2, 2]) = finEvalList 0 [2, 1, 1, 1] = 3 / 8`.
- Irrational-to-rational boundary witness (`a = [2]`, `s = 0`, `seq = fun _ ↦ 2`):
  `infEvalInt 0 (fun _ ↦ 2) = √2 - 1` is irrational, while
  `?(√2 - 1) = 2 / 5 = finEvalList 0 [2, 2]` is rational (non-dyadic) with empty tail after
  `z = 2`. -/
private theorem folding_witnesses :
    minkowskiQuestion (finEvalList 0 [1, 1, 1, 3]) =
        finEvalList 0 ([1, 2] ++ [1, 1] ++ [3, 1]) ∧
      minkowskiQuestion (finEvalList 0 [1, 1, 1, 3]) = 23 / 32 ∧
      minkowskiQuestion (finEvalList 0 [2, 2]) = finEvalList 0 ([2] ++ [1, 1] ++ [1]) ∧
      minkowskiQuestion (finEvalList 0 [2, 2]) = 3 / 8 ∧
      infEvalInt 0 (fun _ ↦ 2) = √2 - 1 ∧ Irrational (√2 - 1) ∧
      minkowskiQuestion (√2 - 1) = 2 / 5 ∧ ¬ Irrational (minkowskiQuestion (√2 - 1)) ∧
      (¬ ∃ (u : ℤ) (m : ℕ), minkowskiQuestion (√2 - 1) = (u : ℝ) / (2 : ℝ) ^ m) ∧
      minkowskiQuestion (√2 - 1) = finEvalList 0 [2, 2] ∧
      cfDigit (minkowskiQuestion (√2 - 1)) 1 = 2 ∧
      cfDigit (minkowskiQuestion (√2 - 1)) 2 = 2 ∧
      cfDigit (minkowskiQuestion (√2 - 1)) 3 = 0 := by
  have hq23 : minkowskiQuestion (finEvalList 0 [1, 1, 1]) = finEvalList 0 [1, 3] := by
    rw [show finEvalList 0 [1, 1, 1] = 2 / 3 by norm_num [finEvalList_cons, finEvalList_nil],
      show finEvalList 0 [1, 3] = 3 / 4 by norm_num [finEvalList_cons, finEvalList_nil],
      minkowskiQuestion_two_thirds]
  have hfold1' : minkowskiQuestion (finEvalList 0 [1, 1, 1, 3]) =
      finEvalList 0 ([1, 2] ++ [1, 1] ++ [3, 1]) := by
    simpa using gayfulinShulga_folding_even (a := [1, 1, 1]) (b := [1, 3])
      (by simp) (by simp) (by decide) (by simp) (by simp) (by simp) hq23 0 (by simp)
  have hfold1_val : finEvalList 0 ([1, 2] ++ [1, 1] ++ [3, 1]) = 23 / 32 := by
    norm_num [finEvalList_cons, finEvalList_nil]
  have hq12 : minkowskiQuestion (finEvalList 0 [2]) = finEvalList 0 [2] := by
    rw [show finEvalList 0 [2] = 1 / 2 by norm_num [finEvalList_cons, finEvalList_nil],
      minkowskiQuestion_half]
  have hfold2' : minkowskiQuestion (finEvalList 0 [2, 2]) =
      finEvalList 0 ([2] ++ [1, 1] ++ [1]) := by
    simpa using gayfulinShulga_folding_odd (a := [2]) (b := [2])
      (by simp) (by simp) (by decide) (by simp) (by simp) (by simp) hq12 0 (by simp)
  have hfold2_val : finEvalList 0 ([2] ++ [1, 1] ++ [1]) = 3 / 8 := by
    norm_num [finEvalList_cons, finEvalList_nil]
  have hseq2 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 2) i := fun _ _ ↦ by norm_num
  set x := infEvalInt 0 (fun _ ↦ 2)
  have hx_pos : 0 < x := infEvalInt_zero_pos hseq2
  have hx_lt1 : x < 1 := infEvalInt_zero_lt_one hseq2
  have hx_rec : x = (2 + x)⁻¹ := by
    simpa [x, gaussBranch_eq_inv] using infEvalInt_zero_eq_gaussBranch hseq2
  have hquad : (x + 1) ^ 2 = 2 := by
    have : x * (2 + x) = 1 :=
      (congrArg (· * (2 + x)) hx_rec).trans (inv_mul_cancel₀ (by linarith))
    nlinarith
  have hsqrt : x + 1 = √2 := by
    rw [← _root_.Real.sqrt_sq (by linarith : 0 ≤ x + 1), hquad]
  have hx_eq : x = √2 - 1 := by linarith
  have hqx_eq : minkowskiQuestion (√2 - 1) = 2 / 5 := by
    have hrec_x : 1 / ((2 : ℕ) + (√2 - 1)) = √2 - 1 := by
      rw [Nat.cast_ofNat, ← hx_eq, one_div]; exact hx_rec.symm
    have hq := minkowskiQuestion_one_div_natCast_add (a := 2) (by omega)
      (hx_eq ▸ hx_pos.le) (hx_eq ▸ hx_lt1.le)
    rw [hrec_x] at hq; norm_num at hq; linarith
  have hinf := shulga_interval_folding_inf (a := [2]) (b := [2]) (by simp) (by simp) (by decide)
    (by simp) (by simp) (by simp) hq12 0 hseq2 (fun _ _ ↦ by simp) rfl
  dsimp only at hinf
  have hgm1 : gaussMap (2 / 5 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [gaussMap_eq_fract_inv, Int.fract,
      show ⌊(2 / 5 : ℝ)⁻¹⌋ = 2 by rw [Int.floor_eq_iff]; norm_num]; norm_num
  have hgm2 : gaussMap ((2 : ℝ)⁻¹) = 0 := by rw [gaussMap_eq_fract_inv]; norm_num
  have hd1 : gaussDigit (2 / 5 : ℝ) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  have hd2 : gaussDigit ((2 : ℝ)⁻¹) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  refine ⟨hfold1', hfold1'.trans hfold1_val, hfold2', hfold2'.trans hfold2_val,
    hx_eq, hx_eq ▸ irrational_infEvalInt 0 hseq2, hqx_eq, fun h ↦ (hqx_eq ▸ h) ⟨2 / 5, by norm_num⟩,
    by rw [← hx_eq]; exact hinf.2.1,
    hqx_eq.trans (by norm_num [finEvalList_cons, finEvalList_nil]),
    by rw [hqx_eq, cfDigit_succ, Function.iterate_zero_apply, hd1]; rfl,
    by rw [hqx_eq, cfDigit_succ, Function.iterate_one, hgm1, hd2]; rfl,
    by rw [hqx_eq, cfDigit_succ, Function.iterate_succ_apply, Function.iterate_one, hgm1, hgm2,
      gaussDigit_zero]; rfl⟩

end Witnesses

end PaperLib.Real
