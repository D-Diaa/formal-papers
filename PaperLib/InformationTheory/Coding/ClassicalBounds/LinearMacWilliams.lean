module

public import PaperLib.InformationTheory.Coding.ClassicalBounds.DistanceBounds
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.InformationTheory.Coding.MacWilliams.Normalized
public import TauCeti.InformationTheory.Coding.Tetracode

import Mathlib.Tactic.FinCases

/-!
# Linear Block Code Bridges, Parity-Check Column Criterion, and MacWilliams Identities

This module extends the canonical `TauCeti.LinearCode 𝔽 ι`, `Submodule.euclideanDual`,
`Set.weightEnumerator`, and `TauCeti.krawtchouk` APIs over arbitrary finite coordinate types
`[Fintype ι]`, connecting them to the nonlinear distance bounds in
`PaperLib.InformationTheory.Coding.ClassicalBounds.DistanceBounds`:

1. **Finset bridge for finite linear codes**: `InformationTheory.CodingBounds.linearCodeFinset`
   realizing `C : TauCeti.LinearCode 𝔽 ι` as a `Finset (ι → 𝔽)` with cardinality
   `Fintype.card 𝔽 ^ Module.finrank 𝔽 C` and nontriviality equivalence `2 ≤ card ↔ C ≠ ⊥`.
2. **Nonlinear-vs-linear MDS equivalence and duality**:
   `InformationTheory.CodingBounds.isMDSCode_linearCodeFinset_iff` bridging the nonlinear
   `IsMDSCode` predicate to `TauCeti.IsMDS`, `isMDSCode_linear_iff_finrank`, and
   `isMDSCode_euclideanDual_iff`.
3. **Exact-size parity-check column criterion**:
   `le_hammingMinDist_iff_parityCheck_card_sub_one_cols_linearIndependent`
   proving over arbitrary `[Field 𝔽]` (without requiring `[Fintype 𝔽]`) that for `1 ≤ d` with
   `d - 1 ≤ |ι|`, a nonzero linear code has minimum distance at least `d` iff every subset of
   exactly `d - 1` columns of a parity-check matrix `H` is linearly independent.
4. **Evaluated bivariate weight enumerators over commutative semirings**:
   `InformationTheory.CodingBounds.weightEnumerator` evaluated in any `[CommSemiring R]`, with
   weight-distribution expansion (`weightEnumerator_eq_sum_weightDistribution`), homogeneity,
   evaluations at `(1, 1)` and `(1, 0)`, explicit `⊥` and `⊤` formulas over `[CommSemiring R]`,
   and the `MvPolynomial.aeval` bridge over `[CommRing R]`.
5. **Finite Fourier transform, Poisson summation, MacWilliams identity, and Krawtchouk
   expansion**: `InformationTheory.CodingBounds.codeFourierTransform`, Poisson summation on
   `C` and `C.euclideanDual` (`poisson_summation_linearCode`), exact Fourier transform of the
   weight monomial (`codeFourierTransform_weightMonomial`), division-free and normalized
   MacWilliams identities (`card_mul_weightEnumerator_euclideanDual`, `macwilliams_identity`),
   self-dual invariance (`weightEnumerator_selfDual`), and Krawtchouk dual weight distribution
   expansion over any characteristic-zero field `K`
   (`weightDistribution_euclideanDual_eq_inv_card_mul_sum_krawtchouk`).
6. **Concrete witnesses**: binary repetition/single-parity-check MacWilliams duality on
   $\mathbb{F}_2^3$, ternary self-dual MDS tetracode $[4, 2, 3]_3$, a primitive additive character
   witness for `poisson_summation_linearCode` on $\mathbb{F}_2^3$, and a binary
   $[7, 4, \ge 3]_2$ Varshamov existence witness.

## Main declarations

All declarations live in `namespace InformationTheory.CodingBounds`:

* `linearCodeFinset`
* `card_linearCodeFinset`
* `isMDSCode_linearCodeFinset_iff`
* `isMDSCode_linear_iff_finrank`
* `isMDSCode_euclideanDual_iff`
* `le_hammingMinDist_iff_parityCheck_card_sub_one_cols_linearIndependent`
* `weightEnumerator`
* `weightEnumerator_eq_sum_weightDistribution`
* `weightEnumerator_homogeneous`
* `weightEnumerator_top`
* `codeFourierTransform`
* `poisson_summation_linearCode`
* `codeFourierTransform_weightMonomial`
* `card_mul_weightEnumerator_euclideanDual`
* `macwilliams_identity`
* `weightEnumerator_selfDual`
* `weightDistribution_euclideanDual_eq_inv_card_mul_sum_krawtchouk`

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  (1977), Chapters 1, 5, 11.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press (2003), Chapters 1, 2, 7.
* J. H. van Lint, *Introduction to Coding Theory*, 3rd ed., Springer (1999), Chapters 3–5.
-/

public section

namespace InformationTheory.CodingBounds

/-! ### Finset bridge for finite linear codes -/

section LinearCodeFinsetAPI

/-- The finite set of codewords of a linear code `C : TauCeti.LinearCode 𝔽 ι` over a finite
coordinate set `ι` and finite alphabet `𝔽`. -/
noncomputable def linearCodeFinset {ι 𝔽 : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    (C : TauCeti.LinearCode 𝔽 ι) : Finset (ι → 𝔽) := by
  classical
  exact (C : Set (ι → 𝔽)).toFinset

/-- Membership in `linearCodeFinset C` is equivalent to membership in the submodule `C`. -/
@[simp, grind =]
theorem mem_linearCodeFinset {ι 𝔽 : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    {C : TauCeti.LinearCode 𝔽 ι} {x : ι → 𝔽} :
    x ∈ linearCodeFinset C ↔ x ∈ C := by
  classical
  simp [linearCodeFinset]

/-- The underlying set of `linearCodeFinset C` coincides with the carrier set of `C`. -/
@[simp, grind =]
theorem coe_linearCodeFinset {ι 𝔽 : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    (C : TauCeti.LinearCode 𝔽 ι) :
    (linearCodeFinset C : Set (ι → 𝔽)) = (C : Set (ι → 𝔽)) := by
  ext x
  simp

/-- The cardinality of `linearCodeFinset C` equals `Nat.card C`. -/
theorem card_linearCodeFinset_eq_natCard {ι 𝔽 : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    (C : TauCeti.LinearCode 𝔽 ι) :
    (linearCodeFinset C).card = Nat.card C := by
  classical
  rw [linearCodeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rfl

/-- Over a finite field `𝔽`, a linear code `C : TauCeti.LinearCode 𝔽 ι` of dimension `k` has
`|𝔽| ^ k` codewords. -/
theorem card_linearCodeFinset {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    (C : TauCeti.LinearCode 𝔽 ι) :
    (linearCodeFinset C).card = Fintype.card 𝔽 ^ Module.finrank 𝔽 C := by
  classical
  rw [card_linearCodeFinset_eq_natCard, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := 𝔽) (V := C)]

/-- A linear code over a finite field contains at least two codewords iff it is nonzero. -/
theorem two_le_card_linearCodeFinset_iff {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    {C : TauCeti.LinearCode 𝔽 ι} :
    2 ≤ (linearCodeFinset C).card ↔ C ≠ ⊥ := by
  rw [card_linearCodeFinset]
  constructor
  · intro h hbot
    rw [hbot, finrank_bot, pow_zero] at h
    omega
  · intro hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : Nontrivial C := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hdim : 0 < Module.finrank 𝔽 C := Module.finrank_pos
    have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
    calc 2 ≤ Fintype.card 𝔽 ^ 1 := by simpa using hq
      _ ≤ Fintype.card 𝔽 ^ Module.finrank 𝔽 C := Nat.pow_le_pow_right (by omega) hdim

end LinearCodeFinsetAPI

/-! ### Nonlinear-vs-linear MDS equivalence and exact parity-check column criterion -/

section LinearMDSAndParityCheck

/-- For a linear code over a finite field, the nonlinear MDS predicate
`IsMDSCode (linearCodeFinset C)` is equivalent to the linear MDS predicate `TauCeti.IsMDS C`. -/
theorem isMDSCode_linearCodeFinset_iff {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] (C : TauCeti.LinearCode 𝔽 ι) :
    IsMDSCode (linearCodeFinset C) ↔ TauCeti.IsMDS C := by
  rw [isMDSCode_iff, TauCeti.isMDS_def, two_le_card_linearCodeFinset_iff, card_linearCodeFinset,
    coe_linearCodeFinset]
  have hq : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  have hd_le : (C : Set (ι → 𝔽)).hammingMinDist ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  constructor
  · rintro ⟨hne, hpow⟩
    refine ⟨hne, ?_⟩
    have hexp : Module.finrank 𝔽 C = Fintype.card ι - (C : Set (ι → 𝔽)).hammingMinDist + 1 :=
      Nat.pow_right_injective hq hpow
    omega
  · rintro ⟨hne, hsum⟩
    refine ⟨hne, ?_⟩
    congr 1
    omega

/-- Dimension-distance characterization of linear MDS codes via `IsMDSCode`:
`IsMDSCode (linearCodeFinset C)` iff `C ≠ ⊥` and `dim C + d_min(C) = |ι| + 1`. -/
theorem isMDSCode_linear_iff_finrank {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] (C : TauCeti.LinearCode 𝔽 ι) :
    IsMDSCode (linearCodeFinset C) ↔
      C ≠ ⊥ ∧ Module.finrank 𝔽 C + (C : Set (ι → 𝔽)).hammingMinDist = Fintype.card ι + 1 := by
  rw [isMDSCode_linearCodeFinset_iff, TauCeti.isMDS_def]

/-- **Duality of MDS codes (nonlinear finset form)**: a proper nonzero linear code `C` satisfies
`IsMDSCode (linearCodeFinset C)` iff its Euclidean dual `C.euclideanDual` does. -/
theorem isMDSCode_euclideanDual_iff {ι 𝔽 : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] {C : TauCeti.LinearCode 𝔽 ι} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    IsMDSCode (linearCodeFinset C) ↔ IsMDSCode (linearCodeFinset C.euclideanDual) := by
  rw [isMDSCode_linearCodeFinset_iff, isMDSCode_linearCodeFinset_iff]
  exact TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop

/-- **Exact-size parity-check column criterion**: over any field `𝔽`, when `1 ≤ d` and
`d - 1 ≤ Fintype.card ι`, a nonzero linear code `C` with parity-check matrix `H` has minimum
Hamming distance at least `d` iff every subset of exactly `d - 1` columns of `H` is linearly
independent. -/
theorem le_hammingMinDist_iff_parityCheck_card_sub_one_cols_linearIndependent
    {ι 𝔽 ρ : Type*} [Fintype ι] [Field 𝔽] [DecidableEq 𝔽] {C : TauCeti.LinearCode 𝔽 ι}
    {H : Matrix ρ ι 𝔽} (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d - 1 ≤ Fintype.card ι) :
    d ≤ (C : Set (ι → 𝔽)).hammingMinDist ↔
      ∀ s : Finset ι, s.card = d - 1 → LinearIndependent 𝔽 (fun i : s ↦ H.col i) := by
  rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH hd]
  constructor
  · intro h s hs
    exact h s (by omega)
  · intro h s hs
    have hs_le : s.card ≤ d - 1 := by omega
    obtain ⟨t, hst, ht_card⟩ := Finset.exists_superset_card_eq hs_le hdn
    have hli_t : LinearIndependent 𝔽 (fun i : t ↦ H.col i) := h t ht_card
    let incl : s → t := fun i ↦ ⟨i.1, hst i.2⟩
    have hincl : Function.Injective incl := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : t → ι) hab)
    exact hli_t.comp incl hincl

end LinearMDSAndParityCheck

/-! ### Evaluated weight enumerators, Fourier Poisson summation, MacWilliams, and Krawtchouk -/

section WeightEnumeratorAndMacWilliams

/-- The homogeneous bivariate weight enumerator of a linear code `C : TauCeti.LinearCode 𝔽 ι`
evaluated at `(X, Y)` in any commutative semiring `R`:
`W_C(X, Y) = ∑_{c ∈ C} X^{|ι| - wt(c)} Y^{wt(c)}`. -/
noncomputable def weightEnumerator {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (X Y : R) : R :=
  ∑ c ∈ linearCodeFinset C, X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c

/-- Definitional unfolding of `weightEnumerator`. -/
theorem weightEnumerator_def {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (X Y : R) :
    weightEnumerator C X Y =
      ∑ c ∈ linearCodeFinset C, X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c := by
  rfl

/-- Bridge from `weightEnumerator C X Y` to `MvPolynomial.aeval ![X, Y]` of the canonical
polynomial weight enumerator `(C : Set (ι → 𝔽)).weightEnumerator` over any commutative ring `R`. -/
theorem weightEnumerator_eq_aeval {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommRing R] (C : TauCeti.LinearCode 𝔽 ι) (X Y : R) :
    weightEnumerator C X Y =
      MvPolynomial.aeval ![X, Y] (C : Set (ι → 𝔽)).weightEnumerator := by
  classical
  rw [weightEnumerator_def, Set.weightEnumerator_eq_sum (C : Set (ι → 𝔽)).toFinite]
  have hfin : (C : Set (ι → 𝔽)).toFinite.toFinset = linearCodeFinset C := by
    ext x
    simp
  rw [hfin, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

/-- Weight-distribution expansion `W_C(X, Y) = ∑_{w = 0}^{|ι|} A_w X^{|ι| - w} Y^w` in any
commutative semiring `R`. -/
theorem weightEnumerator_eq_sum_weightDistribution {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽]
    [Fintype 𝔽] [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (X Y : R) :
    weightEnumerator C X Y =
      ∑ w ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → 𝔽)).weightDistribution w : R) * X ^ (Fintype.card ι - w) * Y ^ w := by
  classical
  rw [weightEnumerator_def]
  have hmaps : ∀ c ∈ linearCodeFinset C, hammingNorm c ∈ Finset.range (Fintype.card ι + 1) := by
    intro c _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hammingNorm_le_card_fintype (x := c))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconst : ∑ c ∈ (linearCodeFinset C).filter (fun c ↦ hammingNorm c = w),
      X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c =
      (((linearCodeFinset C).filter (fun c ↦ hammingNorm c = w)).card : R) *
        X ^ (Fintype.card ι - w) * Y ^ w := by
    have hcongr : ∑ c ∈ (linearCodeFinset C).filter (fun c ↦ hammingNorm c = w),
        X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c =
        ∑ _c ∈ (linearCodeFinset C).filter (fun c ↦ hammingNorm c = w),
          X ^ (Fintype.card ι - w) * Y ^ w :=
      Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hconst]
  have hfin : (C : Set (ι → 𝔽)).toFinite.toFinset = linearCodeFinset C := by
    ext x
    simp
  rw [Set.weightDistribution_eq_card_filter (C : Set (ι → 𝔽)).toFinite w, hfin]

/-- Homogeneity of degree `|ι|`: `W_C(t X, t Y) = t ^ |ι| * W_C(X, Y)` in any commutative
semiring `R`. -/
theorem weightEnumerator_homogeneous {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) (t X Y : R) :
    weightEnumerator C (t * X) (t * Y) = t ^ Fintype.card ι * weightEnumerator C X Y := by
  rw [weightEnumerator_def, weightEnumerator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype (x := c)
  calc (t * X) ^ (Fintype.card ι - hammingNorm c) * (t * Y) ^ hammingNorm c
      = (t ^ (Fintype.card ι - hammingNorm c) * t ^ hammingNorm c) *
          (X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c) := by
          rw [mul_pow, mul_pow]; ring
    _ = t ^ (Fintype.card ι - hammingNorm c + hammingNorm c) *
          (X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c) := by rw [pow_add]
    _ = t ^ Fintype.card ι * (X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c) := by
          rw [Nat.sub_add_cancel hw]

/-- Evaluating `W_C(1, 1)` counts the total number of codewords. -/
@[simp, grind =]
theorem weightEnumerator_one_one {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) :
    weightEnumerator C (1 : R) 1 = ((linearCodeFinset C).card : R) := by
  rw [weightEnumerator_def]
  simp

/-- Evaluating `W_C(1, 0)` equals `1`, reflecting the unique zero codeword of weight `0`. -/
@[simp, grind =]
theorem weightEnumerator_one_zero {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (C : TauCeti.LinearCode 𝔽 ι) :
    weightEnumerator C (1 : R) 0 = 1 := by
  rw [weightEnumerator_def]
  rw [Finset.sum_eq_single (0 : ι → 𝔽)]
  · simp
  · intro c _ hc0
    have hpos : hammingNorm c ≠ 0 := (hammingNorm_pos_iff.mpr hc0).ne'
    simp [zero_pow hpos]
  · intro h0
    exact absurd (mem_linearCodeFinset.mpr C.zero_mem) h0

/-- Weight enumerator of the zero code `⊥`: `W_⊥(X, Y) = X ^ |ι|` in any commutative semiring
`R`. -/
@[simp, grind =]
theorem weightEnumerator_bot {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (X Y : R) :
    weightEnumerator (⊥ : TauCeti.LinearCode 𝔽 ι) X Y = X ^ Fintype.card ι := by
  have hbot : linearCodeFinset (⊥ : TauCeti.LinearCode 𝔽 ι) = {0} := by
    ext x
    simp
  rw [weightEnumerator_def, hbot]
  simp

/-- Weight enumerator of the full ambient space `⊤`: `W_⊤(X, Y) = (X + (q - 1) Y) ^ |ι|` in any
commutative semiring `R`. -/
theorem weightEnumerator_top {ι 𝔽 R : Type*} [Fintype ι] [Semiring 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommSemiring R] (X Y : R) :
    weightEnumerator (⊤ : TauCeti.LinearCode 𝔽 ι) X Y =
      (X + ((Fintype.card 𝔽 - 1 : ℕ) : R) * Y) ^ Fintype.card ι := by
  classical
  have htop : linearCodeFinset (⊤ : TauCeti.LinearCode 𝔽 ι) = Finset.univ := by
    ext x
    simp
  rw [weightEnumerator_def, htop]
  have hterm : ∀ c : ι → 𝔽,
      X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c =
        ∏ i : ι, (if c i = 0 then X else Y) := by
    intro c
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hne_card : (Finset.univ.filter fun i : ι ↦ ¬ c i = 0).card = hammingNorm c := rfl
    have heq_card : (Finset.univ.filter fun i : ι ↦ c i = 0).card =
        Fintype.card ι - hammingNorm c := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i : ι ↦ c i = 0)
      rw [Finset.card_univ, hne_card] at hsum
      omega
    rw [heq_card, hne_card]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : ι) (a : 𝔽) ↦ if a = 0 then X else Y)]
  have hcoord : (∑ a : 𝔽, if a = 0 then X else Y) = X + ((Fintype.card 𝔽 - 1 : ℕ) : R) * Y := by
    rw [← Finset.add_sum_erase Finset.univ (fun a : 𝔽 ↦ if a = 0 then X else Y) (Finset.mem_univ 0)]
    simp only [↓reduceIte]
    have herase : ∑ a ∈ Finset.univ.erase (0 : 𝔽), (if a = 0 then X else Y) =
        ∑ _a ∈ Finset.univ.erase (0 : 𝔽), Y :=
      Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      nsmul_eq_mul]
  rw [Finset.prod_congr rfl fun _ _ ↦ hcoord, Finset.prod_const, Finset.card_univ]

/-- Finite additive-character Fourier transform on `ι → 𝔽`:
`f̂(y) = ∑_{x ∈ 𝔽^ι} ψ(x ⬝ᵥ y) · f(x)`. -/
def codeFourierTransform {ι 𝔽 S : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝔽] [Fintype 𝔽]
    [CommRing S] (ψ : AddChar 𝔽 S) (f : (ι → 𝔽) → S) (y : ι → 𝔽) : S :=
  ∑ x : ι → 𝔽, ψ (x ⬝ᵥ y) * f x

/-- Definitional unfolding of `codeFourierTransform`. -/
theorem codeFourierTransform_def {ι 𝔽 S : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝔽]
    [Fintype 𝔽] [CommRing S] (ψ : AddChar 𝔽 S) (f : (ι → 𝔽) → S) (y : ι → 𝔽) :
    codeFourierTransform ψ f y = ∑ x : ι → 𝔽, ψ (x ⬝ᵥ y) * f x := by
  rfl

/-- **Finite Poisson summation formula for linear codes**: for any primitive additive character
`ψ : AddChar 𝔽 S` into an integral domain `S`,
`∑_{c ∈ C} f̂(c) = |C| · ∑_{y ∈ C⊥} f(y)`. -/
theorem poisson_summation_linearCode {ι 𝔽 S : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝔽]
    [Fintype 𝔽] [CommRing S] [IsDomain S] {ψ : AddChar 𝔽 S} (hψ : ψ.IsPrimitive)
    (C : TauCeti.LinearCode 𝔽 ι) (f : (ι → 𝔽) → S) :
    ∑ c ∈ linearCodeFinset C, codeFourierTransform ψ f c =
      ((linearCodeFinset C).card : S) * ∑ y ∈ linearCodeFinset C.euclideanDual, f y := by
  classical
  have hsum := Submodule.sum_sum_addChar_dotProduct_smul (C := C) (M := S) hψ f
  have hC : ∑ c ∈ linearCodeFinset C, codeFourierTransform ψ f c =
      ∑ c : C, ∑ x : ι → 𝔽, ψ ((c : ι → 𝔽) ⬝ᵥ x) • f x := by
    rw [Finset.sum_subtype (linearCodeFinset C) (fun _ ↦ mem_linearCodeFinset)
      (codeFourierTransform ψ f)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [codeFourierTransform_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dotProduct_comm, smul_eq_mul]
  have hD : ∑ y ∈ linearCodeFinset C.euclideanDual, f y =
      ∑ y : C.euclideanDual, f (y : ι → 𝔽) :=
    Finset.sum_subtype (linearCodeFinset C.euclideanDual) (fun _ ↦ mem_linearCodeFinset) f
  have hcard : (linearCodeFinset C).card = Fintype.card C := by
    rw [card_linearCodeFinset_eq_natCard, Nat.card_eq_fintype_card]
  rw [hC, hsum, hD, hcard, nsmul_eq_mul]

/-- Exact finite Fourier transform of the weight monomial `y ↦ X^{|ι| - wt(y)} Y^{wt(y)}` with
respect to a primitive additive character `ψ`:
`∑_{y ∈ 𝔽^ι} ψ(y ⬝ᵥ x) X^{|ι| - wt(y)} Y^{wt(y)} =`
`(X + (q - 1) Y)^{|ι| - wt(x)} (X - Y)^{wt(x)}`. -/
theorem codeFourierTransform_weightMonomial {ι 𝔽 S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [CommRing S] [IsDomain S] {ψ : AddChar 𝔽 S}
    (hψ : ψ.IsPrimitive) (X Y : S) (x : ι → 𝔽) :
    codeFourierTransform ψ (fun y ↦ X ^ (Fintype.card ι - hammingNorm y) * Y ^ hammingNorm y) x =
      (X + ((Fintype.card 𝔽 : S) - 1) * Y) ^ (Fintype.card ι - hammingNorm x) *
        (X - Y) ^ hammingNorm x := by
  classical
  have hpoly := Submodule.sum_addChar_dotProduct_smul_weightMonomial (ι := ι) hψ x
  have heval := congrArg (MvPolynomial.eval ![X, Y]) hpoly
  rw [map_sum] at heval
  have hlhs : ∑ y : ι → 𝔽, MvPolynomial.eval ![X, Y]
        (ψ (x ⬝ᵥ y) • (MvPolynomial.X 0 ^ (Fintype.card ι - hammingNorm y) *
          MvPolynomial.X 1 ^ hammingNorm y : MvPolynomial (Fin 2) S)) =
      codeFourierTransform ψ
        (fun y ↦ X ^ (Fintype.card ι - hammingNorm y) * Y ^ hammingNorm y) x := by
    rw [codeFourierTransform_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, dotProduct_comm]
    simp
  rw [hlhs] at heval
  simpa using heval

/-- **Division-free MacWilliams identity**: for any linear code `C : TauCeti.LinearCode 𝔽 ι` over
a finite field `𝔽` of size `q` and any commutative ring `R`,
`|C| · W_{C⊥}(X, Y) = W_C(X + (q - 1) Y, X - Y)`. -/
theorem card_mul_weightEnumerator_euclideanDual {ι 𝔽 R : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [CommRing R] (C : TauCeti.LinearCode 𝔽 ι) (X Y : R) :
    ((linearCodeFinset C).card : R) * weightEnumerator C.euclideanDual X Y =
      weightEnumerator C (X + ((Fintype.card 𝔽 : R) - 1) * Y) (X - Y) := by
  rw [weightEnumerator_eq_aeval, weightEnumerator_eq_aeval, card_linearCodeFinset_eq_natCard]
  have h := TauCeti.aeval_macWilliams_identity
    (Submodule.natCard_mul_weightEnumerator_euclideanDual C) X Y
  simpa [Nat.card_eq_fintype_card] using h

/-- **MacWilliams identity**: for any linear code `C : TauCeti.LinearCode 𝔽 ι` over a finite field
`𝔽` of size `q` and any field `K` of characteristic `0`,
`W_{C⊥}(X, Y) = |C|⁻¹ · W_C(X + (q - 1) Y, X - Y)`. -/
theorem macwilliams_identity {ι 𝔽 K : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    [Field K] [CharZero K] (C : TauCeti.LinearCode 𝔽 ι) (X Y : K) :
    weightEnumerator C.euclideanDual X Y =
      ((linearCodeFinset C).card : K)⁻¹ *
        weightEnumerator C (X + ((Fintype.card 𝔽 : K) - 1) * Y) (X - Y) := by
  have hpos : 0 < (linearCodeFinset C).card :=
    Finset.card_pos.mpr ⟨0, mem_linearCodeFinset.mpr C.zero_mem⟩
  have hne : ((linearCodeFinset C).card : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have h := card_mul_weightEnumerator_euclideanDual (R := K) C X Y
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr h

/-- Self-dual MacWilliams invariance: if `C` is Euclidean self-dual (`C = C.euclideanDual`), then
`W_C(X, Y) = |C|⁻¹ · W_C(X + (q - 1) Y, X - Y)` over any characteristic-zero field `K`. -/
theorem weightEnumerator_selfDual {ι 𝔽 K : Type*} [Fintype ι] [Field 𝔽] [Fintype 𝔽]
    [DecidableEq 𝔽] [Field K] [CharZero K] {C : TauCeti.LinearCode 𝔽 ι}
    (hC : C.IsSelfDual) (X Y : K) :
    weightEnumerator C X Y =
      ((linearCodeFinset C).card : K)⁻¹ *
        weightEnumerator C (X + ((Fintype.card 𝔽 : K) - 1) * Y) (X - Y) := by
  have hdual : C.euclideanDual = C := (Submodule.isSelfDual_iff.mp hC).symm
  simpa [hdual] using macwilliams_identity (K := K) C X Y

/-- **Krawtchouk expansion of dual weight distributions** over any characteristic-zero field `K`:
`A_w(C⊥) = |C|⁻¹ · ∑_{j = 0}^{|ι|} A_j(C) · K_w(j; |ι|, q)`. -/
theorem weightDistribution_euclideanDual_eq_inv_card_mul_sum_krawtchouk {ι 𝔽 K : Type*}
    [Fintype ι] [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] [Field K] [CharZero K]
    (C : TauCeti.LinearCode 𝔽 ι) (w : ℕ) :
    ((C.euclideanDual : Set (ι → 𝔽)).weightDistribution w : K) =
      ((linearCodeFinset C).card : K)⁻¹ *
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          ((C : Set (ι → 𝔽)).weightDistribution j : K) *
            (TauCeti.krawtchouk (Fintype.card 𝔽) (Fintype.card ι) w j : K) := by
  have hpos : 0 < (linearCodeFinset C).card :=
    Finset.card_pos.mpr ⟨0, mem_linearCodeFinset.mpr C.zero_mem⟩
  have hne : ((linearCodeFinset C).card : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hz_nat := TauCeti.natCard_mul_weightDistribution_euclideanDual w C
  rw [← card_linearCodeFinset_eq_natCard, Nat.card_eq_fintype_card] at hz_nat
  have hz := congrArg (Int.cast (R := K)) hz_nat
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hz
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr hz

end WeightEnumeratorAndMacWilliams

/-! ### Concrete duality, Poisson summation, MacWilliams, and Varshamov witnesses -/

section Witnesses

/-- Concrete MacWilliams duality witness on `𝔽₂³`: the binary `[3, 1, 3]₂` repetition code `C` and
its Euclidean dual `[3, 2, 2]₂` single parity-check code `C.euclideanDual` are both MDS, satisfy
`W_C(X, Y) = X³ + Y³`, `W_{C⊥}(X, Y) = X³ + 3 X Y²`, and obey `macwilliams_identity` over `ℚ`. -/
theorem witness_binary_repetition_parityCheck_macwilliams :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    C.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) ∧
      IsMDSCode (linearCodeFinset C) ∧
      IsMDSCode (linearCodeFinset C.euclideanDual) ∧
      (∀ X Y : ℚ, weightEnumerator C X Y = X ^ 3 + Y ^ 3) ∧
      (∀ X Y : ℚ, weightEnumerator C.euclideanDual X Y = X ^ 3 + 3 * X * Y ^ 2) := by
  dsimp only
  set C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
  have hdual : C.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :=
    TauCeti.euclideanDual_repetitionCode (ZMod 2) (Fin 3)
  have hmdsC : IsMDSCode (linearCodeFinset C) :=
    (isMDSCode_linearCodeFinset_iff C).mpr (TauCeti.isMDS_repetitionCode (F := ZMod 2) (ι := Fin 3))
  have hmdsD : IsMDSCode (linearCodeFinset C.euclideanDual) := by
    rw [hdual]
    exact (isMDSCode_linearCodeFinset_iff _).mpr
      (TauCeti.isMDS_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide))
  have hWC : ∀ X Y : ℚ, weightEnumerator C X Y = X ^ 3 + Y ^ 3 := by
    intro X Y
    have hset : linearCodeFinset C =
        ({(0 : Fin 3 → ZMod 2), Function.const (Fin 3) (1 : ZMod 2)} :
          Finset (Fin 3 → ZMod 2)) := by
      ext v
      simp only [mem_linearCodeFinset, Finset.mem_insert, Finset.mem_singleton, C,
        TauCeti.mem_repetitionCode]
      constructor
      · rintro ⟨a, rfl⟩
        fin_cases a
        · left; ext i; rfl
        · right; ext i; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [weightEnumerator_def, hset, Finset.sum_pair (by decide)]
    have hw0 : hammingNorm (0 : Fin 3 → ZMod 2) = 0 := by decide
    have hw1 : hammingNorm (Function.const (Fin 3) (1 : ZMod 2)) = 3 := by decide
    rw [hw0, hw1]
    simp [Fintype.card_fin]
  have hWD : ∀ X Y : ℚ, weightEnumerator C.euclideanDual X Y = X ^ 3 + 3 * X * Y ^ 2 := by
    intro X Y
    have hcard : (linearCodeFinset C).card = 2 := by
      rw [card_linearCodeFinset, TauCeti.finrank_repetitionCode]
      decide
    rw [macwilliams_identity (K := ℚ) C X Y, hcard, hWC]
    norm_num [ZMod.card]
    ring
  exact ⟨hdual, hmdsC, hmdsD, hWC, hWD⟩

/-- Concrete self-dual MDS witness on `𝔽₃⁴`: the ternary tetracode `[4, 2, 3]₃` is self-dual,
MDS, has weight enumerator `W_C(X, Y) = X⁴ + 8 X Y³`, and is fixed by the MacWilliams
transformation. -/
theorem witness_tetracode_selfDual_macwilliams :
    let C : TauCeti.LinearCode (ZMod 3) (Fin 4) := TauCeti.tetracode
    C.IsSelfDual ∧
      IsMDSCode (linearCodeFinset C) ∧
      (∀ X Y : ℚ, weightEnumerator C X Y = X ^ 4 + 8 * X * Y ^ 3) ∧
      (∀ X Y : ℚ, ((1 : ℚ) / 9) * weightEnumerator C (X + 2 * Y) (X - Y) =
        weightEnumerator C X Y) := by
  dsimp only
  set C : TauCeti.LinearCode (ZMod 3) (Fin 4) := TauCeti.tetracode
  have hself : C.IsSelfDual := TauCeti.isSelfDual_tetracode
  have hmds : IsMDSCode (linearCodeFinset C) := by
    rw [isMDSCode_linear_iff_finrank]
    refine ⟨?_, ?_⟩
    · intro hbot
      have hdim : Module.finrank (ZMod 3) C = 2 := TauCeti.finrank_tetracode
      rw [hbot, finrank_bot] at hdim
      omega
    · rw [TauCeti.finrank_tetracode, TauCeti.hammingMinDist_tetracode, Fintype.card_fin]
  have hW : ∀ X Y : ℚ, weightEnumerator C X Y = X ^ 4 + 8 * X * Y ^ 3 := by
    intro X Y
    rw [weightEnumerator_eq_aeval, TauCeti.weightEnumerator_tetracode]
    simp
  have hMW : ∀ X Y : ℚ, ((1 : ℚ) / 9) * weightEnumerator C (X + 2 * Y) (X - Y) =
      weightEnumerator C X Y := by
    intro X Y
    have hcard : (linearCodeFinset C).card = 9 := by
      rw [card_linearCodeFinset_eq_natCard]
      exact TauCeti.natCard_tetracode
    have h := weightEnumerator_selfDual (K := ℚ) hself X Y
    rw [hcard] at h
    have hq : ((Fintype.card (ZMod 3) : ℚ) - 1) = 2 := by norm_num
    rw [hq] at h
    linarith
  exact ⟨hself, hmds, hW, hMW⟩

/-- Concrete `AddChar.IsPrimitive` witness for `poisson_summation_linearCode`: the sign additive
character `ψ : AddChar (ZMod 2) ℚ` (`0 ↦ 1, 1 ↦ -1`) is primitive, instantiating finite Poisson
summation on the binary repetition code `C ≤ Fin 3 → ZMod 2`. -/
theorem witness_poisson_summation_zmod_two :
    ∃ ψ : AddChar (ZMod 2) ℚ, ψ.IsPrimitive ∧
      ∀ f : (Fin 3 → ZMod 2) → ℚ,
        ∑ c ∈ linearCodeFinset (TauCeti.repetitionCode (ZMod 2) (Fin 3)),
          codeFourierTransform ψ f c =
        2 * ∑ y ∈ linearCodeFinset (TauCeti.repetitionCode (ZMod 2) (Fin 3)).euclideanDual,
          f y := by
  let ψ : AddChar (ZMod 2) ℚ :=
    { toFun := fun a ↦ if a = 0 then 1 else -1
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp (config := { decide := true }) }
  have hprim : ψ.IsPrimitive := by
    intro a ha
    have ha1 : a = 1 := by
      fin_cases a
      · exact absurd rfl ha
      · rfl
    subst ha1
    intro h1
    have hval := congrArg (fun χ : AddChar (ZMod 2) ℚ ↦ χ 1) h1
    have hne : (ψ.mulShift 1) 1 ≠ (1 : AddChar (ZMod 2) ℚ) 1 := by
      simp [ψ]
      norm_num
    exact hne hval
  refine ⟨ψ, hprim, fun f ↦ ?_⟩
  have hps := poisson_summation_linearCode hprim (TauCeti.repetitionCode (ZMod 2) (Fin 3)) f
  have hcard : (linearCodeFinset (TauCeti.repetitionCode (ZMod 2) (Fin 3))).card = 2 := by
    rw [card_linearCodeFinset, TauCeti.finrank_repetitionCode]
    decide
  simpa [hcard] using hps

/-- Non-vacuity witness for Varshamov's linear GV bound on `TauCeti.hammingBallVolume`:
for `q = 2, n = 7, k = 4, d = 3`, `V_2(6, 1) = 7 < 8 = 2 ^ 3`, yielding a binary
`[7, 4, ≥ 3]₂` linear code. -/
theorem witness_varshamov_binary_seven_four :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 7),
      Module.finrank (ZMod 2) C = 4 ∧ 3 ≤ (C : Set (Fin 7 → ZMod 2)).hammingMinDist := by
  have hvg : TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 7) - 1) (3 - 2) <
      Fintype.card (ZMod 2) ^ (Fintype.card (Fin 7) - 4) := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  exact TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert
    (F := ZMod 2) (ι := Fin 7) (k := 4) (d := 3) (by decide) (by decide) (by decide) (Or.inr hvg)

end Witnesses

end InformationTheory.CodingBounds
