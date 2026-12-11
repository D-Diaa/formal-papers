module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import CslibFrontier.Foundations.Data.Hamming
public import CslibFrontier.Foundations.Data.BitString.Hamming
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Hamming fuzzy PSI via inner-product predicate encoding

Hamming fuzzy private set intersection (fuzzy PSI): a receiver holding points `Y j ∈ {0, 1}ⁿ`
learns which of them lie within Hamming distance `θ` of some sender point `X i ∈ {0, 1}ⁿ`.
Blass and Noubir (*Assumption-Free Fuzzy PSI via Predicate Encryption*, USENIX Security 2026,
IACR ePrint 2025/217) reduce the threshold test `hammingDist x y ≤ θ` to a single inner-product
zero test, which an inner-product predicate encryption (IPE) scheme in the sense of Katz, Sahai and
Waters [KatzSW2008] evaluates without revealing anything else. This module formalizes, under
standard Lean axioms:

1. **The univariate threshold polynomial.** `hammingThresholdPoly p θ = ∏_{j=0}^{θ} (X - j)` over
   `ZMod p`. For prime `p` and `n < p` it vanishes at `hammingDist x y` iff `hammingDist x y ≤ θ`
   (`eval_hammingThresholdPoly_eq_zero_iff`); the guard `n < p` is sharp: for `p ≤ n` a pair at
   distance exactly `p > θ` is a false positive (`hammingThresholdPoly_wraparound_false_positive`).
2. **Compact multilinear inner-product linearization.** With the `±1` encoding
   `x̂ᵢ = (-1)^{xᵢ}` one has `⟨x̂, ŷ⟩ = n - 2 · hammingDist x y`
   (`signEnc_dotProduct`), and expanding `P_θ((n - ⟨x̂, ŷ⟩) / 2)` with `x̂ᵢ² = 1` gives vectors
   `hammingIPEVecX θ x`, `hammingIPEVecY θ y` indexed by the subsets of size at most `θ + 1`
   (`MonomialIdx`) with `hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = P_θ(hammingDist x y)`
   (`dotProduct_hammingIPE_eq_eval`, `dotProduct_hammingIPE_eq_eval_signEnc`). Hence the inner
   product is zero iff `hammingDist x y ≤ θ`, for **all** `x, y`
   (`dotProduct_hammingIPE_eq_zero_iff`).
   The dimension is `∑_{j ≤ θ + 1} (n choose j)` (`card_monomialIdx_eq`), and the coefficient of
   a monomial depends only on its degree (`supersetCount_eq_choose`).
3. **Arbitrary-overlap fuzzy PSI in the ideal-IPE hybrid model.** The ideal predicate-only IPE
   oracle `idealIPE` reveals exactly `[v ⬝ᵥ w = 0]`. There are no separation, density or
   distributional assumptions on the sender and receiver sets.
   * (a) *Direct per-element protocol* (`directIPEPSI`, view `directView`): the receiver tests
     every sender ciphertext against each of its keys. It is exactly correct
     (`directIPEPSI_eq_fuzzyInter`), but its view leaks exactly the match multiplicity:
     it is the shuffle of a vector with `matchMultiplicity X Y θ j` ones
     (`directView_eq_shuffleSim`), every view reveals that count
     (`card_eq_matchMultiplicity_of_mem_support_directView`), and two sender sets with the same
     fuzzy intersection are distinguished with advantage `1` (`directView_leaks_matchMultiplicity`).
   * (b) *Aggregated protocol* (`hammingIPEPSI`): the predicate bits are XOR-masked by uniform
     sender randomness and combined by an ideal oblivious OR on the shares. The receiver view is
     *equal* to a simulation from the fuzzy intersection bit alone (`hammingIPEPSI_eq_aggSim`),
     the output is exactly the fuzzy intersection (`hammingIPEPSI_map_snd`), and the
     multiplicity is hidden (`hammingIPEPSI_eq_of_fuzzyBit_eq`).
4. **Non-vacuity.** `witness_bn26_n4_theta1_p11` instantiates `n = 4`, `θ = 1`, `p = 11`
   (dimension `1 + 4 + 6 = 11`) on the dense overlapping sender set `X = [0000, 0001, 0010]`,
   and checks the wrap-around false positive for `p = 3 ≤ n = 4`.

## Assumption boundary

"Assumption-free" refers only to the **inputs**: the encoding and the hybrid protocols work for
arbitrary, possibly heavily overlapping, `X, Y ⊆ {0, 1}ⁿ`. The encoding (items 1–2) is
unconditional exact algebra. The protocol statements (item 3) hold in the **ideal IPE hybrid
model**, where `idealIPE` is an ideal functionality. A concrete IPE instantiation (e.g. pairing
based [KatzSW2008] or lattice based) is only computationally secure under standard cryptographic
assumptions (bilinear-group or LWE-type), which are not formalized here.

## Main definitions

* `hammingThresholdPoly`, `MonomialIdx`, `signEnc`, `signMonomial`, `supersetCount`,
  `hammingIPECoeff`, `hammingIPEVecX`, `hammingIPEVecY`.
* `idealIPE`, `fuzzyBit`, `fuzzyInter`, `matchMultiplicity`, `ipeBit`.
* `directIPEPSI`, `directView`, `shuffleSim`; `obliviousOR`, `hammingIPEPSI`, `aggSim`.

## Main results

* `eval_hammingThresholdPoly_eq_zero_iff`, `hammingThresholdPoly_wraparound_false_positive`.
* `signEnc_dotProduct`, `dotProduct_hammingIPE_eq_eval`, `dotProduct_hammingIPE_eq_eval_signEnc`,
  `dotProduct_hammingIPE_eq_zero_iff`, `card_monomialIdx_eq`, `supersetCount_eq_choose`.
* `directIPEPSI_eq_fuzzyInter`, `directView_eq_shuffleSim`,
  `card_eq_matchMultiplicity_of_mem_support_directView`, `directView_leaks_matchMultiplicity`.
* `hammingIPEPSI_eq_aggSim`, `hammingIPEPSI_map_snd`, `hammingIPEPSI_receiver_private`,
  `hammingIPEPSI_eq_of_fuzzyBit_eq`.
* `witness_bn26_n4_theta1_p11`.

## Implementation notes

* The coefficient of the monomial `∏_{i ∈ S} x̂ᵢ ŷᵢ` is
  `(θ + 1)! · 2^{-(θ + 1)} · (-1)^{|S|} · #{T ⊇ S : |T| = θ + 1}`. It comes from
  `P_θ(d) = (θ + 1)! · (d choose (θ + 1))` and `(d choose (θ + 1)) = ∑_{|T| = θ + 1} ∏_{i ∈ T} tᵢ`
  with `tᵢ = (1 - x̂ᵢ ŷᵢ) / 2 = [xᵢ ≠ yᵢ]`.
* No hypothesis `θ ≤ n` is needed: for `θ ≥ n` every coefficient vanishes and every pair is close.
* Multi-point receiver sets are handled by running the single-point protocols per point with
  fresh randomness.

## References

* [E.-O. Blass, G. Noubir, *Assumption-Free Fuzzy PSI via Predicate Encryption*, USENIX Security
  2026, IACR ePrint 2025/217]
* [J. Katz, A. Sahai, B. Waters, *Predicate Encryption Supporting Disjunctions, Polynomial
  Equations, and Inner Products*][KatzSW2008]
* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRS2022]
-/

public section

open Finset Polynomial Cslib.Probability.PMF

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.HammingPredicatePSI

/-! ### 1. The univariate Hamming threshold polynomial -/

section ThresholdPoly

variable {p n : ℕ}

/-- The **Hamming threshold polynomial** `P_θ(z) = ∏_{j=0}^{θ} (z - j)` over `ZMod p`. -/
noncomputable def hammingThresholdPoly (p θ : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ range (θ + 1), (X - C (j : ZMod p))

/-- Evaluating the threshold polynomial: `P_θ(z) = ∏_{j < θ + 1} (z - j)`. -/
theorem eval_hammingThresholdPoly (θ : ℕ) (z : ZMod p) :
    (hammingThresholdPoly p θ).eval z = ∏ j ∈ range (θ + 1), (z - j) := by
  simp [hammingThresholdPoly, eval_prod]

/-- At a natural number `d`, `P_θ(d) = (θ + 1)! · (d choose (θ + 1))` (a descending factorial). -/
theorem eval_natCast_hammingThresholdPoly (θ d : ℕ) :
    (hammingThresholdPoly p θ).eval (d : ZMod p) =
      (((θ + 1).factorial * d.choose (θ + 1) : ℕ) : ZMod p) := by
  rw [eval_hammingThresholdPoly, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rcases le_or_gt (θ + 1) d with h | h
  · exact prod_congr rfl fun j hj ↦ by rw [Nat.cast_sub (by rw [mem_range] at hj; omega)]
  · rw [prod_eq_zero (mem_range.2 h) (sub_self _), prod_eq_zero (mem_range.2 h) (by simp)]

/-- Below the characteristic, the threshold polynomial vanishes at `d` exactly when `d ≤ θ`. -/
theorem eval_natCast_hammingThresholdPoly_eq_zero_iff [Fact p.Prime] {θ d : ℕ} (hd : d < p) :
    (hammingThresholdPoly p θ).eval (d : ZMod p) = 0 ↔ d ≤ θ := by
  rw [eval_hammingThresholdPoly, prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hd] at h
    have := Nat.mod_le j p
    rw [mem_range] at hj
    omega
  · exact fun h ↦ ⟨d, mem_range.2 (by omega), sub_self _⟩

/-- **Exact threshold test.** For prime `p > n`, `P_θ(hammingDist x y) = 0 ↔ hammingDist x y ≤ θ`
for all `x y : Fin n → Bool`. -/
theorem eval_hammingThresholdPoly_eq_zero_iff [Fact p.Prime] (hn : n < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) = 0 ↔ hammingDist x y ≤ θ :=
  eval_natCast_hammingThresholdPoly_eq_zero_iff
    (lt_of_le_of_lt (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)) hn)

/-- The threshold polynomial vanishes at the characteristic `p` itself. -/
theorem eval_natCast_self_hammingThresholdPoly (θ : ℕ) :
    (hammingThresholdPoly p θ).eval (p : ZMod p) = 0 := by
  rw [eval_hammingThresholdPoly]
  exact prod_eq_zero (mem_range.2 (Nat.succ_pos θ)) (by rw [ZMod.natCast_self]; simp)

/-- **The guard `n < p` is necessary.** If `p ≤ n` and `θ < p`, the points `0ⁿ` and `1ᵖ0ⁿ⁻ᵖ` are at
distance `p > θ`, yet `P_θ` evaluates to `0` there: a false positive by wrap-around mod `p`. -/
theorem hammingThresholdPoly_wraparound_false_positive {θ : ℕ} (hpn : p ≤ n) (hθ : θ < p) :
    ∃ x y : Fin n → Bool, hammingDist x y = p ∧ θ < hammingDist x y ∧
      (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) = 0 := by
  have hd : hammingDist (fun _ : Fin n ↦ false) (fun i ↦ decide ((i : ℕ) < p)) = p := by
    simp [hammingDist, Fin.card_filter_val_lt, min_eq_right hpn]
  refine ⟨_, _, hd, ?_, ?_⟩
  · rw [hd]
    exact hθ
  · rw [hd]
    exact eval_natCast_self_hammingThresholdPoly θ

end ThresholdPoly

/-! ### 2. Compact multilinear inner-product linearization -/

section Linearization

variable {p n : ℕ}

/-- Monomial indices: the subsets of `Fin n` with at most `k` elements. -/
abbrev MonomialIdx (n k : ℕ) : Type := {S : Finset (Fin n) // S.card ≤ k}

/-- The `±1` encoding `x̂ᵢ = (-1)^{xᵢ}` of a bit string in `ZMod p`. -/
def signEnc (p : ℕ) (x : Fin n → Bool) (i : Fin n) : ZMod p := if x i then -1 else 1

/-- The multilinear monomial `∏_{i ∈ S} x̂ᵢ`. -/
def signMonomial (p : ℕ) (x : Fin n → Bool) (S : Finset (Fin n)) : ZMod p :=
  ∏ i ∈ S, signEnc p x i

/-- The number of `k`-subsets of `Fin n` containing `S`. -/
def supersetCount (n k : ℕ) (S : Finset (Fin n)) : ℕ :=
  #{T ∈ powersetCard k univ | S ⊆ T}

/-- The coefficient `(θ + 1)! · 2^{-(θ + 1)} · (-1)^{|S|} · #{T ⊇ S : |T| = θ + 1}` of the
monomial `∏_{i ∈ S} x̂ᵢ ŷᵢ` in the multilinearization of `P_θ((n - ⟨x̂, ŷ⟩) / 2)`. -/
def hammingIPECoeff (p θ : ℕ) (S : Finset (Fin n)) : ZMod p :=
  ((θ + 1).factorial : ZMod p) * (2 : ZMod p)⁻¹ ^ (θ + 1) * (-1) ^ S.card *
    (supersetCount n (θ + 1) S : ZMod p)

/-- The sender-side (ciphertext attribute) vector: `S ↦ c_S · ∏_{i ∈ S} x̂ᵢ`. -/
def hammingIPEVecX {p : ℕ} (θ : ℕ) (x : Fin n → Bool) : MonomialIdx n (θ + 1) → ZMod p :=
  fun S ↦ hammingIPECoeff p θ S.1 * signMonomial p x S.1

/-- The receiver-side (key predicate) vector: `S ↦ ∏_{i ∈ S} ŷᵢ`. -/
def hammingIPEVecY {p : ℕ} (θ : ℕ) (y : Fin n → Bool) : MonomialIdx n (θ + 1) → ZMod p :=
  fun S ↦ signMonomial p y S.1

/-- The product of two `±1` encodings is `1 - 2 · [xᵢ ≠ yᵢ]`. -/
theorem signEnc_mul_signEnc (x y : Fin n → Bool) (i : Fin n) :
    signEnc p x i * signEnc p y i = 1 - 2 * (if x i ≠ y i then 1 else 0) := by
  unfold signEnc
  cases x i <;> cases y i <;> norm_num

/-- **The `±1` inner product** is `⟨x̂, ŷ⟩ = n - 2 · hammingDist x y`. -/
theorem signEnc_dotProduct (x y : Fin n → Bool) :
    signEnc p x ⬝ᵥ signEnc p y = n - 2 * (hammingDist x y : ZMod p) := by
  simp only [dotProduct, signEnc_mul_signEnc, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_boole]
  rfl

private theorem two_ne_zero_of_lt [Fact p.Prime] (h2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have : ((2 : ℕ) : ZMod p) ≠ ((0 : ℕ) : ZMod p) := by
    rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h2, Nat.zero_mod]
    omega
  simpa using this

/-- The Hamming distance recovered from the `±1` inner product: `d = (n - ⟨x̂, ŷ⟩) / 2`. -/
theorem hammingDist_eq_signEnc [Fact p.Prime] (h2 : 2 < p) (x y : Fin n → Bool) :
    (hammingDist x y : ZMod p) = ((n : ZMod p) - signEnc p x ⬝ᵥ signEnc p y) * 2⁻¹ := by
  rw [signEnc_dotProduct, sub_sub_cancel, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (two_ne_zero_of_lt h2), one_mul]

private theorem one_sub_signEnc_mul [Fact p.Prime] (h2 : 2 < p) (x y : Fin n → Bool)
    (i : Fin n) :
    (1 - signEnc p x i * signEnc p y i) * (2 : ZMod p)⁻¹ = if x i ≠ y i then 1 else 0 := by
  rw [signEnc_mul_signEnc]
  split_ifs
  · rw [mul_one, sub_sub_cancel, mul_inv_cancel₀ (two_ne_zero_of_lt h2)]
  · simp

private theorem sum_powerset_neg_one_pow (T : Finset (Fin n)) (s : Fin n → ZMod p) :
    ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, s i = ∏ i ∈ T, (1 - s i) := by
  rw [show ∏ i ∈ T, (1 - s i) = ∏ i ∈ T, (-s i + 1) from prod_congr rfl fun _ _ ↦ by ring,
    prod_add]
  exact sum_congr rfl fun S _ ↦ by rw [prod_neg, prod_const_one, mul_one]

private theorem sum_powersetCard_prod_indicator (x y : Fin n → Bool) (k : ℕ) :
    ∑ T ∈ powersetCard k univ, ∏ i ∈ T, (if x i ≠ y i then (1 : ZMod p) else 0) =
      ((hammingDist x y).choose k : ZMod p) := by
  simp_rw [prod_boole]
  rw [show ((hammingDist x y).choose k : ZMod p) =
      ((#{T ∈ powersetCard k (univ : Finset (Fin n)) | ∀ i ∈ T, x i ≠ y i} : ℕ) : ZMod p)
        from ?_]
  · rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun T _ ↦ by split_ifs <;> simp
  · rw [show {T ∈ powersetCard k (univ : Finset (Fin n)) | ∀ i ∈ T, x i ≠ y i} =
        powersetCard k (univ.filter fun i ↦ x i ≠ y i) from ?_, card_powersetCard]
    · rfl
    · ext T
      simp [mem_powersetCard, subset_iff, and_comm]

private theorem dotProduct_hammingIPE_eq_sum (θ : ℕ) (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1),
        hammingIPECoeff p θ S * ∏ i ∈ S, signEnc p x i * signEnc p y i := by
  rw [sum_subtype (p := fun S : Finset (Fin n) ↦ S.card ≤ θ + 1) _ (fun S ↦ by simp)]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [hammingIPEVecX, hammingIPEVecY, signMonomial, mul_assoc, ← prod_mul_distrib]

private theorem sum_hammingIPECoeff_eq (θ : ℕ) (s : Fin n → ZMod p) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1),
        hammingIPECoeff p θ S * ∏ i ∈ S, s i =
      ((θ + 1).factorial : ZMod p) * ∑ T ∈ powersetCard (θ + 1) univ,
        (2 : ZMod p)⁻¹ ^ (θ + 1) * ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, s i := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1))
    (s' := fun S ↦ (powersetCard (θ + 1) univ).filter (S ⊆ ·))]
  · refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_const, nsmul_eq_mul, hammingIPECoeff, supersetCount]
    ring
  · intro T S
    simp only [mem_powersetCard, mem_powerset, mem_filter, subset_univ, true_and, mem_univ]
    exact ⟨fun ⟨hT, hS⟩ ↦ ⟨⟨hT, hS⟩, hT ▸ card_le_card hS⟩, fun ⟨h, _⟩ ↦ h⟩

/-- **The inner product is the threshold polynomial.** For prime `p > 2`,
`hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = P_θ(hammingDist x y)` for all `x, y`. -/
theorem dotProduct_hammingIPE_eq_eval [Fact p.Prime] (h2 : 2 < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y =
      (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) := by
  have h3 : ∀ T ∈ powersetCard (θ + 1) univ,
      (2 : ZMod p)⁻¹ ^ (θ + 1) *
          ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, signEnc p x i * signEnc p y i =
        ∏ i ∈ T, (if x i ≠ y i then (1 : ZMod p) else 0) := by
    intro T hT
    rw [sum_powerset_neg_one_pow, ← (mem_powersetCard.1 hT).2, ← prod_const,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by rw [mul_comm]; exact one_sub_signEnc_mul h2 x y i
  rw [dotProduct_hammingIPE_eq_sum, sum_hammingIPECoeff_eq, sum_congr rfl h3,
    sum_powersetCard_prod_indicator, eval_natCast_hammingThresholdPoly, Nat.cast_mul]

/-- The inner product is `P_θ((n - ⟨x̂, ŷ⟩) / 2)`, the threshold polynomial composed with the
`±1` inner product. -/
theorem dotProduct_hammingIPE_eq_eval_signEnc [Fact p.Prime] (h2 : 2 < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y =
      (hammingThresholdPoly p θ).eval (((n : ZMod p) - signEnc p x ⬝ᵥ signEnc p y) * 2⁻¹) := by
  rw [dotProduct_hammingIPE_eq_eval h2, hammingDist_eq_signEnc h2]

/-- **Exact Hamming threshold predicate encoding.** For prime `p` with `2 < p` and `n < p`, and
all `x y : Fin n → Bool`, `hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = 0 ↔ hammingDist x y ≤ θ`. -/
theorem dotProduct_hammingIPE_eq_zero_iff [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y = 0 ↔ hammingDist x y ≤ θ := by
  rw [dotProduct_hammingIPE_eq_eval h2, eval_hammingThresholdPoly_eq_zero_iff hn]

/-- **Dimension of the encoding**: there are `∑_{j ≤ k} (n choose j)` monomial indices. -/
theorem card_monomialIdx_eq (n k : ℕ) :
    Fintype.card (MonomialIdx n k) = ∑ j ∈ range (k + 1), n.choose j := by
  rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    trans #(powersetCard j (univ : Finset (Fin n)))
    · congr 1
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    · rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hS ⊢
    omega

/-- **Closed form of the coefficients**: a set `S` with `|S| ≤ k` lies in
`(n - |S|) choose (k - |S|)` subsets of size `k`. Hence `hammingIPECoeff p θ S` depends only on
`|S|`. -/
theorem supersetCount_eq_choose {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) :
    supersetCount n k S = (n - S.card).choose (k - S.card) := by
  rw [supersetCount, show n - S.card = Sᶜ.card by rw [card_compl, Fintype.card_fin],
    ← card_powersetCard]
  refine card_nbij' (· \ S) (· ∪ S) (fun T hT ↦ ?_) (fun U hU ↦ ?_) (fun T hT ↦ ?_)
    (fun U hU ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun i hi ↦ mem_compl.2 (mem_sdiff.1 hi).2, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1]
  · simp only [mem_coe, mem_powersetCard] at hU
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_left.2 fun i hi hiS ↦ mem_compl.1 (hU.1 hi) hiS), hU.2]
    omega
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    exact sdiff_union_of_subset hT.2
  · simp only [mem_coe, mem_powersetCard] at hU
    exact union_sdiff_cancel_right (disjoint_left.2 fun i hi hiS ↦ mem_compl.1 (hU.1 hi) hiS)

end Linearization

/-! ### 3. Arbitrary-overlap Hamming fuzzy PSI in the ideal-IPE hybrid model -/

section IdealIPE

variable {p n m k : ℕ}

/-- The **ideal predicate-only inner-product predicate encryption** oracle: decrypting a ciphertext
for the attribute vector `v` with a key for the predicate vector `w` reveals exactly the bit
`[v ⬝ᵥ w = 0]`. -/
def idealIPE {ι F : Type*} [Fintype ι] [CommRing F] [DecidableEq F] (v w : ι → F) : Bool :=
  decide (v ⬝ᵥ w = 0)

/-- The ideal fuzzy match bit of a receiver point `y`: `[∃ i, hammingDist (X i) y ≤ θ]`. -/
def fuzzyBit (θ : ℕ) (X : Fin m → Fin n → Bool) (y : Fin n → Bool) : Bool :=
  decide (∃ i, hammingDist (X i) y ≤ θ)

/-- The ideal Hamming fuzzy intersection: receiver indices within distance `θ` of a sender
point. -/
def fuzzyInter (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (θ : ℕ) : Finset (Fin k) :=
  {j | ∃ i, hammingDist (X i) (Y j) ≤ θ}

/-- The match multiplicity of the receiver point `Y j`: the number of sender points within
distance `θ`. -/
def matchMultiplicity (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (θ : ℕ)
    (j : Fin k) : ℕ :=
  #{i | hammingDist (X i) (Y j) ≤ θ}

/-- The ideal IPE bit for a sender ciphertext on `x` and a receiver key on `y`. -/
def ipeBit (p θ : ℕ) (x y : Fin n → Bool) : Bool :=
  idealIPE (hammingIPEVecX (p := p) θ x) (hammingIPEVecY θ y)

/-- The ideal IPE bit is the Hamming threshold predicate. -/
theorem ipeBit_eq [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ) (x y : Fin n → Bool) :
    ipeBit p θ x y = decide (hammingDist x y ≤ θ) :=
  decide_eq_decide.2 (dotProduct_hammingIPE_eq_zero_iff h2 hn θ x y)

/-- **Direct per-element IPE fuzzy PSI**: the receiver decrypts every sender ciphertext with each
of its keys and outputs the indices with at least one successful decryption. -/
def directIPEPSI (p θ : ℕ) (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) :
    Finset (Fin k) :=
  {j | ∃ i, ipeBit p θ (X i) (Y j) = true}

/-- **Correctness for arbitrary sets**: zero false negatives and zero false positives, with no
assumption on `X` or `Y`. -/
theorem directIPEPSI_eq_fuzzyInter [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) :
    directIPEPSI p θ X Y = fuzzyInter X Y θ := by
  ext j
  simp [directIPEPSI, fuzzyInter, ipeBit_eq h2 hn]

/-- The receiver view of the direct protocol for one receiver point `y`: the sender's ciphertexts
are uniformly shuffled and the receiver sees all decryption bits. -/
noncomputable def directView (p θ : ℕ) (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    PMF (Fin m → Bool) :=
  (uniformOfFintype (Equiv.Perm (Fin m))).map fun σ i ↦ ipeBit p θ (X (σ i)) y

/-- The simulator from a match count `c`: a uniformly shuffled vector with `c` leading ones. -/
noncomputable def shuffleSim (m c : ℕ) : PMF (Fin m → Bool) :=
  (uniformOfFintype (Equiv.Perm (Fin m))).map fun σ i ↦ decide (((σ i : Fin m) : ℕ) < c)

/-- Two bit vectors with the same number of ones differ by a permutation. -/
theorem exists_perm_comp_eq {b b' : Fin m → Bool}
    (h : #{i | b i = true} = #{i | b' i = true}) :
    ∃ τ : Equiv.Perm (Fin m), ∀ i, b (τ i) = b' i := by
  have e₁ : {i // b' i = true} ≃ {i // b i = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  have e₂ : {i // ¬ b' i = true} ≃ {i // ¬ b i = true} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype,
        Fintype.card_subtype, h])
  refine ⟨e₁.subtypeCongr e₂, fun i ↦ ?_⟩
  by_cases hi : b' i = true
  · simpa [Equiv.subtypeCongr, hi] using (e₁ ⟨i, hi⟩).2
  · simpa [Equiv.subtypeCongr, hi] using (e₂ ⟨i, hi⟩).2

/-- Permuting coordinates preserves the number of ones. -/
theorem card_filter_comp_perm (b : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    #{i | b (σ i) = true} = #{i | b i = true} := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp σ (fun i ↦ if b i = true then 1 else 0)

private theorem card_ipeBit_eq [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (j : Fin k) :
    #{i | ipeBit p θ (X i) (Y j) = true} = matchMultiplicity X Y θ j := by
  simp [ipeBit_eq h2 hn, matchMultiplicity]

/-- **Exact leakage of the direct protocol.** Its receiver view is exactly the simulation from the
match multiplicity `matchMultiplicity X Y θ j`. -/
theorem directView_eq_shuffleSim [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (j : Fin k) :
    directView p θ X (Y j) = shuffleSim m (matchMultiplicity X Y θ j) := by
  set c := matchMultiplicity X Y θ j
  have hc : #{i : Fin m | decide ((i : ℕ) < c) = true} =
      #{i | ipeBit p θ (X i) (Y j) = true} := by
    rw [card_ipeBit_eq h2 hn]
    simp only [decide_eq_true_eq, Fin.card_filter_val_lt]
    exact min_eq_right ((card_le_univ _).trans_eq (Fintype.card_fin m))
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq hc
  have hfun : (fun (σ : Equiv.Perm (Fin m)) (i : Fin m) ↦ ipeBit p θ (X (σ i)) (Y j)) =
      fun σ ↦ (fun (σ' : Equiv.Perm (Fin m)) (i : Fin m) ↦ decide (((σ' i : Fin m) : ℕ) < c))
        (Equiv.mulLeft τ σ) := by
    funext σ i
    exact (hτ (σ i)).symm
  rw [directView, shuffleSim, hfun, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact uniformOfFintype_bind_equiv (Equiv.mulLeft τ)
    (PMF.pure ∘ fun (σ' : Equiv.Perm (Fin m)) (i : Fin m) ↦ decide (((σ' i : Fin m) : ℕ) < c))

/-- **The direct protocol reveals the multiplicity**: every view has exactly
`matchMultiplicity X Y θ j` ones. -/
theorem card_eq_matchMultiplicity_of_mem_support_directView [Fact p.Prime] (h2 : 2 < p)
    (hn : n < p) (θ : ℕ) (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (j : Fin k)
    {v : Fin m → Bool} (hv : v ∈ (directView p θ X (Y j)).support) :
    #{i | v i = true} = matchMultiplicity X Y θ j := by
  rw [directView, PMF.support_map] at hv
  obtain ⟨σ, -, rfl⟩ := hv
  exact (card_filter_comp_perm (fun i ↦ ipeBit p θ (X i) (Y j)) σ).trans
    (card_ipeBit_eq h2 hn θ X Y j)

/-- The ideal oblivious OR on XOR shares `(r, ρ)`: `⋁ᵢ (rᵢ ⊕ ρᵢ)`. -/
def obliviousOR (r ρ : Fin m → Bool) : Bool :=
  decide (∃ i, xor (r i) (ρ i) = true)

/-- **Aggregated IPE fuzzy PSI** for one receiver point `y`. The sender samples a uniform mask
`ρ`; the masked ideal IPE hands the receiver the share `rᵢ = ipeBit (X i) y ⊕ ρᵢ` of each
predicate bit, and the ideal oblivious OR on the shares `(r, ρ)` returns `⋁ᵢ (rᵢ ⊕ ρᵢ)`. The
result is the receiver view `(r, out)`. -/
noncomputable def hammingIPEPSI (p θ : ℕ) (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    PMF ((Fin m → Bool) × Bool) :=
  (uniformOfFintype (Fin m → Bool)).map fun ρ ↦
    ((fun i ↦ xor (ipeBit p θ (X i) y) (ρ i)),
      obliviousOR (fun i ↦ xor (ipeBit p θ (X i) y) (ρ i)) ρ)

/-- The aggregated simulator: a uniform share vector together with the ideal output bit. -/
noncomputable def aggSim (m : ℕ) (out : Bool) : PMF ((Fin m → Bool) × Bool) :=
  (uniformOfFintype (Fin m → Bool)).map fun r ↦ (r, out)

/-- XOR with a fixed bit vector, as a permutation of bit vectors. -/
def xorPerm (b : Fin m → Bool) : Equiv.Perm (Fin m → Bool) where
  toFun ρ i := xor (b i) (ρ i)
  invFun ρ i := xor (b i) (ρ i)
  left_inv ρ := funext fun i ↦ by dsimp only; cases b i <;> cases ρ i <;> rfl
  right_inv ρ := funext fun i ↦ by dsimp only; cases b i <;> cases ρ i <;> rfl

/-- **Perfect simulation of the aggregated protocol from the fuzzy bit alone.** -/
theorem hammingIPEPSI_eq_aggSim [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    hammingIPEPSI p θ X y = aggSim m (fuzzyBit θ X y) := by
  set b : Fin m → Bool := fun i ↦ ipeBit p θ (X i) y
  have hfun : (fun ρ : Fin m → Bool ↦ ((fun i ↦ xor (b i) (ρ i)),
      obliviousOR (fun i ↦ xor (b i) (ρ i)) ρ)) =
      fun ρ ↦ (fun r : Fin m → Bool ↦ (r, fuzzyBit θ X y)) (xorPerm b ρ) := by
    funext ρ
    refine Prod.ext rfl ?_
    simp only [obliviousOR, fuzzyBit, b, ipeBit_eq h2 hn, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false, decide_eq_true_eq]
  rw [hammingIPEPSI, aggSim, hfun, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact uniformOfFintype_bind_equiv (xorPerm b)
    (PMF.pure ∘ fun r : Fin m → Bool ↦ (r, fuzzyBit θ X y))

/-- **Correctness of the aggregated protocol for arbitrary sets**: the output bit for `Y j` is
`[j ∈ fuzzyInter X Y θ]` with probability one. -/
theorem hammingIPEPSI_map_snd [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (j : Fin k) :
    (hammingIPEPSI p θ X (Y j)).map Prod.snd = PMF.pure (decide (j ∈ fuzzyInter X Y θ)) := by
  rw [hammingIPEPSI_eq_aggSim h2 hn, aggSim, PMF.map_comp]
  have : (Prod.snd ∘ fun r : Fin m → Bool ↦ (r, fuzzyBit θ X (Y j))) =
      Function.const _ (decide (j ∈ fuzzyInter X Y θ)) := by
    funext r
    simp [fuzzyBit, fuzzyInter]
  rw [this, PMF.map_const]

/-- **Receiver-view privacy of the aggregated protocol**: statistical distance `0` from the
simulator that sees only the ideal output bit. -/
theorem hammingIPEPSI_receiver_private [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    dist (hammingIPEPSI p θ X y) (aggSim m (fuzzyBit θ X y)) = 0 := by
  rw [hammingIPEPSI_eq_aggSim h2 hn, dist_self]

/-- **The aggregated protocol hides the multiplicity**: sender sets with the same fuzzy bit give
identical receiver views. -/
theorem hammingIPEPSI_eq_of_fuzzyBit_eq [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    {X X' : Fin m → Fin n → Bool} {y : Fin n → Bool} (h : fuzzyBit θ X y = fuzzyBit θ X' y) :
    hammingIPEPSI p θ X y = hammingIPEPSI p θ X' y := by
  rw [hammingIPEPSI_eq_aggSim h2 hn, hammingIPEPSI_eq_aggSim h2 hn, h]

/-- **Multiplicity leakage of the direct protocol (concrete).** For `n = 4`, `θ = 1`, `p = 11`
and the receiver point `0011`, the sender sets `[0000, 0001, 0010]` and `[0001, 1111, 1110]` have
the same fuzzy intersection but multiplicities `2` and `1`; the direct views are at statistical
distance `1` (no simulator from the ideal output has error below `1 / 2`), while the aggregated
views coincide. -/
theorem directView_leaks_matchMultiplicity :
    fuzzyInter ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]] ![![false, false, true, true]] 1 =
      fuzzyInter ![![false, false, false, true], ![true, true, true, true],
        ![true, true, true, false]] ![![false, false, true, true]] 1 ∧
    matchMultiplicity ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]] ![![false, false, true, true]] 1 0 = 2 ∧
    matchMultiplicity ![![false, false, false, true], ![true, true, true, true],
        ![true, true, true, false]] ![![false, false, true, true]] 1 0 = 1 ∧
    dist (directView 11 1 ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]] ![false, false, true, true])
      (directView 11 1 ![![false, false, false, true], ![true, true, true, true],
        ![true, true, true, false]] ![false, false, true, true]) = 1 ∧
    (∀ (sim : PMF (Fin 3 → Bool)) (ε : ℝ),
      dist (directView 11 1 ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]] ![false, false, true, true]) sim ≤ ε →
      dist (directView 11 1 ![![false, false, false, true], ![true, true, true, true],
        ![true, true, true, false]] ![false, false, true, true]) sim ≤ ε → 1 / 2 ≤ ε) ∧
    hammingIPEPSI 11 1 ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]] ![false, false, true, true] =
      hammingIPEPSI 11 1 ![![false, false, false, true], ![true, true, true, true],
        ![true, true, true, false]] ![false, false, true, true] := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  set X₁ : Fin 3 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, false, true],
    ![false, false, true, false]]
  set X₂ : Fin 3 → Fin 4 → Bool := ![![false, false, false, true], ![true, true, true, true],
    ![true, true, true, false]]
  set Y : Fin 1 → Fin 4 → Bool := ![![false, false, true, true]]
  have h1 : matchMultiplicity X₁ Y 1 0 = 2 := by decide
  have h2 : matchMultiplicity X₂ Y 1 0 = 1 := by decide
  have hp := fun v hv ↦ (card_eq_matchMultiplicity_of_mem_support_directView (p := 11)
    (by norm_num) (by norm_num) 1 X₁ Y 0 (v := v) hv).trans h1
  have hq := fun v hv ↦ (card_eq_matchMultiplicity_of_mem_support_directView (p := 11)
    (by norm_num) (by norm_num) 1 X₂ Y 0 (v := v) hv).trans h2
  have hdist : dist (directView 11 1 X₁ (Y 0)) (directView 11 1 X₂ (Y 0)) = 1 :=
    dist_eq_one_of_disjoint_support (Set.disjoint_left.2 fun v hv hv' ↦
      absurd ((hp v hv).symm.trans (hq v hv')) (by decide))
  refine ⟨by decide, h1, h2, hdist, fun sim ε hs1 hs2 ↦ ?_,
    hammingIPEPSI_eq_of_fuzzyBit_eq (by norm_num) (by norm_num) 1 (by decide)⟩
  have := (dist_triangle_right (directView 11 1 X₁ (Y 0)) (directView 11 1 X₂ (Y 0)) sim).trans
    (add_le_add hs1 hs2)
  linarith

end IdealIPE

/-! ### 4. Concrete non-vacuity witness -/

/-- **Non-vacuity witness** for `n = 4`, `θ = 1`, `p = 11`. The encoding has dimension
`1 + 4 + 6 = 11`; against `0000` the inner product vanishes at distances `0, 1` and not at
`2, 3, 4`. On the dense overlapping sender set `X = [0000, 0001, 0010]` (balls of radius `1`
pairwise intersect) and receiver set `Y = [0011, 1100, 0000]`, both protocols output the fuzzy
intersection `{0, 2}` while the multiplicities are `[2, 0, 3]`. For `p = 3 ≤ n = 4` the pair
`0000, 1110` at distance `3 > 1` is a wrap-around false positive of `P_1`. -/
theorem witness_bn26_n4_theta1_p11 :
    Fintype.card (MonomialIdx 4 2) = 11 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, false] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, true] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, true, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![true, true, true, true] ≠ 0 ∧
    (∀ i i' : Fin 3, hammingDist (![![false, false, false, false], ![false, false, false, true],
      ![false, false, true, false]] i) (![![false, false, false, false],
        ![false, false, false, true], ![false, false, true, false]] i') ≤ 2 * 1) ∧
    directIPEPSI 11 1 ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]]
      ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]] =
      {0, 2} ∧
    fuzzyInter ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]]
      ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]
      1 = {0, 2} ∧
    matchMultiplicity ![![false, false, false, false], ![false, false, false, true],
        ![false, false, true, false]]
      ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]
      1 = ![2, 0, 3] ∧
    (∀ j : Fin 3, (hammingIPEPSI 11 1 ![![false, false, false, false],
        ![false, false, false, true], ![false, false, true, false]]
      (![![false, false, true, true], ![true, true, false, false],
        ![false, false, false, false]] j)).map Prod.snd =
        PMF.pure (decide (j ∈ ({0, 2} : Finset (Fin 3))))) ∧
    hammingDist ![false, false, false, false] ![true, true, true, false] = 3 ∧
    1 < hammingDist ![false, false, false, false] ![true, true, true, false] ∧
    (hammingThresholdPoly 3 1).eval
      (hammingDist ![false, false, false, false] ![true, true, true, false] : ZMod 3) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hiff := fun y ↦ dotProduct_hammingIPE_eq_zero_iff (p := 11) (by norm_num) (by norm_num) 1
    ![false, false, false, false] y
  have hfi : fuzzyInter ![![false, false, false, false], ![false, false, false, true],
      ![false, false, true, false]]
      ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]
      1 = {0, 2} := by decide
  have hd : hammingDist ![false, false, false, false] ![true, true, true, false] = 3 := by decide
  refine ⟨by rw [card_monomialIdx_eq]; decide, (hiff _).2 (by decide), (hiff _).2 (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide), fun h ↦ absurd ((hiff _).1 h) (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide), by decide,
    (directIPEPSI_eq_fuzzyInter (by norm_num) (by norm_num) 1 _ _).trans hfi, hfi, by decide,
    fun j ↦ hfi ▸ hammingIPEPSI_map_snd (by norm_num) (by norm_num) 1 _ _ j, hd,
    by rw [hd]; norm_num, by rw [hd]; exact eval_natCast_self_hammingThresholdPoly 1⟩

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.HammingPredicatePSI
