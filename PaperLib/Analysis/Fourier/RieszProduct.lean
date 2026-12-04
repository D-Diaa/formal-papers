module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Lacunary Riesz Products on the Additive Circle

Classical theory of lacunary Riesz products on `AddCircle (1 : ℝ)` (F. Riesz, 1918): dissociated
frequency sequences and signed-sum uniqueness, partial Riesz product densities and exact Fourier
expansions, weak* convergence to a unique limiting probability measure, mutual singularity with
respect to Lebesgue measure via dyadic $L^2$ bounds and the first Borel–Cantelli lemma, convolution
factorization and atomlessness for alternating odd/even subsequences, and measurable transport to
`Set.Ioo (0 : ℝ) 1`.

## Main declarations

* `AddCircle.IsDissociatedFreq`, `AddCircle.IsDissociatedFreq.signedSum_injective`,
  `AddCircle.IsDissociatedFreq.two_mul_ne_signedSum`,
  `AddCircle.IsDissociatedFreq.even_odd_signedSum_disjoint`,
  `AddCircle.isDissociatedFreq_five_pow`, `AddCircle.not_isDissociatedFreq_two_pow`: dissociated
  frequency sequences, signed-sum uniqueness/disjointness, and concrete witnesses.
* `AddCircle.rieszPartial`, `AddCircle.rieszPartial_coe`,
  `AddCircle.integral_rieszPartial_mul_fourier`, `AddCircle.integral_rieszPartial_eq_one`,
  `AddCircle.rieszPartialProb`: partial Riesz products, exact Fourier coefficients, and partial
  probability measures.
* `MeasureTheory.Measure.ext_of_fourierCoeff_eq`: uniqueness of finite Borel measures on
  `AddCircle T` from their Fourier coefficients.
* `AddCircle.rieszMeasure`, `AddCircle.tendsto_rieszPartialProb`,
  `AddCircle.integral_fourier_rieszMeasure`, `AddCircle.tendsto_rieszPartialProb_prod`: weak* limit
  Riesz probability measure, Fourier coefficients, and product weak* convergence.
* `AddCircle.rieszCarrierSet`, `AddCircle.rieszMeasure_rieszCarrierSet`,
  `AddCircle.volume_rieszCarrierSet`, `AddCircle.mutuallySingular_rieszMeasure_volume`: Borel
  carrier set and mutual singularity `⟂ₘ volume`.
* `AddCircle.map_add_prod_rieszMeasure_even_odd_eq_volume`,
  `AddCircle.nullSingletonClass_rieszMeasure_even`,
  `AddCircle.nullSingletonClass_rieszMeasure_odd`: convolution identity with `volume` and
  atomlessness for odd/even subsequences.
* `AddCircle.coeIooAddCircle`, `AddCircle.rieszMeasureIoo`,
  `AddCircle.isProbabilityMeasure_rieszMeasureIoo`, `AddCircle.nullSingletonClass_rieszMeasureIoo`,
  `AddCircle.mutuallySingular_rieszMeasureIoo_volume`, `AddCircle.exists_rieszCarrierSets_Ioo`:
  measurable transport to `Set.Ioo (0 : ℝ) 1` and Lebesgue-null carrier sets.
-/

public section

open MeasureTheory
open scoped MeasureTheory ENNReal NNReal Topology ComplexConjugate

namespace AddCircle

/-! ### Section 1: Dissociated Frequency Sequences and Signed-Sum Uniqueness -/

/-- A frequency sequence `N : ℕ → ℕ` is *dissociated* (lacunary with gap factor `4`) if every
term strictly exceeds four times the sum of all preceding terms. -/
@[expose] def IsDissociatedFreq (N : ℕ → ℕ) : Prop :=
  ∀ k, 4 * (∑ j ∈ Finset.range k, N j) < N k

theorem isDissociatedFreq_iff {N : ℕ → ℕ} :
    IsDissociatedFreq N ↔ ∀ k, 4 * (∑ j ∈ Finset.range k, N j) < N k := Iff.rfl

/-- Every term of a dissociated frequency sequence is strictly positive. -/
theorem IsDissociatedFreq.pos {N : ℕ → ℕ} (hN : IsDissociatedFreq N) (k : ℕ) : 0 < N k :=
  Nat.zero_lt_of_lt (hN k)

/-- Every dissociated frequency sequence is strictly increasing. -/
theorem IsDissociatedFreq.strictMono {N : ℕ → ℕ} (hN : IsDissociatedFreq N) : StrictMono N := by
  intro i k hik
  have hle : N i ≤ ∑ j ∈ Finset.range k, N j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hik)
  have hk := hN k
  omega

/-- Any strictly increasing subsequence of a dissociated frequency sequence is dissociated. -/
theorem IsDissociatedFreq.subseq {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {f : ℕ → ℕ} (hf : StrictMono f) : IsDissociatedFreq (N ∘ f) := by
  intro k
  have hsub : (Finset.range k).image f ⊆ Finset.range (f k) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (hf (Finset.mem_range.mp hj))
  have hsum : ∑ j ∈ Finset.range k, N (f j) ≤ ∑ m ∈ Finset.range (f k), N m := by
    rw [← Finset.sum_image (fun a _ b _ hab ↦ hf.injective hab)]
    exact Finset.sum_le_sum_of_subset hsub
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 hsum) (hN (f k))

/-- The even-indexed subsequence `j ↦ N (2 * j)` of a dissociated sequence is dissociated. -/
theorem IsDissociatedFreq.even_subseq {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    IsDissociatedFreq (fun j ↦ N (2 * j)) :=
  hN.subseq (fun _ _ h ↦ by omega)

/-- The odd-indexed subsequence `j ↦ N (2 * j + 1)` of a dissociated sequence is dissociated. -/
theorem IsDissociatedFreq.odd_subseq {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    IsDissociatedFreq (fun j ↦ N (2 * j + 1)) :=
  hN.subseq (fun _ _ h ↦ by omega)

/-- Positive witness: `k ↦ 5 ^ k` is a dissociated frequency sequence. -/
theorem isDissociatedFreq_five_pow : IsDissociatedFreq (fun k ↦ 5 ^ k) := by
  intro k; dsimp only
  suffices h : 4 * (∑ j ∈ Finset.range k, 5 ^ j) + 1 = 5 ^ k by omega
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; omega

/-- Negative witness: `k ↦ 2 ^ k` is not a dissociated frequency sequence. -/
theorem not_isDissociatedFreq_two_pow : ¬ IsDissociatedFreq (fun k ↦ 2 ^ k) := fun h ↦ by
  have h1 := h 1; simp at h1

private lemma abs_signedSum_le {N : ℕ → ℕ} {r : ℕ} {c : ℤ} {ε : ℕ → ℤ}
    (hε : ∀ j < r, |ε j| ≤ c) :
    |∑ j ∈ Finset.range r, ε j * (N j : ℤ)| ≤ c * ∑ j ∈ Finset.range r, (N j : ℤ) := by
  calc |∑ j ∈ Finset.range r, ε j * (N j : ℤ)|
      ≤ ∑ j ∈ Finset.range r, |ε j * (N j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range r, c * (N j : ℤ) := Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hε j (Finset.mem_range.mp hj)) (Int.natCast_nonneg _)
    _ = c * ∑ j ∈ Finset.range r, (N j : ℤ) := (Finset.mul_sum _ _ _).symm

/-- Uniqueness of signed `{-1, 0, 1}` frequency sums for a dissociated sequence. -/
theorem IsDissociatedFreq.signedSum_injective {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {r : ℕ} {ε ε' : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1) (hε' : ∀ j < r, |ε' j| ≤ 1)
    (hsum : ∑ j ∈ Finset.range r, ε j * (N j : ℤ) = ∑ j ∈ Finset.range r, ε' j * (N j : ℤ)) :
    ∀ j < r, ε j = ε' j := by
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have htop : ε r = ε' r := by
      by_contra hne
      have hdiff : (ε r - ε' r) * (N r : ℤ) = ∑ j ∈ Finset.range r, (ε' j - ε j) * (N j : ℤ) := by
        rw [Finset.sum_congr rfl (fun j _ ↦ sub_mul (ε' j) (ε j) (N j : ℤ)),
          Finset.sum_sub_distrib]
        linarith
      have hge : (N r : ℤ) ≤ |(ε r - ε' r) * (N r : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        nlinarith [Int.one_le_abs (sub_ne_zero.mpr hne), Int.natCast_nonneg (N r)]
      have hle := abs_signedSum_le (N := N) (r := r) (c := 2) (ε := fun j ↦ ε' j - ε j)
        fun j hj ↦ (abs_sub _ _).trans
          (by linarith [hε j (Nat.lt_succ_of_lt hj), hε' j (Nat.lt_succ_of_lt hj)])
      have hNr : 4 * (∑ j ∈ Finset.range r, (N j : ℤ)) < (N r : ℤ) := by exact_mod_cast hN r
      have hS : (0 : ℤ) ≤ ∑ j ∈ Finset.range r, (N j : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      rw [hdiff] at hge; linarith
    have hlt := ih (fun j hj ↦ hε j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hε' j (Nat.lt_succ_of_lt hj)) (by rw [htop] at hsum; linarith)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact hlt j hj'
    · exact htop

/-- No signed `{-1, 0, 1}` sum of frequencies from a dissociated sequence has absolute value
equal to `2 * N p`. -/
theorem IsDissociatedFreq.abs_signedSum_ne_two_mul {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {r : ℕ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1) (p : ℕ) :
    |∑ j ∈ Finset.range r, ε j * (N j : ℤ)| ≠ 2 * (N p : ℤ) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    have hp : (0 : ℤ) < N p := by exact_mod_cast hN.pos p
    linarith
  | succ r ih =>
    by_cases hrp : r ≤ p
    · have hle : |∑ j ∈ Finset.range (r + 1), ε j * (N j : ℤ)| ≤
          ∑ j ∈ Finset.range (p + 1), (N j : ℤ) :=
        ((abs_signedSum_le hε).trans_eq (one_mul _)).trans <|
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hrp))
            (fun _ _ _ ↦ Int.natCast_nonneg _)
      have hsp : ∑ j ∈ Finset.range (p + 1), (N j : ℤ) =
          ∑ j ∈ Finset.range p, (N j : ℤ) + (N p : ℤ) := Finset.sum_range_succ _ p
      have hNp : 4 * (∑ j ∈ Finset.range p, (N j : ℤ)) < (N p : ℤ) := by exact_mod_cast hN p
      have hS : (0 : ℤ) ≤ ∑ j ∈ Finset.range p, (N j : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      linarith
    · push Not at hrp
      by_cases hεr : ε r = 0
      · rw [Finset.sum_range_succ, hεr, zero_mul, add_zero]
        exact ih (fun j hj ↦ hε j (Nat.lt_succ_of_lt hj))
      · have habs_εr : |ε r| = 1 :=
          le_antisymm (hε r (Nat.lt_succ_self r)) (Int.one_le_abs hεr)
        have htail : |∑ j ∈ Finset.range r, ε j * (N j : ℤ)| ≤ ∑ j ∈ Finset.range r, (N j : ℤ) :=
          (abs_signedSum_le (fun j hj ↦ hε j (Nat.lt_succ_of_lt hj))).trans_eq (one_mul _)
        have hge : (N r : ℤ) - ∑ j ∈ Finset.range r, (N j : ℤ) ≤
            |∑ j ∈ Finset.range (r + 1), ε j * (N j : ℤ)| := by
          rw [Finset.sum_range_succ, add_comm]
          have htri := abs_sub_abs_le_abs_add (ε r * (N r : ℤ))
            (∑ j ∈ Finset.range r, ε j * (N j : ℤ))
          rw [abs_mul, habs_εr, one_mul, abs_of_nonneg (Int.natCast_nonneg _)] at htri
          linarith
        have hNr : 4 * (∑ j ∈ Finset.range r, (N j : ℤ)) < (N r : ℤ) := by exact_mod_cast hN r
        have hNp_le : (N p : ℤ) ≤ ∑ j ∈ Finset.range r, (N j : ℤ) :=
          Finset.single_le_sum (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_range.mpr hrp)
        have hNp_pos : (0 : ℤ) < N p := by exact_mod_cast hN.pos p
        linarith

/-- No signed `{-1, 0, 1}` sum of frequencies from a dissociated sequence equals `2 * N p`. -/
theorem IsDissociatedFreq.two_mul_ne_signedSum {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {r : ℕ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1) (p : ℕ) :
    ∑ j ∈ Finset.range r, ε j * (N j : ℤ) ≠ 2 * (N p : ℤ) := fun h ↦
  hN.abs_signedSum_ne_two_mul hε p (by rw [h, abs_of_nonneg (by positivity)])

/-- No signed `{-1, 0, 1}` sum of frequencies from a dissociated sequence equals `-(2 * N p)`. -/
theorem IsDissociatedFreq.neg_two_mul_ne_signedSum {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {r : ℕ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1) (p : ℕ) :
    ∑ j ∈ Finset.range r, ε j * (N j : ℤ) ≠ -(2 * (N p : ℤ)) := fun h ↦
  hN.abs_signedSum_ne_two_mul hε p (by rw [h, abs_neg, abs_of_nonneg (by positivity)])

private lemma sum_parity_embed {N : ℕ → ℕ} {r R b : ℕ} (hb : b < 2) (hR : 2 * r + b ≤ R)
    (ε : ℕ → ℤ) :
    ∑ k ∈ Finset.range R, (if k % 2 = b ∧ k / 2 < r then ε (k / 2) else 0) * (N k : ℤ) =
      ∑ j ∈ Finset.range r, ε j * (N (2 * j + b) : ℤ) := by
  have himg : (Finset.range r).image (fun j ↦ 2 * j + b) ⊆ Finset.range R := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  have hsub : ∑ k ∈ Finset.range R,
        (if k % 2 = b ∧ k / 2 < r then ε (k / 2) else 0) * (N k : ℤ) =
      ∑ k ∈ (Finset.range r).image (fun j ↦ 2 * j + b),
        (if k % 2 = b ∧ k / 2 < r then ε (k / 2) else 0) * (N k : ℤ) := by
    symm
    refine Finset.sum_subset himg fun k _ hk ↦ ?_
    have hnot : ¬ (k % 2 = b ∧ k / 2 < r) := fun ⟨hmod, hlt⟩ ↦
      hk (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by omega⟩)
    simp [hnot]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have hdiv : (2 * j + b) / 2 = j := by omega
  have hmod : (2 * j + b) % 2 = b := by omega
  simp [hdiv, hmod, hj']

/-- Disjointness of nonzero signed frequency sums for the even-indexed and odd-indexed
subsequences of a dissociated sequence. -/
theorem IsDissociatedFreq.even_odd_signedSum_disjoint {N : ℕ → ℕ} (hN : IsDissociatedFreq N)
    {r₁ r₂ : ℕ} {ε₁ ε₂ : ℕ → ℤ} (hε₁ : ∀ j < r₁, |ε₁ j| ≤ 1) (hε₂ : ∀ j < r₂, |ε₂ j| ≤ 1)
    (hsum : ∑ j ∈ Finset.range r₁, ε₁ j * (N (2 * j) : ℤ) =
      ∑ j ∈ Finset.range r₂, ε₂ j * (N (2 * j + 1) : ℤ)) :
    ∑ j ∈ Finset.range r₁, ε₁ j * (N (2 * j) : ℤ) = 0 ∧
    ∑ j ∈ Finset.range r₂, ε₂ j * (N (2 * j + 1) : ℤ) = 0 := by
  let R := max (2 * r₁) (2 * r₂ + 1)
  let δ₁ : ℕ → ℤ := fun k ↦ if k % 2 = 0 ∧ k / 2 < r₁ then ε₁ (k / 2) else 0
  let δ₂ : ℕ → ℤ := fun k ↦ if k % 2 = 1 ∧ k / 2 < r₂ then ε₂ (k / 2) else 0
  have hδ₁ : ∀ k < R, |δ₁ k| ≤ 1 := fun k _ ↦ by
    dsimp only [δ₁]; split_ifs with h; exacts [hε₁ _ h.2, by simp]
  have hδ₂ : ∀ k < R, |δ₂ k| ≤ 1 := fun k _ ↦ by
    dsimp only [δ₂]; split_ifs with h; exacts [hε₂ _ h.2, by simp]
  have hsum₁ : ∑ k ∈ Finset.range R, δ₁ k * (N k : ℤ) =
      ∑ j ∈ Finset.range r₁, ε₁ j * (N (2 * j) : ℤ) := by
    simpa [δ₁] using sum_parity_embed (N := N) (b := 0) (by omega) (by omega) ε₁
  have hsum₂ : ∑ k ∈ Finset.range R, δ₂ k * (N k : ℤ) =
      ∑ j ∈ Finset.range r₂, ε₂ j * (N (2 * j + 1) : ℤ) :=
    sum_parity_embed (N := N) (b := 1) (by omega) (le_max_right _ _) ε₂
  have heq := hN.signedSum_injective hδ₁ hδ₂ (hsum₁.trans (hsum.trans hsum₂.symm))
  have hz₁ : ∑ j ∈ Finset.range r₁, ε₁ j * (N (2 * j) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have h0 := heq (2 * j) (lt_of_lt_of_le (by omega) (le_max_left _ _))
    have hdiv : (2 * j) / 2 = j := by omega
    have hmod : (2 * j) % 2 = 0 := by omega
    simp only [δ₁, δ₂, hdiv, hmod, hj', and_self, ite_true, show ¬ (0 = 1 ∧ j < r₂) by omega,
      ite_false] at h0
    rw [h0, zero_mul]
  exact ⟨hz₁, hsum.symm.trans hz₁⟩

/-! ### Section 2: Partial Riesz Products and Fourier Expansion -/

/-- The `r`-th partial Riesz product for amplitude `a : ℝ` and frequency sequence `M : ℕ → ℕ`. -/
@[expose] noncomputable def rieszPartial (a : ℝ) (M : ℕ → ℕ) (r : ℕ)
    (t : AddCircle (1 : ℝ)) : ℝ :=
  ∏ j ∈ Finset.range r, (1 + a * (fourier (M j : ℤ) t).re)

theorem rieszPartial_def (a : ℝ) (M : ℕ → ℕ) (r : ℕ) (t : AddCircle (1 : ℝ)) :
    rieszPartial a M r t = ∏ j ∈ Finset.range r, (1 + a * (fourier (M j : ℤ) t).re) := rfl

@[simp, grind =]
theorem rieszPartial_zero (a : ℝ) (M : ℕ → ℕ) (t : AddCircle (1 : ℝ)) :
    rieszPartial a M 0 t = 1 := by simp [rieszPartial]

@[simp, grind =]
theorem rieszPartial_succ (a : ℝ) (M : ℕ → ℕ) (r : ℕ) (t : AddCircle (1 : ℝ)) :
    rieszPartial a M (r + 1) t = rieszPartial a M r t * (1 + a * (fourier (M r : ℤ) t).re) := by
  simp [rieszPartial, Finset.prod_range_succ]

/-- Every partial Riesz product is continuous on `AddCircle (1 : ℝ)`. -/
theorem continuous_rieszPartial (a : ℝ) (M : ℕ → ℕ) (r : ℕ) : Continuous (rieszPartial a M r) :=
  continuous_finsetProd _ fun j _ ↦
    continuous_const.add
      (continuous_const.mul (Complex.continuous_re.comp (fourier (M j : ℤ)).continuous))

/-- For `|a| < 1`, every partial Riesz product is strictly positive everywhere. -/
theorem rieszPartial_pos {a : ℝ} (ha : |a| < 1) (M : ℕ → ℕ) (r : ℕ)
    (t : AddCircle (1 : ℝ)) : 0 < rieszPartial a M r t := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have hre : |(fourier (M j : ℤ) t).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  have hmul : |a * (fourier (M j : ℤ) t).re| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hre (abs_nonneg a) |>.trans_eq (mul_one _)) ha
  linarith [(abs_lt.mp hmul).1]

/-- Real lift of a partial Riesz product to `ℝ` as a product of cosine factors. -/
theorem rieszPartial_coe (a : ℝ) (M : ℕ → ℕ) (r : ℕ) (x : ℝ) :
    rieszPartial a M r (x : AddCircle (1 : ℝ)) =
      ∏ j ∈ Finset.range r, (1 + a * Real.cos (2 * Real.pi * (M j : ℝ) * x)) := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((M j : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * Real.pi * (M j : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma integrable_of_continuous {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (AddCircle T)} [IsFiniteMeasure μ] {f : AddCircle T → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma re_fourier_eq_add_neg (n : ℤ) (t : AddCircle (1 : ℝ)) :
    ((fourier n t).re : ℂ) = (fourier n t + fourier (-n) t) / 2 := by
  rw [fourier_neg, Complex.add_conj]; push_cast; ring

private lemma fourier_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (t : AddCircle (1 : ℝ)) : ∏ i ∈ s, fourier (f i) t = fourier (∑ i ∈ s, f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, fourier_add, ih]

private lemma rieszPartial_complex_expansion (a : ℝ) (M : ℕ → ℕ) (r : ℕ)
    (t : AddCircle (1 : ℝ)) :
    (rieszPartial a M r t : ℂ) =
      ∑ ε ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ)),
        (a / 2 : ℂ) ^ (∑ j : Fin r, (ε j).natAbs) *
          fourier (∑ j : Fin r, ε j * (M j : ℤ)) t := by
  rw [rieszPartial, Complex.ofReal_prod, ← Fin.prod_univ_eq_prod_range]
  have hfactor : ∀ j : Fin r,
      ((1 + a * (fourier (M j : ℤ) t).re : ℝ) : ℂ) =
        ∑ e ∈ ({-1, 0, 1} : Finset ℤ), (a / 2 : ℂ) ^ e.natAbs * fourier (e * (M j : ℤ)) t := by
    intro j
    have htri : ∑ e ∈ ({-1, 0, 1} : Finset ℤ),
        (a / 2 : ℂ) ^ e.natAbs * fourier (e * (M j : ℤ)) t =
        (a / 2 : ℂ) * fourier (-(M j : ℤ)) t + 1 + (a / 2 : ℂ) * fourier (M j : ℤ) t := by
      simp [Finset.sum_insert]; ring
    rw [htri]; push_cast; rw [re_fourier_eq_add_neg]; ring
  simp_rw [hfactor]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, fourier_prod_finset]

private lemma volume_addCircle_one_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma integral_fourier_volume (k : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier k t ∂volume = if k = 0 then 1 else 0 := by
  rw [volume_addCircle_one_eq_haar]
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply, eq_comm] at h
  exact h.symm

private lemma mem_signFinset_iff {e : ℤ} : e ∈ ({-1, 0, 1} : Finset ℤ) ↔ |e| ≤ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]; omega

private lemma integral_rieszPartial_mul_fourier_sum (a : ℝ) (M : ℕ → ℕ) (r : ℕ) (q : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (rieszPartial a M r t : ℂ) * fourier (-q) t ∂volume =
      ∑ ε ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ)),
        if ∑ j : Fin r, ε j * (M j : ℤ) = q then
          (a / 2 : ℂ) ^ (∑ j : Fin r, (ε j).natAbs)
        else 0 := by
  have hfun : (fun t : AddCircle (1 : ℝ) ↦ (rieszPartial a M r t : ℂ) * fourier (-q) t) =
      fun t ↦ ∑ ε ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ)),
        (a / 2 : ℂ) ^ (∑ j : Fin r, (ε j).natAbs) *
          fourier ((∑ j : Fin r, ε j * (M j : ℤ)) + (-q)) t := by
    funext t
    rw [rieszPartial_complex_expansion, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε _ ↦ by rw [mul_assoc, ← fourier_add]
  have hint : ∀ ε ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ)),
      Integrable (fun t : AddCircle (1 : ℝ) ↦ (a / 2 : ℂ) ^ (∑ j : Fin r, (ε j).natAbs) *
        fourier ((∑ j : Fin r, ε j * (M j : ℤ)) + (-q)) t) volume := fun _ _ ↦
    integrable_of_continuous (continuous_const.mul (fourier _).continuous)
  rw [hfun, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [integral_const_mul, integral_fourier_volume]
  by_cases hq : ∑ j : Fin r, ε j * (M j : ℤ) = q
  · simp [hq]
  · have hne : (∑ j : Fin r, ε j * (M j : ℤ)) + -q ≠ 0 := by omega
    simp [hq, hne]

private lemma piFinset_extend {r : ℕ} {δ : Fin r → ℤ}
    (hδ : δ ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ))) (M : ℕ → ℕ) :
    let δ' : ℕ → ℤ := fun j ↦ if hj : j < r then δ ⟨j, hj⟩ else 0
    (∀ j < r, |δ' j| ≤ 1) ∧
      ∑ j ∈ Finset.range r, δ' j * (M j : ℤ) = ∑ j : Fin r, δ j * (M j : ℤ) := by
  intro δ'
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simpa [δ', hj] using mem_signFinset_iff.mp ((Fintype.mem_piFinset.mp hδ) ⟨j, hj⟩)
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [δ', j.2]

/-- Exact Fourier coefficient of `rieszPartial a M r` at `q` when `q` has a signed representation
in `M 0, ..., M (r - 1)`. -/
theorem integral_rieszPartial_mul_fourier_of_eq (a : ℝ) {M : ℕ → ℕ} (hM : IsDissociatedFreq M)
    {r : ℕ} {q : ℤ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1)
    (hq : ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q) :
    ∫ t : AddCircle (1 : ℝ), (rieszPartial a M r t : ℂ) * fourier (-q) t ∂volume =
      (a / 2 : ℂ) ^ (∑ j ∈ Finset.range r, (ε j).natAbs) := by
  rw [integral_rieszPartial_mul_fourier_sum]
  let ε₀ : Fin r → ℤ := fun j ↦ ε j.1
  have hε₀_mem : ε₀ ∈ Fintype.piFinset (fun _ : Fin r ↦ ({-1, 0, 1} : Finset ℤ)) :=
    Fintype.mem_piFinset.mpr fun j ↦ mem_signFinset_iff.mpr (hε j.1 j.2)
  have hε₀_sum : ∑ j : Fin r, ε₀ j * (M j : ℤ) = q :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ ε j * (M j : ℤ)) r).trans hq
  rw [Finset.sum_eq_single ε₀]
  · simp [hε₀_sum, ε₀, Fin.sum_univ_eq_sum_range (fun j ↦ (ε j).natAbs) r]
  · intro δ hδ hne
    have hδ_ne : ∑ j : Fin r, δ j * (M j : ℤ) ≠ q := fun hδ_sum ↦ hne <| by
      obtain ⟨hδ'_le, hδ'_sum⟩ := piFinset_extend hδ M
      funext j
      simpa [ε₀, j.2] using hM.signedSum_injective hδ'_le hε (hδ'_sum.trans (hδ_sum.trans hq.symm))
        j.1 j.2
    simp [hδ_ne]
  · exact fun hnot ↦ absurd hε₀_mem hnot

/-- The `q`-th Fourier coefficient of `rieszPartial a M r` vanishes when `q` has no signed
representation in `M 0, ..., M (r - 1)`. -/
theorem integral_rieszPartial_mul_fourier_of_forall_ne (a : ℝ) (M : ℕ → ℕ) {r : ℕ} {q : ℤ}
    (hno : ∀ ε : ℕ → ℤ, (∀ j < r, |ε j| ≤ 1) → ∑ j ∈ Finset.range r, ε j * (M j : ℤ) ≠ q) :
    ∫ t : AddCircle (1 : ℝ), (rieszPartial a M r t : ℂ) * fourier (-q) t ∂volume = 0 := by
  rw [integral_rieszPartial_mul_fourier_sum]
  refine Finset.sum_eq_zero fun δ hδ ↦ ?_
  obtain ⟨hδ'_le, hδ'_sum⟩ := piFinset_extend hδ M
  have hδ_ne : ∑ j : Fin r, δ j * (M j : ℤ) ≠ q := fun h ↦ hno _ hδ'_le (hδ'_sum.trans h)
  simp [hδ_ne]

/-- The `q`-th Fourier coefficient of the `r`-th partial Riesz product. -/
noncomputable def rieszPartialFourierCoeff (a : ℝ) (M : ℕ → ℕ) (r : ℕ) (q : ℤ) : ℂ := by
  classical
  exact if h : ∃ ε : Fin r → ℤ, (∀ j, |ε j| ≤ 1) ∧ ∑ j, ε j * (M j : ℤ) = q then
    (a / 2 : ℂ) ^ (∑ j : Fin r, (h.choose j).natAbs)
  else 0

/-- Evaluation of `rieszPartialFourierCoeff` when `q` is a `{-1, 0, 1}` combination of the first
`r` frequencies of a dissociated sequence. -/
theorem rieszPartialFourierCoeff_of_eq (a : ℝ) {M : ℕ → ℕ} (hM : IsDissociatedFreq M)
    {r : ℕ} {q : ℤ} {ε : Fin r → ℤ} (hε : ∀ j, |ε j| ≤ 1)
    (hq : ∑ j : Fin r, ε j * (M j : ℤ) = q) :
    rieszPartialFourierCoeff a M r q = (a / 2 : ℂ) ^ (∑ j : Fin r, (ε j).natAbs) := by
  classical
  have hex : ∃ ε' : Fin r → ℤ, (∀ j, |ε' j| ≤ 1) ∧ ∑ j, ε' j * (M j : ℤ) = q := ⟨ε, hε, hq⟩
  simp only [rieszPartialFourierCoeff, hex, ↓reduceDIte]
  congr 1
  have huniq : ∀ j : Fin r, hex.choose j = ε j := by
    let δ₁ : ℕ → ℤ := fun j ↦ if hj : j < r then hex.choose ⟨j, hj⟩ else 0
    let δ₂ : ℕ → ℤ := fun j ↦ if hj : j < r then ε ⟨j, hj⟩ else 0
    have hδ₁ : ∀ j < r, |δ₁ j| ≤ 1 := fun j hj ↦ by simpa [δ₁, hj] using hex.choose_spec.1 ⟨j, hj⟩
    have hδ₂ : ∀ j < r, |δ₂ j| ≤ 1 := fun j hj ↦ by simpa [δ₂, hj] using hε ⟨j, hj⟩
    have hs₁ : ∑ j ∈ Finset.range r, δ₁ j * (M j : ℤ) = q := by
      rw [← Fin.sum_univ_eq_sum_range]; simpa [δ₁] using hex.choose_spec.2
    have hs₂ : ∑ j ∈ Finset.range r, δ₂ j * (M j : ℤ) = q := by
      rw [← Fin.sum_univ_eq_sum_range]; simpa [δ₂] using hq
    intro j
    simpa [δ₁, δ₂, j.2] using hM.signedSum_injective hδ₁ hδ₂ (hs₁.trans hs₂.symm) j.1 j.2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [huniq j]

/-- Evaluation of `rieszPartialFourierCoeff` when `q` is not a `{-1, 0, 1}` combination of the
first `r` frequencies. -/
theorem rieszPartialFourierCoeff_of_forall_ne (a : ℝ) (M : ℕ → ℕ) {r : ℕ} {q : ℤ}
    (hno : ∀ ε : Fin r → ℤ, (∀ j, |ε j| ≤ 1) → ∑ j : Fin r, ε j * (M j : ℤ) ≠ q) :
    rieszPartialFourierCoeff a M r q = 0 := by
  classical
  rw [rieszPartialFourierCoeff, dite_eq_right]
  rintro ⟨ε, hε, hq⟩
  exact hno ε hε hq

/-- Unified Fourier coefficient formula for `rieszPartial a M r` at frequency `q`. -/
theorem integral_rieszPartial_mul_fourier (a : ℝ) {M : ℕ → ℕ} (hM : IsDissociatedFreq M)
    (r : ℕ) (q : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (rieszPartial a M r t : ℂ) * fourier (-q) t ∂volume =
      rieszPartialFourierCoeff a M r q := by
  classical
  unfold rieszPartialFourierCoeff
  split_ifs with h
  · let ε : ℕ → ℤ := fun j ↦ if hj : j < r then h.choose ⟨j, hj⟩ else 0
    have hε : ∀ j < r, |ε j| ≤ 1 := fun j hj ↦ by simpa [ε, hj] using h.choose_spec.1 ⟨j, hj⟩
    have hq : ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q := by
      rw [← Fin.sum_univ_eq_sum_range]; simpa [ε] using h.choose_spec.2
    rw [integral_rieszPartial_mul_fourier_of_eq a hM hε hq, ← Fin.sum_univ_eq_sum_range]
    simp [ε]
  · refine integral_rieszPartial_mul_fourier_of_forall_ne a M fun ε hε hq ↦ h ?_
    exact ⟨fun j ↦ ε j.1, fun j ↦ hε j.1 j.2,
      (Fin.sum_univ_eq_sum_range (fun j ↦ ε j * (M j : ℤ)) r).trans hq⟩

/-- Every partial Riesz product for a dissociated frequency sequence has unit integral. -/
theorem integral_rieszPartial_eq_one (a : ℝ) {M : ℕ → ℕ} (hM : IsDissociatedFreq M) (r : ℕ) :
    ∫ t : AddCircle (1 : ℝ), rieszPartial a M r t ∂volume = 1 := by
  have hc := integral_rieszPartial_mul_fourier_of_eq a hM (r := r) (q := 0)
    (ε := fun _ ↦ 0) (fun _ _ ↦ by simp) (by simp)
  simp only [neg_zero, fourier_zero, mul_one, Int.natAbs_zero, Finset.sum_const_zero,
    pow_zero] at hc
  rw [show (fun t ↦ (rieszPartial a M r t : ℂ)) = (fun t ↦ RCLike.ofReal (rieszPartial a M r t))
    from rfl, integral_ofReal] at hc
  exact Complex.ofReal_injective hc

/-- The `r`-th partial Riesz probability measure on `AddCircle (1 : ℝ)`. -/
@[expose] noncomputable def rieszPartialProb (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) (r : ℕ) : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  ⟨volume.withDensity (fun t ↦ ENNReal.ofReal (rieszPartial a M r t)), by
    refine ⟨?_⟩
    have hint := integrable_of_continuous (μ := volume) (continuous_rieszPartial a M r)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun t ↦ (rieszPartial_pos ha M r t).le),
      integral_rieszPartial_eq_one a hM r, ENNReal.ofReal_one]⟩

theorem coe_rieszPartialProb (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) (r : ℕ) :
    (rieszPartialProb a ha M hM r : Measure (AddCircle (1 : ℝ))) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (rieszPartial a M r t)) := rfl

/-- Bochner integral against `rieszPartialProb` equals the density-weighted integral. -/
theorem integral_rieszPartialProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ) (hM : IsDissociatedFreq M) (r : ℕ)
    (g : AddCircle (1 : ℝ) → E) :
    ∫ t, g t ∂(rieszPartialProb a ha M hM r : Measure (AddCircle (1 : ℝ))) =
      ∫ t, rieszPartial a M r t • g t ∂volume := by
  have hmeas : Measurable (fun t ↦ ENNReal.ofReal (rieszPartial a M r t)) :=
    ENNReal.measurable_ofReal.comp (continuous_rieszPartial a M r).measurable
  rw [coe_rieszPartialProb, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (rieszPartial_pos ha M r t).le])

/-! ### Section 3: Fourier Uniqueness, Weak* Limit `rieszMeasure`, and Product Convergence -/

private noncomputable def continuousIntegralCLM {T : ℝ} [Fact (0 < T)]
    (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t, f t ∂μ
      map_add' := fun f g ↦
        integral_add (integrable_of_continuous f.continuous) (integrable_of_continuous g.continuous)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          integral_const_mul] }
    (μ.real Set.univ)
    (fun f ↦
      calc ‖∫ t, f t ∂μ‖
          ≤ ∫ t, ‖f t‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle T, ‖f‖ ∂μ :=
            integral_mono (integrable_of_continuous f.continuous).norm
              (integrable_const _) (fun t ↦ f.norm_coe_le_norm t)
        _ = μ.real Set.univ * ‖f‖ := by simp [integral_const])

/-- **Uniqueness of finite Borel measures on `AddCircle T` from Fourier coefficients**. -/
theorem _root_.MeasureTheory.Measure.ext_of_fourierCoeff_eq {T : ℝ} [Fact (0 < T)]
    {μ ν : Measure (AddCircle T)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ℤ, ∫ t : AddCircle T, fourier (-q) t ∂μ = ∫ t : AddCircle T, fourier (-q) t ∂ν) :
    μ = ν := by
  have hC : ∀ g : C(AddCircle T, ℂ), ∫ t, g t ∂μ = ∫ t, g t ∂ν := by
    let Iμ := continuousIntegralCLM μ
    let Iν := continuousIntegralCLM ν
    have hgen : Set.range (fourier (T := T)) ⊆
        (LinearMap.eqLocus Iμ.toLinearMap Iν.toLinearMap : Set C(AddCircle T, ℂ)) := by
      rintro _ ⟨n, rfl⟩
      simpa [LinearMap.mem_eqLocus, Iμ, Iν, continuousIntegralCLM] using h (-n)
    have hcl : ((Submodule.span ℂ (Set.range (fourier (T := T)))).topologicalClosure :
        Set C(AddCircle T, ℂ)) ⊆ {g | Iμ g = Iν g} :=
      closure_minimal (Submodule.span_le.mpr hgen) (isClosed_eq Iμ.continuous Iν.continuous)
    rw [span_fourier_closure_eq_top] at hcl
    exact fun g ↦ hcl (Set.mem_univ g)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hg := hC ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk] at hg
  rw [show (fun t ↦ (f t : ℂ)) = (fun t ↦ RCLike.ofReal (f t)) from rfl,
    integral_ofReal, integral_ofReal] at hg
  exact Complex.ofReal_injective hg

/-- Target value of the `q`-th Fourier coefficient of the weak* limit Riesz measure. -/
noncomputable def rieszFourierCoeff (a : ℝ) (M : ℕ → ℕ) (q : ℤ) : ℂ := by
  classical
  exact if h : ∃ (r : ℕ) (ε : ℕ → ℤ),
      (∀ j < r, |ε j| ≤ 1) ∧ ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q then
    (a / 2 : ℂ) ^ (∑ j ∈ Finset.range h.choose, (h.choose_spec.choose j).natAbs)
  else 0

/-- Evaluation of `rieszFourierCoeff` when `q` is a finite `{-1, 0, 1}` combination of a
dissociated frequency sequence. -/
theorem rieszFourierCoeff_of_eq (a : ℝ) {M : ℕ → ℕ} (hM : IsDissociatedFreq M)
    {r : ℕ} {q : ℤ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1)
    (hq : ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q) :
    rieszFourierCoeff a M q = (a / 2 : ℂ) ^ (∑ j ∈ Finset.range r, (ε j).natAbs) := by
  classical
  have hex : ∃ (r' : ℕ) (ε' : ℕ → ℤ),
      (∀ j < r', |ε' j| ≤ 1) ∧ ∑ j ∈ Finset.range r', ε' j * (M j : ℤ) = q := ⟨r, ε, hε, hq⟩
  simp only [rieszFourierCoeff, hex, ↓reduceDIte]
  congr 1
  let r₀ := hex.choose
  let ε₀ := hex.choose_spec.choose
  have hε₀ : ∀ j < r₀, |ε₀ j| ≤ 1 := hex.choose_spec.choose_spec.1
  have hq₀ : ∑ j ∈ Finset.range r₀, ε₀ j * (M j : ℤ) = q := hex.choose_spec.choose_spec.2
  let m := max r₀ r
  let δ₀ : ℕ → ℤ := fun j ↦ if j < r₀ then ε₀ j else 0
  let δ : ℕ → ℤ := fun j ↦ if j < r then ε j else 0
  have hδ₀_le : ∀ j < m, |δ₀ j| ≤ 1 := fun j _ ↦ by
    dsimp only [δ₀]; split_ifs with hj; exacts [hε₀ j hj, by simp]
  have hδ_le : ∀ j < m, |δ j| ≤ 1 := fun j _ ↦ by
    dsimp only [δ]; split_ifs with hj; exacts [hε j hj, by simp]
  have hsum₀ : ∑ j ∈ Finset.range m, δ₀ j * (M j : ℤ) = q := by
    rw [← hq₀]; symm
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (le_max_left r₀ r)) fun j _ hjnot ↦ ?_)
    · simp [δ₀, Finset.mem_range.mp hj]
    · simp [δ₀, show ¬ j < r₀ by simpa [Finset.mem_range] using hjnot]
  have hsum : ∑ j ∈ Finset.range m, δ j * (M j : ℤ) = q := by
    rw [← hq]; symm
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (le_max_right r₀ r)) fun j _ hjnot ↦ ?_)
    · simp [δ, Finset.mem_range.mp hj]
    · simp [δ, show ¬ j < r by simpa [Finset.mem_range] using hjnot]
  have heq : ∀ j < m, δ₀ j = δ j :=
    hM.signedSum_injective hδ₀_le hδ_le (hsum₀.trans hsum.symm)
  have hnat₀ : ∑ j ∈ Finset.range r₀, (ε₀ j).natAbs = ∑ j ∈ Finset.range m, (δ₀ j).natAbs :=
    (Finset.sum_congr rfl fun j hj ↦ by simp [δ₀, Finset.mem_range.mp hj]).trans
      (Finset.sum_subset (Finset.range_mono (le_max_left r₀ r)) fun j _ hjnot ↦ by
        simp [δ₀, show ¬ j < r₀ by simpa [Finset.mem_range] using hjnot])
  have hnat : ∑ j ∈ Finset.range r, (ε j).natAbs = ∑ j ∈ Finset.range m, (δ j).natAbs :=
    (Finset.sum_congr rfl fun j hj ↦ by simp [δ, Finset.mem_range.mp hj]).trans
      (Finset.sum_subset (Finset.range_mono (le_max_right r₀ r)) fun j _ hjnot ↦ by
        simp [δ, show ¬ j < r by simpa [Finset.mem_range] using hjnot])
  rw [hnat₀, hnat]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.mem_range.mp hj)]

/-- Evaluation of `rieszFourierCoeff` when `q` is not a finite `{-1, 0, 1}` combination of `M`. -/
theorem rieszFourierCoeff_of_forall_ne (a : ℝ) (M : ℕ → ℕ) {q : ℤ}
    (hno : ∀ (r : ℕ) (ε : ℕ → ℤ),
      (∀ j < r, |ε j| ≤ 1) → ∑ j ∈ Finset.range r, ε j * (M j : ℤ) ≠ q) :
    rieszFourierCoeff a M q = 0 := by
  classical
  rw [rieszFourierCoeff, dite_eq_right]
  rintro ⟨r, ε, hε, hq⟩
  exact hno r ε hε hq

private lemma integral_rieszPartialProb_fourier_of_eq_ge (a : ℝ) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M) {r₀ r : ℕ} (hr : r₀ ≤ r) {q : ℤ} {ε₀ : ℕ → ℤ}
    (hε₀ : ∀ j < r₀, |ε₀ j| ≤ 1) (hq₀ : ∑ j ∈ Finset.range r₀, ε₀ j * (M j : ℤ) = q) :
    ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszPartialProb a ha M hM r : Measure _) =
      (a / 2 : ℂ) ^ (∑ j ∈ Finset.range r₀, (ε₀ j).natAbs) := by
  rw [integral_rieszPartialProb]
  simp_rw [Complex.real_smul]
  let ε : ℕ → ℤ := fun j ↦ if j < r₀ then ε₀ j else 0
  have hε : ∀ j < r, |ε j| ≤ 1 := fun j _ ↦ by
    dsimp only [ε]; split_ifs with hj; exacts [hε₀ j hj, by simp]
  have hq : ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q := by
    rw [← hq₀]
    symm
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono hr) fun j _ hjnot ↦ ?_)
    · simp [ε, Finset.mem_range.mp hj]
    · simp [ε, show ¬ j < r₀ by simpa [Finset.mem_range] using hjnot]
  have hnat : ∑ j ∈ Finset.range r, (ε j).natAbs = ∑ j ∈ Finset.range r₀, (ε₀ j).natAbs := by
    symm
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono hr) fun j _ hjnot ↦ ?_)
    · simp [ε, Finset.mem_range.mp hj]
    · simp [ε, show ¬ j < r₀ by simpa [Finset.mem_range] using hjnot]
  rw [integral_rieszPartial_mul_fourier_of_eq a hM hε hq, hnat]

private lemma eventually_integral_rieszPartialProb_fourier_eq (a : ℝ) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M) (q : ℤ) :
    ∀ᶠ r in Filter.atTop,
      ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszPartialProb a ha M hM r : Measure _) =
        rieszFourierCoeff a M q := by
  classical
  unfold rieszFourierCoeff
  split_ifs with h
  · exact Filter.eventually_atTop.mpr ⟨h.choose, fun r hr ↦
      integral_rieszPartialProb_fourier_of_eq_ge a ha hM hr h.choose_spec.choose_spec.1
        h.choose_spec.choose_spec.2⟩
  · refine Filter.Eventually.of_forall fun r ↦ ?_
    rw [integral_rieszPartialProb]; simp_rw [Complex.real_smul]
    exact integral_rieszPartial_mul_fourier_of_forall_ne a M fun ε hε hq ↦ h ⟨r, ε, hε, hq⟩

private lemma exists_unique_tendsto_rieszPartialProb (a : ℝ) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M) :
    ∃ ν : ProbabilityMeasure (AddCircle (1 : ℝ)),
      Filter.Tendsto (rieszPartialProb a ha M hM) Filter.atTop (𝓝 ν) ∧
      ∀ q : ℤ, ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(ν : Measure _) =
        rieszFourierCoeff a M q := by
  have hcoeff : ∀ ν : ProbabilityMeasure (AddCircle (1 : ℝ)),
      MapClusterPt ν Filter.atTop (rieszPartialProb a ha M hM) →
      ∀ q : ℤ, ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(ν : Measure _) =
        rieszFourierCoeff a M q := by
    intro ν hν q
    let f := BoundedContinuousFunction.mkOfCompact (fourier (T := (1 : ℝ)) (-q))
    have hcont : Continuous (fun η : ProbabilityMeasure (AddCircle (1 : ℝ)) ↦
        ∫ t, f t ∂(η : Measure _)) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
          continuous_id.continuousAt f
    have htend : Filter.Tendsto
        (fun r ↦ ∫ t, f t ∂(rieszPartialProb a ha M hM r : Measure _))
        Filter.atTop (𝓝 (rieszFourierCoeff a M q)) :=
      tendsto_const_nhds.congr'
        ((eventually_integral_rieszPartialProb_fourier_eq a ha hM q).mono fun _ h ↦ h.symm)
    exact eq_of_nhds_neBot ((hν.continuousAt_comp hcont.continuousAt).clusterPt.mono htend)
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map (rieszPartialProb a ha M hM) Filter.atTop) (by simp)
  refine ⟨ν, tendsto_nhds_of_unique_mapClusterPt fun ν' hν' ↦ ?_, hcoeff ν hν⟩
  exact ProbabilityMeasure.toMeasure_injective <|
    Measure.ext_of_fourierCoeff_eq fun q ↦ (hcoeff ν' hν' q).trans (hcoeff ν hν q).symm

/-- The weak* limit Riesz probability measure on `AddCircle (1 : ℝ)`. -/
noncomputable def rieszMeasure (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (exists_unique_tendsto_rieszPartialProb a ha hM).choose

/-- Weak* convergence of `rieszPartialProb a ha M hM r` to `rieszMeasure a ha M hM`. -/
theorem tendsto_rieszPartialProb (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) :
    Filter.Tendsto (rieszPartialProb a ha M hM) Filter.atTop (𝓝 (rieszMeasure a ha M hM)) :=
  (exists_unique_tendsto_rieszPartialProb a ha hM).choose_spec.1

/-- Exact Fourier coefficient formula for `rieszMeasure`. -/
theorem integral_fourier_rieszMeasure (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) (q : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszMeasure a ha M hM : Measure _) =
      rieszFourierCoeff a M q :=
  (exists_unique_tendsto_rieszPartialProb a ha hM).choose_spec.2 q

/-- Fourier coefficient of `rieszMeasure` at `q` admitting a signed `{-1, 0, 1}` representation. -/
theorem integral_fourier_rieszMeasure_of_eq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) {r : ℕ} {q : ℤ} {ε : ℕ → ℤ} (hε : ∀ j < r, |ε j| ≤ 1)
    (hq : ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q) :
    ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszMeasure a ha M hM : Measure _) =
      (a / 2 : ℂ) ^ (∑ j ∈ Finset.range r, (ε j).natAbs) := by
  rw [integral_fourier_rieszMeasure]
  have hev2 : ∀ᶠ r' in Filter.atTop,
      ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszPartialProb a ha M hM r' : Measure _) =
        (a / 2 : ℂ) ^ (∑ j ∈ Finset.range r, (ε j).natAbs) :=
    Filter.eventually_atTop.mpr ⟨r, fun r' hr' ↦
      integral_rieszPartialProb_fourier_of_eq_ge a ha hM hr' hε hq⟩
  obtain ⟨r', h1, h2⟩ :=
    ((eventually_integral_rieszPartialProb_fourier_eq a ha hM q).and hev2).exists
  exact h1.symm.trans h2

/-- The `q`-th Fourier coefficient of `rieszMeasure` vanishes when `q` has no signed
representation in `M`. -/
theorem integral_fourier_rieszMeasure_of_forall_ne (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) {q : ℤ}
    (hno : ∀ (r : ℕ) (ε : ℕ → ℤ), (∀ j < r, |ε j| ≤ 1) →
      ∑ j ∈ Finset.range r, ε j * (M j : ℤ) ≠ q) :
    ∫ t : AddCircle (1 : ℝ), fourier (-q) t ∂(rieszMeasure a ha M hM : Measure _) = 0 := by
  classical
  rw [integral_fourier_rieszMeasure, rieszFourierCoeff]
  split_ifs with h
  · rcases h with ⟨r, ε, hε, hq⟩; exact absurd hq (hno r ε hε)
  · rfl

private lemma integral_fourier_rieszMeasure_signed_single (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) (j : ℕ) {s : ℤ} (hs : |s| = 1) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(s * (M j : ℤ))) t
        ∂(rieszMeasure a ha M hM : Measure _) = (a / 2 : ℂ) := by
  let ε : ℕ → ℤ := fun i ↦ if i = j then s else 0
  have hε : ∀ i < j + 1, |ε i| ≤ 1 := fun i _ ↦ by
    dsimp only [ε]; split_ifs <;> simp [hs]
  have hq : ∑ i ∈ Finset.range (j + 1), ε i * (M i : ℤ) = s * (M j : ℤ) := by
    rw [Finset.sum_eq_single j]
    · simp [ε]
    · intro i _ hij; simp [ε, hij]
    · simp
  have hnat : ∑ i ∈ Finset.range (j + 1), (ε i).natAbs = 1 := by
    rw [Finset.sum_eq_single j]
    · simp only [ε, ite_true]; exact Int.ofNat.inj (by simpa [Int.natCast_natAbs] using hs)
    · intro i _ hij; simp [ε, hij]
    · simp
  simpa [hnat] using integral_fourier_rieszMeasure_of_eq a ha hM hε hq

private lemma integral_fourier_rieszMeasure_signed_pair (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) {j l : ℕ} (hjl : j ≠ l) {s₁ s₂ : ℤ}
    (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(s₁ * (M j : ℤ) + s₂ * (M l : ℤ))) t
        ∂(rieszMeasure a ha M hM : Measure _) = (a / 2 : ℂ) ^ 2 := by
  let r := max j l + 1
  let ε : ℕ → ℤ := fun i ↦ if i = j then s₁ else if i = l then s₂ else 0
  have hε : ∀ i < r, |ε i| ≤ 1 := fun i _ ↦ by
    dsimp only [ε]; split_ifs <;> simp [hs₁, hs₂]
  have hsub : ({j, l} : Finset ℕ) ⊆ Finset.range r := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.mem_singleton.mp hx) ▸ le_max_right _ _))
  have hq : ∑ i ∈ Finset.range r, ε i * (M i : ℤ) = s₁ * (M j : ℤ) + s₂ * (M l : ℤ) := by
    rw [← Finset.sum_subset hsub, Finset.sum_pair hjl]
    · simp [ε, hjl.symm]
    · intro i _ hi
      have hne : i ≠ j ∧ i ≠ l := by simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      simp [ε, hne.1, hne.2]
  have hnat : ∑ i ∈ Finset.range r, (ε i).natAbs = 2 := by
    rw [← Finset.sum_subset hsub, Finset.sum_pair hjl]
    · have h1 : s₁.natAbs = 1 := Int.ofNat.inj (by simpa [Int.natCast_natAbs] using hs₁)
      have h2 : s₂.natAbs = 1 := Int.ofNat.inj (by simpa [Int.natCast_natAbs] using hs₂)
      simp [ε, hjl.symm, h1, h2]
    · intro i _ hi
      have hne : i ≠ j ∧ i ≠ l := by simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      simp [ε, hne.1, hne.2]
  simpa [hnat] using integral_fourier_rieszMeasure_of_eq a ha hM hε hq

/-- Fourier coefficient of `rieszMeasure` at `q = M j`. -/
theorem integral_fourier_rieszMeasure_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) (j : ℕ) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(M j : ℤ)) t ∂(rieszMeasure a ha M hM : Measure _) =
      (a / 2 : ℂ) := by
  simpa using integral_fourier_rieszMeasure_signed_single a ha hM j (s := 1) (by simp)

/-- Fourier coefficient of `rieszMeasure` at `q = -(M j)`. -/
theorem integral_fourier_rieszMeasure_neg_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) (j : ℕ) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(-(M j : ℤ))) t ∂(rieszMeasure a ha M hM : Measure _) =
      (a / 2 : ℂ) := by
  simpa using integral_fourier_rieszMeasure_signed_single a ha hM j (s := -1) (by simp)

/-- Fourier coefficient of `rieszMeasure` at `q = M j + M l` for `j ≠ l`. -/
theorem integral_fourier_rieszMeasure_add_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) {j l : ℕ} (hjl : j ≠ l) :
    ∫ t : AddCircle (1 : ℝ), fourier (-((M j : ℤ) + (M l : ℤ))) t
        ∂(rieszMeasure a ha M hM : Measure _) = (a / 2 : ℂ) ^ 2 := by
  simpa using integral_fourier_rieszMeasure_signed_pair a ha hM hjl (s₁ := 1) (s₂ := 1)
    (by simp) (by simp)

/-- Fourier coefficient of `rieszMeasure` at `q = M j - M l` for `j ≠ l`. -/
theorem integral_fourier_rieszMeasure_sub_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) {j l : ℕ} (hjl : j ≠ l) :
    ∫ t : AddCircle (1 : ℝ), fourier (-((M j : ℤ) - (M l : ℤ))) t
        ∂(rieszMeasure a ha M hM : Measure _) = (a / 2 : ℂ) ^ 2 := by
  simpa [sub_eq_add_neg] using integral_fourier_rieszMeasure_signed_pair a ha hM hjl
    (s₁ := 1) (s₂ := -1) (by simp) (by simp)

/-- Fourier coefficient of `rieszMeasure` at `q = 2 * M j` vanishes. -/
theorem integral_fourier_rieszMeasure_two_mul_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) (j : ℕ) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(2 * (M j : ℤ))) t
        ∂(rieszMeasure a ha M hM : Measure _) = 0 :=
  integral_fourier_rieszMeasure_of_forall_ne a ha hM fun _ _ hε ↦ hM.two_mul_ne_signedSum hε j

/-- Fourier coefficient of `rieszMeasure` at `q = -(2 * M j)` vanishes. -/
theorem integral_fourier_rieszMeasure_neg_two_mul_freq (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) (j : ℕ) :
    ∫ t : AddCircle (1 : ℝ), fourier (-(-(2 * (M j : ℤ)))) t
        ∂(rieszMeasure a ha M hM : Measure _) = 0 :=
  integral_fourier_rieszMeasure_of_forall_ne a ha hM fun _ _ hε ↦
    hM.neg_two_mul_ne_signedSum hε j

/-- Product weak* convergence of partial Riesz probability measures along `(k + 1) / 2` and
`k / 2`. -/
theorem tendsto_rieszPartialProb_prod (a : ℝ) (ha : |a| < 1)
    {M₁ M₂ : ℕ → ℕ} (hM₁ : IsDissociatedFreq M₁) (hM₂ : IsDissociatedFreq M₂) :
    Filter.Tendsto
      (fun k : ℕ ↦ (rieszPartialProb a ha M₁ hM₁ ((k + 1) / 2)).prod
        (rieszPartialProb a ha M₂ hM₂ (k / 2)))
      Filter.atTop
      (𝓝 ((rieszMeasure a ha M₁ hM₁).prod (rieszMeasure a ha M₂ hM₂))) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (k + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩
  have h2 : Filter.Tendsto (fun k : ℕ ↦ k / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp <|
    ((tendsto_rieszPartialProb a ha M₁ hM₁).comp h1).prodMk_nhds
      ((tendsto_rieszPartialProb a ha M₂ hM₂).comp h2)

/-! ### Section 4: Carrier Set and Mutual Singularity (`⟂ₘ volume`) -/

/-- The Borel carrier set where dyadic averages of `(fourier (M j : ℤ) t).re` tend to `a / 2`. -/
@[expose] def rieszCarrierSet (a : ℝ) (M : ℕ → ℕ) : Set (AddCircle (1 : ℝ)) :=
  {t | Filter.Tendsto
    (fun s ↦ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), (fourier (M j : ℤ) t).re)
    Filter.atTop (𝓝 (a / 2))}

theorem mem_rieszCarrierSet_iff {a : ℝ} {M : ℕ → ℕ} {t : AddCircle (1 : ℝ)} :
    t ∈ rieszCarrierSet a M ↔
      Filter.Tendsto
        (fun s ↦ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), (fourier (M j : ℤ) t).re)
        Filter.atTop (𝓝 (a / 2)) := Iff.rfl

/-- The Riesz carrier set is Borel measurable. -/
theorem measurableSet_rieszCarrierSet (a : ℝ) (M : ℕ → ℕ) :
    MeasurableSet (rieszCarrierSet a M) :=
  MeasureTheory.measurableSet_tendsto_fun (fun _ ↦
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      Complex.continuous_re.comp (fourier (M j : ℤ)).continuous)).measurable)
    measurable_const

private lemma re_fourier_sq (n : ℤ) (t : AddCircle (1 : ℝ)) :
    (fourier n t).re ^ 2 = (1 + (fourier (2 * n) t).re) / 2 := by
  have hc : (((fourier n t).re ^ 2 : ℝ) : ℂ) = (((1 + (fourier (2 * n) t).re) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [re_fourier_eq_add_neg n, re_fourier_eq_add_neg (2 * n)]
    have hmul : fourier n t * fourier (-n) t = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    have h2 : fourier (2 * n) t = fourier n t * fourier n t := by rw [two_mul, fourier_add]
    have hn2 : fourier (-(2 * n)) t = fourier (-n) t * fourier (-n) t := by
      rw [show -(2 * n) = (-n) + (-n) by ring, fourier_add]
    rw [h2, hn2]
    linear_combination (1 / 2 : ℂ) * hmul
  exact Complex.ofReal_injective hc

private lemma re_fourier_mul_re_fourier (m n : ℤ) (t : AddCircle (1 : ℝ)) :
    (fourier m t).re * (fourier n t).re =
      ((fourier (m + n) t).re + (fourier (m - n) t).re) / 2 := by
  have hc : (((fourier m t).re * (fourier n t).re : ℝ) : ℂ) =
      ((((fourier (m + n) t).re + (fourier (m - n) t).re) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [re_fourier_eq_add_neg m, re_fourier_eq_add_neg n,
      re_fourier_eq_add_neg (m + n), re_fourier_eq_add_neg (m - n)]
    have h1 : fourier (m + n) t = fourier m t * fourier n t := fourier_add
    have h2 : fourier (-(m + n)) t = fourier (-m) t * fourier (-n) t := by
      rw [show -(m + n) = (-m) + (-n) by ring, fourier_add]
    have h3 : fourier (m - n) t = fourier m t * fourier (-n) t := by
      rw [sub_eq_add_neg, fourier_add]
    have h4 : fourier (-(m - n)) t = fourier (-m) t * fourier n t := by
      rw [show -(m - n) = (-m) + n by ring, fourier_add]
    rw [h1, h2, h3, h4]
    ring
  exact Complex.ofReal_injective hc

private lemma integral_re_fourier {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ] (n : ℤ) :
    ∫ t, (fourier n t).re ∂μ = (∫ t, fourier n t ∂μ).re :=
  Complex.reCLM.integral_comp_comm (integrable_of_continuous (fourier n).continuous)

private lemma integral_re_fourier_sq {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (n : ℤ) :
    ∫ t, (fourier n t).re ^ 2 ∂μ = (1 + (∫ t, fourier (2 * n) t ∂μ).re) / 2 := by
  have h : (fun t ↦ (fourier n t).re ^ 2) = fun t ↦ (1 + (fourier (2 * n) t).re) / 2 :=
    funext (re_fourier_sq n)
  have hi : Integrable (fun t : AddCircle (1 : ℝ) ↦ (fourier (2 * n) t).re) μ :=
    integrable_of_continuous (Complex.continuous_re.comp (fourier _).continuous)
  rw [h, integral_div, integral_add (integrable_const (1 : ℝ)) hi, integral_re_fourier]
  simp

private lemma integral_re_fourier_mul {μ : Measure (AddCircle (1 : ℝ))} [IsFiniteMeasure μ]
    (m n : ℤ) :
    ∫ t, (fourier m t).re * (fourier n t).re ∂μ =
      ((∫ t, fourier (m + n) t ∂μ).re + (∫ t, fourier (m - n) t ∂μ).re) / 2 := by
  have h : (fun t ↦ (fourier m t).re * (fourier n t).re) =
      fun t ↦ ((fourier (m + n) t).re + (fourier (m - n) t).re) / 2 :=
    funext (re_fourier_mul_re_fourier m n)
  have hi : ∀ k : ℤ, Integrable (fun t : AddCircle (1 : ℝ) ↦ (fourier k t).re) μ := fun k ↦
    integrable_of_continuous (Complex.continuous_re.comp (fourier k).continuous)
  rw [h, integral_div, integral_add (hi _) (hi _), integral_re_fourier, integral_re_fourier]

private lemma integral_sub_const_mul {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    {f g : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    ∫ t, (f t - c) * (g t - c) ∂μ =
      (∫ t, f t * g t ∂μ) - c * (∫ t, f t ∂μ) - c * (∫ t, g t ∂μ) + c ^ 2 := by
  have hfun : (fun t ↦ (f t - c) * (g t - c)) =
      fun t ↦ (f t * g t - c * f t - c * g t) + c ^ 2 := funext fun t ↦ by ring
  have h1 : Integrable (fun t ↦ f t * g t) μ := integrable_of_continuous (hf.mul hg)
  have h2 : Integrable (fun t ↦ c * f t) μ := integrable_of_continuous (continuous_const.mul hf)
  have h3 : Integrable (fun t ↦ c * g t) μ := integrable_of_continuous (continuous_const.mul hg)
  have h12 : Integrable (fun t ↦ f t * g t - c * f t) μ := h1.sub h2
  have h123 : Integrable (fun t ↦ f t * g t - c * f t - c * g t) μ := h12.sub h3
  rw [hfun, integral_add h123 (integrable_const _), integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul]
  simp

private lemma ae_tendsto_of_l2_dyadic_bound {μ : Measure (AddCircle (1 : ℝ))}
    [IsProbabilityMeasure μ] {f : ℕ → AddCircle (1 : ℝ) → ℝ} (hf : ∀ s, Continuous (f s))
    {c C : ℝ} (hC : 0 ≤ C) (hbound : ∀ s : ℕ, ∫ t, (f s t - c) ^ 2 ∂μ ≤ C / (2 ^ s : ℝ)) :
    ∀ᵐ t ∂μ, Filter.Tendsto (fun s ↦ f s t) Filter.atTop (𝓝 c) := by
  have hstep : ∀ k : ℕ, ∀ᵐ t ∂μ, ∀ᶠ s in Filter.atTop, |f s t - c| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    let ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let E : ℕ → Set (AddCircle (1 : ℝ)) := fun s ↦ {t | ε ≤ |f s t - c|}
    have hle : ∀ s, μ (E s) ≤ ENNReal.ofReal ((C / ε ^ 2) * (1 / 2 : ℝ) ^ s) := fun s ↦ by
      have hsq : E s = {t | ε ^ 2 ≤ (f s t - c) ^ 2} := by
        ext t; simp only [Set.mem_ofPred_eq, E]
        rw [← sq_abs (f s t - c)]; exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun t ↦ sq_nonneg (f s t - c))
        (integrable_of_continuous (μ := μ) (((hf s).sub continuous_const).pow 2)) (ε ^ 2)
      rw [← hsq] at hmarkov
      have hreal : μ.real (E s) ≤ (C / ε ^ 2) * (1 / 2 : ℝ) ^ s :=
        ((le_div_iff₀' (sq_pos_of_pos hε)).mpr (hmarkov.trans (hbound s))).trans_eq
          (by rw [one_div_pow]; ring)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E s))]
      exact ENNReal.ofReal_le_ofReal hreal
    have htsum_ne_top : (∑' s, μ (E s)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_two.mul_left (C / ε ^ 2))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with t ht
    exact ht.mono fun s hs ↦ lt_of_not_ge hs
  filter_upwards [ae_all_iff.mpr hstep] with t ht
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (ht k)
  refine ⟨S, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]; rw [one_div] at hk; exact (hS s hs).trans hk

private lemma integral_avg_sq_of_orthogonal {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] {X : ℕ → AddCircle (1 : ℝ) → ℝ} (hX_cont : ∀ j, Continuous (X j))
    {v : ℝ} (hsq : ∀ j, ∫ t, (X j t) ^ 2 ∂μ = v)
    (hcov : ∀ j l, j ≠ l → ∫ t, X j t * X l t ∂μ = 0) {r : ℕ} (hr : 0 < r) :
    ∫ t, ((r : ℝ)⁻¹ * ∑ j ∈ Finset.range r, X j t) ^ 2 ∂μ = v / (r : ℝ) := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hrewrite : (fun t ↦ ((r : ℝ)⁻¹ * ∑ j ∈ Finset.range r, X j t) ^ 2) =
      fun t ↦ (r : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range r, ∑ l ∈ Finset.range r, X j t * X l t := by
    funext t; rw [mul_pow, sq (∑ j ∈ Finset.range r, X j t), Finset.sum_mul_sum]
  have hint_outer : ∀ j ∈ Finset.range r,
      Integrable (fun t ↦ ∑ l ∈ Finset.range r, X j t * X l t) μ := fun j _ ↦
    integrable_of_continuous (continuous_finsetSum _ fun l _ ↦ (hX_cont j).mul (hX_cont l))
  rw [hrewrite, integral_const_mul, integral_finsetSum _ hint_outer]
  have hinner : ∀ j ∈ Finset.range r, ∫ t, ∑ l ∈ Finset.range r, X j t * X l t ∂μ = v := by
    intro j hj
    have hint_in : ∀ l ∈ Finset.range r, Integrable (fun t ↦ X j t * X l t) μ := fun l _ ↦
      integrable_of_continuous ((hX_cont j).mul (hX_cont l))
    rw [integral_finsetSum _ hint_in, Finset.sum_eq_single j]
    · simpa [sq] using hsq j
    · intro l _ hlj; exact hcov j l hlj.symm
    · exact fun hnot ↦ absurd hj hnot
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hrne]

/-- The Riesz measure assigns full mass `1` to `rieszCarrierSet a M`. -/
theorem rieszMeasure_rieszCarrierSet (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M) :
    (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ))) (rieszCarrierSet a M) = 1 := by
  let ν : Measure (AddCircle (1 : ℝ)) := rieszMeasure a ha M hM
  let Y : ℕ → AddCircle (1 : ℝ) → ℝ := fun j t ↦ (fourier (M j : ℤ) t).re
  let X : ℕ → AddCircle (1 : ℝ) → ℝ := fun j t ↦ Y j t - a / 2
  have hY : ∀ j, Continuous (Y j) := fun j ↦
    Complex.continuous_re.comp (fourier (M j : ℤ)).continuous
  have hmean : ∀ j, ∫ t, Y j t ∂ν = a / 2 := fun j ↦ by
    rw [integral_re_fourier]
    have h := integral_fourier_rieszMeasure_neg_freq a ha hM j
    simp only [neg_neg] at h; rw [h]; simp
  have hre_sq : ((a / 2 : ℂ) ^ 2).re = (a / 2) ^ 2 := by
    rw [show (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hsq : ∀ j, ∫ t, (X j t) ^ 2 ∂ν = 1 / 2 - a ^ 2 / 4 := fun j ↦ by
    simp_rw [sq, X]
    rw [integral_sub_const_mul (hY j) (hY j) (a / 2), hmean j]
    have h2 := integral_fourier_rieszMeasure_neg_two_mul_freq a ha hM j
    simp only [neg_neg] at h2
    have hY2 : ∫ t, Y j t * Y j t ∂ν = 1 / 2 := by
      have h := integral_re_fourier_sq (μ := ν) (M j : ℤ)
      rw [h2] at h
      simpa [sq, Y] using h
    rw [hY2]; ring
  have hcov : ∀ j l, j ≠ l → ∫ t, X j t * X l t ∂ν = 0 := fun j l hjl ↦ by
    rw [integral_sub_const_mul (hY j) (hY l) (a / 2), hmean j, hmean l, integral_re_fourier_mul]
    have hadd : ∫ t, fourier ((M j : ℤ) + (M l : ℤ)) t ∂ν = (a / 2 : ℂ) ^ 2 := by
      have h := integral_fourier_rieszMeasure_signed_pair a ha hM hjl (s₁ := -1) (s₂ := -1)
        (by simp) (by simp)
      rwa [show -((-1 : ℤ) * (M j : ℤ) + (-1 : ℤ) * (M l : ℤ)) = (M j : ℤ) + (M l : ℤ) by ring]
        at h
    have hsub : ∫ t, fourier ((M j : ℤ) - (M l : ℤ)) t ∂ν = (a / 2 : ℂ) ^ 2 := by
      have h := integral_fourier_rieszMeasure_sub_freq a ha hM hjl.symm
      rwa [show -((M l : ℤ) - (M j : ℤ)) = (M j : ℤ) - (M l : ℤ) by ring] at h
    rw [hadd, hsub, hre_sq]; ring
  have hae : ∀ᵐ t ∂ν, t ∈ rieszCarrierSet a M := by
    refine ae_tendsto_of_l2_dyadic_bound
      (f := fun s t ↦ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), Y j t)
      (fun _ ↦ continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hY j))
      (by nlinarith [abs_lt.mp ha] : 0 ≤ 1 / 2 - a ^ 2 / 4) fun s ↦ ?_
    have hpos : 0 < 2 ^ s := pow_pos (by norm_num) s
    have hne : ((2 ^ s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hfun : (fun t ↦ ((2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), Y j t - a / 2) ^ 2) =
        fun t ↦ (((2 ^ s : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), X j t) ^ 2 := by
      funext t; congr 1
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hne]
    rw [hfun, integral_avg_sq_of_orthogonal (X := X) (fun j ↦ (hY j).sub continuous_const)
      hsq hcov hpos]
    simp
  exact (prob_compl_eq_zero_iff₀ (measurableSet_rieszCarrierSet a M).nullMeasurableSet).mp
    (ae_iff.mp hae)

/-- For nonzero `a`, the Riesz carrier set has Lebesgue measure `0`. -/
theorem volume_rieszCarrierSet {a : ℝ} (ha₀ : a ≠ 0) {M : ℕ → ℕ} (hM : IsDissociatedFreq M) :
    volume (rieszCarrierSet a M) = 0 := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [volume_addCircle_one_eq_haar]; infer_instance
  let X : ℕ → AddCircle (1 : ℝ) → ℝ := fun j t ↦ (fourier (M j : ℤ) t).re
  have hX : ∀ j, Continuous (X j) := fun j ↦
    Complex.continuous_re.comp (fourier (M j : ℤ)).continuous
  have hsq : ∀ j, ∫ t, (X j t) ^ 2 ∂volume = 1 / 2 := fun j ↦ by
    have hne : 2 * (M j : ℤ) ≠ 0 := by have := hM.pos j; omega
    have h := integral_re_fourier_sq (μ := volume) (M j : ℤ)
    rw [integral_fourier_volume] at h
    simpa [X, hne] using h
  have hcov : ∀ j l, j ≠ l → ∫ t, X j t * X l t ∂volume = 0 := fun j l hjl ↦ by
    have hadd : (M j : ℤ) + (M l : ℤ) ≠ 0 := by have := hM.pos j; have := hM.pos l; omega
    have hsub : (M j : ℤ) - (M l : ℤ) ≠ 0 := fun h ↦ hjl (hM.strictMono.injective (by omega))
    have h := integral_re_fourier_mul (μ := volume) (M j : ℤ) (M l : ℤ)
    rw [integral_fourier_volume, integral_fourier_volume] at h
    simpa [X, hadd, hsub] using h
  have hae0 : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))),
      Filter.Tendsto (fun s ↦ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), X j t)
        Filter.atTop (𝓝 0) := by
    refine ae_tendsto_of_l2_dyadic_bound
      (f := fun s t ↦ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 ^ s), X j t)
      (fun _ ↦ continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hX j))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) fun s ↦ ?_
    have hpos : 0 < 2 ^ s := pow_pos (by norm_num) s
    simpa [sub_zero, Nat.cast_pow, Nat.cast_ofNat] using
      (integral_avg_sq_of_orthogonal hX hsq hcov hpos).le
  have hae_not : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))), t ∉ rieszCarrierSet a M := by
    filter_upwards [hae0] with t ht0 hta
    exact ha₀ (by linarith [tendsto_nhds_unique ht0 hta])
  simpa [ae_iff] using hae_not

/-- For nonzero `a` with `|a| < 1`, `rieszMeasure` is mutually singular with respect to `volume`. -/
theorem mutuallySingular_rieszMeasure_volume {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M) :
    (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ))) ⟂ₘ volume :=
  ⟨(rieszCarrierSet a M)ᶜ, (measurableSet_rieszCarrierSet a M).compl,
    (prob_compl_eq_zero_iff₀ (measurableSet_rieszCarrierSet a M).nullMeasurableSet).mpr
      (rieszMeasure_rieszCarrierSet a ha hM),
    by rw [compl_compl]; exact volume_rieszCarrierSet ha₀ hM⟩

/-! ### Section 5: Convolution Identity, Atomlessness, and Transport to `(0, 1)` -/

private lemma fourier_add_point (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- The convolution of the even-indexed and odd-indexed Riesz measures equals `volume`. -/
theorem map_add_prod_rieszMeasure_even_odd_eq_volume (a : ℝ) (ha : |a| < 1)
    {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    Measure.map (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2)
      ((rieszMeasure a ha (fun j ↦ N (2 * j)) hN.even_subseq : Measure _).prod
        (rieszMeasure a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq : Measure _)) = volume := by
  let ν₁ : Measure (AddCircle (1 : ℝ)) := rieszMeasure a ha (fun j ↦ N (2 * j)) hN.even_subseq
  let ν₂ : Measure (AddCircle (1 : ℝ)) := rieszMeasure a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq
  have : IsProbabilityMeasure (Measure.map (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      p.1 + p.2) (ν₁.prod ν₂)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_add.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [volume_addCircle_one_eq_haar]; infer_instance
  refine Measure.ext_of_fourierCoeff_eq fun q ↦ ?_
  rw [integral_map continuous_add.measurable.aemeasurable
    (fourier (-q)).continuous.aestronglyMeasurable]
  simp_rw [fourier_add_point]
  rw [integral_prod_mul, integral_fourier_volume]
  by_cases hq : q = 0
  · subst hq; simp
  · simp only [neg_ne_zero.mpr hq, ite_false]
    by_cases h1 : ∃ (r₁ : ℕ) (ε₁ : ℕ → ℤ),
        (∀ j < r₁, |ε₁ j| ≤ 1) ∧ ∑ j ∈ Finset.range r₁, ε₁ j * (N (2 * j) : ℤ) = q
    · rcases h1 with ⟨r₁, ε₁, hε₁, hq₁⟩
      have h2 : ∫ y, fourier (-q) y ∂ν₂ = 0 :=
        integral_fourier_rieszMeasure_of_forall_ne a ha hN.odd_subseq fun r₂ ε₂ hε₂ hq₂ ↦
          hq (hq₁.symm.trans (hN.even_odd_signedSum_disjoint hε₁ hε₂ (hq₁.trans hq₂.symm)).1)
      rw [h2, mul_zero]
    · have h10 : ∫ x, fourier (-q) x ∂ν₁ = 0 :=
        integral_fourier_rieszMeasure_of_forall_ne a ha hN.even_subseq fun r₁ ε₁ hε₁ hq₁ ↦
          h1 ⟨r₁, ε₁, hε₁, hq₁⟩
      rw [h10, zero_mul]

private lemma nullSingletonClass_volume_addCircle :
    NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) := by
  refine ⟨fun x ↦ ?_⟩
  have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  have hpre : equivIoc (1 : ℝ) 0 ⁻¹' {equivIoc (1 : ℝ) 0 x} = {x} := by
    ext y; simp
  rw [← hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply, Set.image_singleton,
    Real.volume_singleton]

private lemma nullSingletonClass_of_map_add_prod_eq_volume
    {μ₁ μ₂ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ₂]
    (hconv : Measure.map (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2)
      (μ₁.prod μ₂) = volume)
    (hsing : μ₂ ⟂ₘ volume) : NullSingletonClass μ₁ := by
  rcases hsing with ⟨S, hS_meas, hμ₂S, hvolS⟩
  have hμ₂E : μ₂ Sᶜ = 1 := by
    rw [measure_compl hS_meas (measure_ne_top _ _), measure_univ, hμ₂S, tsub_zero]
  refine ⟨fun t₀ ↦ ?_⟩
  let T : Set (AddCircle (1 : ℝ)) := (fun t ↦ t + (-t₀)) ⁻¹' Sᶜ
  have hT_meas : MeasurableSet T := hS_meas.compl.preimage (measurable_id.add measurable_const)
  have hvolT : volume T = 0 := by rw [measure_preimage_add_right, hvolS]
  have hsub : ({t₀} : Set (AddCircle (1 : ℝ))) ×ˢ Sᶜ ⊆
      (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2) ⁻¹' T := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [Set.mem_singleton_iff] at hx; subst hx; simpa [T] using hy
  have hle : μ₁ {t₀} ≤ 0 :=
    calc μ₁ {t₀} = μ₁ {t₀} * μ₂ Sᶜ := by rw [hμ₂E, mul_one]
      _ = (μ₁.prod μ₂) ({t₀} ×ˢ Sᶜ) := (Measure.prod_prod _ _).symm
      _ ≤ (μ₁.prod μ₂) ((fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2) ⁻¹' T) :=
          measure_mono hsub
      _ = (Measure.map (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2)
            (μ₁.prod μ₂)) T := (Measure.map_apply continuous_add.measurable hT_meas).symm
      _ = 0 := by rw [hconv, hvolT]
  exact nonpos_iff_eq_zero.mp hle

private lemma rieszMeasure_zero_eq_volume {M : ℕ → ℕ} (hM : IsDissociatedFreq M) :
    (rieszMeasure 0 (by simp) M hM : Measure (AddCircle (1 : ℝ))) = volume := by
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [volume_addCircle_one_eq_haar]; infer_instance
  refine Measure.ext_of_fourierCoeff_eq fun q ↦ ?_
  rw [integral_fourier_volume]
  by_cases hq : q = 0
  · subst hq; simp
  · simp only [neg_ne_zero.mpr hq, ite_false]
    by_cases hrep : ∃ (r : ℕ) (ε : ℕ → ℤ),
        (∀ j < r, |ε j| ≤ 1) ∧ ∑ j ∈ Finset.range r, ε j * (M j : ℤ) = q
    · rcases hrep with ⟨r, ε, hε, hqr⟩
      rw [integral_fourier_rieszMeasure_of_eq 0 (by simp) hM hε hqr]
      have hpos : ∑ j ∈ Finset.range r, (ε j).natAbs ≠ 0 := fun hzero ↦ hq <| by
        rw [← hqr]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hzero) j hj), zero_mul]
      simp [zero_pow hpos]
    · exact integral_fourier_rieszMeasure_of_forall_ne 0 (by simp) hM fun r ε hε hqr ↦
        hrep ⟨r, ε, hε, hqr⟩

/-- The even-indexed subsequence Riesz measure has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_rieszMeasure_even (a : ℝ) (ha : |a| < 1)
    {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    NullSingletonClass
      (rieszMeasure a ha (fun j ↦ N (2 * j)) hN.even_subseq : Measure (AddCircle (1 : ℝ))) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [rieszMeasure_zero_eq_volume hN.even_subseq]
    exact nullSingletonClass_volume_addCircle
  · exact nullSingletonClass_of_map_add_prod_eq_volume
      (map_add_prod_rieszMeasure_even_odd_eq_volume a ha hN)
      (mutuallySingular_rieszMeasure_volume ha0 ha hN.odd_subseq)

/-- The odd-indexed subsequence Riesz measure has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_rieszMeasure_odd (a : ℝ) (ha : |a| < 1)
    {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    NullSingletonClass
      (rieszMeasure a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq : Measure (AddCircle (1 : ℝ))) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [rieszMeasure_zero_eq_volume hN.odd_subseq]
    exact nullSingletonClass_volume_addCircle
  · have hswap : Measure.map (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2)
        ((rieszMeasure a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq : Measure _).prod
          (rieszMeasure a ha (fun j ↦ N (2 * j)) hN.even_subseq : Measure _)) = volume := by
      have hcomm : (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2) =
          (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 + p.2) ∘ Prod.swap :=
        funext fun p ↦ add_comm p.1 p.2
      rw [hcomm, ← Measure.map_map continuous_add.measurable measurable_swap, Measure.prod_swap]
      exact map_add_prod_rieszMeasure_even_odd_eq_volume a ha hN
    exact nullSingletonClass_of_map_add_prod_eq_volume hswap
      (mutuallySingular_rieszMeasure_volume ha0 ha hN.even_subseq)

/-- Canonical inclusion of `Set.Ioo (0 : ℝ) 1` into `AddCircle (1 : ℝ)`. -/
@[expose] def coeIooAddCircle (x : Set.Ioo (0 : ℝ) 1) : AddCircle (1 : ℝ) :=
  (x.1 : AddCircle (1 : ℝ))

@[simp, grind =]
theorem coeIooAddCircle_apply (x : Set.Ioo (0 : ℝ) 1) :
    coeIooAddCircle x = (x.1 : AddCircle (1 : ℝ)) := rfl

/-- The image of `coeIooAddCircle` is the complement of `{0}` in `AddCircle (1 : ℝ)`. -/
theorem range_coeIooAddCircle :
    Set.range coeIooAddCircle = ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ)))ᶜ := by
  ext t
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx0, hx1⟩, rfl⟩ h0
    rcases (QuotientAddGroup.eq_zero_iff x).mp h0 with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk.symm ▸ hx0
    have hk1 : k < 1 := by exact_mod_cast hk.symm ▸ hx1
    omega
  · intro ht
    let y := equivIco (1 : ℝ) 0 t
    have hy_ne : y.1 ≠ 0 := fun h0 ↦ ht <| by
      rw [← (equivIco (1 : ℝ) 0).symm_apply_apply t]
      change (y.1 : AddCircle (1 : ℝ)) = 0; rw [h0]; rfl
    exact ⟨⟨y.1, lt_of_le_of_ne y.2.1 hy_ne.symm, by simpa using y.2.2⟩,
      (equivIco (1 : ℝ) 0).symm_apply_apply t⟩

/-- `coeIooAddCircle` is a measurable embedding of `Set.Ioo (0 : ℝ) 1` into `AddCircle (1 : ℝ)`. -/
theorem measurableEmbedding_coeIooAddCircle : MeasurableEmbedding coeIooAddCircle := by
  let emb : Set.Ioo (0 : ℝ) 1 → Set.Ico (0 : ℝ) (0 + 1) :=
    fun x ↦ ⟨x.1, ⟨x.2.1.le, by simpa using x.2.2⟩⟩
  rw [show coeIooAddCircle = (AddCircle.measurableEquivIco (1 : ℝ) 0).symm ∘ emb from
    funext fun _ ↦ rfl]
  refine (AddCircle.measurableEquivIco (1 : ℝ) 0).symm.measurableEmbedding.comp
    ⟨fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : Set.Ico (0 : ℝ) (0 + 1) ↦ z.1) hxy),
      measurable_subtype_coe.subtype_mk, fun s hs ↦ ?_⟩
  have hpre : emb '' s = (Subtype.val : Set.Ico (0 : ℝ) (0 + 1) → ℝ) ⁻¹'
      ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' s) := by
    ext ⟨y, hy⟩; simp only [Set.mem_image, Set.mem_preimage, emb]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩⟩
  rw [hpre]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hs).preimage
    measurable_subtype_coe

/-- Pulling back `volume` on `AddCircle (1 : ℝ)` along `coeIooAddCircle` recovers Lebesgue
measure `volume.comap Subtype.val` on `Set.Ioo (0 : ℝ) 1`. -/
theorem comap_coeIooAddCircle_volume :
    Measure.comap coeIooAddCircle (volume : Measure (AddCircle (1 : ℝ))) =
      volume.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := by
  ext s hs
  rw [measurableEmbedding_coeIooAddCircle.comap_apply,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
    ← (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq,
    Measure.map_apply AddCircle.measurable_mk'
      (measurableEmbedding_coeIooAddCircle.measurableSet_image.mpr hs),
    Measure.restrict_apply
      ((measurableEmbedding_coeIooAddCircle.measurableSet_image.mpr hs).preimage
        AddCircle.measurable_mk')]
  congr 1; ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioc, zero_add]
  refine ⟨?_, fun ⟨y, hy, hx⟩ ↦ hx ▸ ⟨⟨y, hy, rfl⟩, y.2.1, y.2.2.le⟩⟩
  rintro ⟨⟨y, hy, hyx⟩, hx0, hx1⟩
  have hx_lt : x < 1 := by
    by_contra hge
    have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hge); subst hx_eq
    have hmem : (0 : AddCircle (1 : ℝ)) ∈ Set.range coeIooAddCircle :=
      ⟨y, hyx.trans ((QuotientAddGroup.eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩)⟩
    rw [range_coeIooAddCircle] at hmem; exact hmem rfl
  have h1 := equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨y.2.1.le, by simpa using y.2.2⟩
  have h2 := equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨hx0.le, by simpa using hx_lt⟩
  have heq : equivIco (1 : ℝ) 0 (y.1 : AddCircle (1 : ℝ)) =
      equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) := by rw [← coeIooAddCircle_apply, hyx]
  rw [h1, h2] at heq
  exact ⟨y, hy, congrArg Subtype.val heq⟩

/-- The Riesz measure transported to `Set.Ioo (0 : ℝ) 1` via `coeIooAddCircle`. -/
@[expose] noncomputable def rieszMeasureIoo (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ)
    (hM : IsDissociatedFreq M) : Measure (Set.Ioo (0 : ℝ) 1) :=
  Measure.comap coeIooAddCircle (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ)))

theorem rieszMeasureIoo_def (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ) (hM : IsDissociatedFreq M) :
    rieszMeasureIoo a ha M hM =
      Measure.comap coeIooAddCircle (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ))) := rfl

@[simp, grind =]
theorem rieszMeasureIoo_apply (a : ℝ) (ha : |a| < 1) (M : ℕ → ℕ) (hM : IsDissociatedFreq M)
    (s : Set (Set.Ioo (0 : ℝ) 1)) :
    rieszMeasureIoo a ha M hM s =
      (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ))) (coeIooAddCircle '' s) :=
  measurableEmbedding_coeIooAddCircle.comap_apply _ _

/-- When `rieszMeasure` is atomless, `rieszMeasureIoo` is a probability measure. -/
theorem isProbabilityMeasure_rieszMeasureIoo (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M)
    [NullSingletonClass (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ)))] :
    IsProbabilityMeasure (rieszMeasureIoo a ha M hM) :=
  ⟨by rw [rieszMeasureIoo_apply, Set.image_univ, range_coeIooAddCircle,
      measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, measure_singleton, tsub_zero]⟩

/-- When `rieszMeasure` is atomless, `rieszMeasureIoo` is also atomless. -/
theorem nullSingletonClass_rieszMeasureIoo (a : ℝ) (ha : |a| < 1) {M : ℕ → ℕ}
    (hM : IsDissociatedFreq M)
    [NullSingletonClass (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ)))] :
    NullSingletonClass (rieszMeasureIoo a ha M hM) :=
  ⟨fun x ↦ by rw [rieszMeasureIoo_apply, Set.image_singleton, measure_singleton]⟩

/-- For nonzero `a` with `|a| < 1`, `rieszMeasureIoo` is mutually singular with respect to
Lebesgue measure `volume.comap Subtype.val` on `Set.Ioo (0 : ℝ) 1`. -/
theorem mutuallySingular_rieszMeasureIoo_volume {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M) :
    rieszMeasureIoo a ha M hM ⟂ₘ volume.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := by
  rcases mutuallySingular_rieszMeasure_volume ha₀ ha hM with ⟨S, hS, hνS, hvolS⟩
  refine ⟨coeIooAddCircle ⁻¹' S, hS.preimage measurableEmbedding_coeIooAddCircle.measurable, ?_, ?_⟩
  · rw [rieszMeasureIoo_apply]; exact measure_mono_null (Set.image_preimage_subset _ _) hνS
  · rw [← comap_coeIooAddCircle_volume, measurableEmbedding_coeIooAddCircle.comap_apply,
      ← Set.preimage_compl]
    exact measure_mono_null (Set.image_preimage_subset _ _) hvolS

private lemma rieszCarrierSet_preimage_props {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| < 1)
    {M : ℕ → ℕ} (hM : IsDissociatedFreq M)
    [NullSingletonClass (rieszMeasure a ha M hM : Measure (AddCircle (1 : ℝ)))] :
    let A : Set (Set.Ioo (0 : ℝ) 1) := coeIooAddCircle ⁻¹' rieszCarrierSet a M
    MeasurableSet A ∧
      volume ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' A) = 0 ∧
      rieszMeasureIoo a ha M hM A = 1 := by
  intro A
  refine ⟨(measurableSet_rieszCarrierSet a M).preimage
      measurableEmbedding_coeIooAddCircle.measurable, ?_, ?_⟩
  · rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
      ← comap_coeIooAddCircle_volume, measurableEmbedding_coeIooAddCircle.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) (volume_rieszCarrierSet ha₀ hM)
  · rw [rieszMeasureIoo_apply, Set.image_preimage_eq_inter_range, range_coeIooAddCircle,
      ← Set.sdiff_eq, measure_sdiff_null (measure_singleton (0 : AddCircle (1 : ℝ)))]
    exact rieszMeasure_rieszCarrierSet a ha hM

/-- Existence of Borel Lebesgue-null carrier sets `A, B ⊆ Set.Ioo (0 : ℝ) 1` carrying the
even-subsequence and odd-subsequence Riesz measures and their product measure with full mass `1`. -/
theorem exists_rieszCarrierSets_Ioo {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| < 1)
    {N : ℕ → ℕ} (hN : IsDissociatedFreq N) :
    let ν₁ := rieszMeasureIoo a ha (fun j ↦ N (2 * j)) hN.even_subseq
    let ν₂ := rieszMeasureIoo a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq
    ∃ A B : Set (Set.Ioo (0 : ℝ) 1),
      MeasurableSet A ∧ MeasurableSet B ∧
      volume ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' A) = 0 ∧
      volume ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' B) = 0 ∧
      ν₁ A = 1 ∧ ν₂ B = 1 ∧ (ν₁.prod ν₂) (A ×ˢ B) = 1 := by
  intro ν₁ ν₂
  have : NullSingletonClass
      (rieszMeasure a ha (fun j ↦ N (2 * j)) hN.even_subseq : Measure (AddCircle (1 : ℝ))) :=
    nullSingletonClass_rieszMeasure_even a ha hN
  have : NullSingletonClass
      (rieszMeasure a ha (fun j ↦ N (2 * j + 1)) hN.odd_subseq : Measure (AddCircle (1 : ℝ))) :=
    nullSingletonClass_rieszMeasure_odd a ha hN
  have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_rieszMeasureIoo a ha hN.even_subseq
  have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_rieszMeasureIoo a ha hN.odd_subseq
  obtain ⟨hA, hvolA, hν₁A⟩ := rieszCarrierSet_preimage_props ha₀ ha hN.even_subseq
  obtain ⟨hB, hvolB, hν₂B⟩ := rieszCarrierSet_preimage_props ha₀ ha hN.odd_subseq
  refine ⟨_, _, hA, hB, hvolA, hvolB, hν₁A, hν₂B, ?_⟩
  rw [Measure.prod_prod, hν₁A, hν₂B, one_mul]

end AddCircle
