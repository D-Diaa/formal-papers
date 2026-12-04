module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sphere Shaping Alphabets, Partial Energy Trellis Constraints, and 1D Empirical Moments

This module develops the combinatorial and algebraic foundations of enumerative sphere shaping
(ESS) and multi-dimensional block-band sphere shaping over odd-amplitude PAM/ASK constellations:

1. **Odd-amplitude alphabets** (`PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet`):
   the $K$-ary unipolar odd-integer constellation $\{1, 3, \dots, 2K - 1\}$, with membership,
   cardinality, positivity, parity, range, monotonicity, and $4$-PAM specialization
   `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet_four`.
2. **Partial energy on infinite and finite sequences**
   (`PaperLib.InformationTheory.SphereShaping.partialEnergy`,
   `PaperLib.InformationTheory.SphereShaping.finPartialEnergy`):
   prefix squared-amplitude sums $e_n(w) = \sum_{k < n} w_k^2$, recurrence and stabilization laws,
   monotonicity, unit-step growth for positive alphabets, and the congruence
   $e_n(w) \equiv n \pmod{8}$ ($e_n(w) = n + 8L$) for odd-amplitude sequences.
3. **Energy-shaped, ESS, and block-band codebooks**
   (`PaperLib.InformationTheory.SphereShaping.energyShapedCodebook`,
   `PaperLib.InformationTheory.SphereShaping.essStatePred`,
   `PaperLib.InformationTheory.SphereShaping.essCodebook`,
   `PaperLib.InformationTheory.SphereShaping.blockBandStatePred`,
   `PaperLib.InformationTheory.SphereShaping.blockBandCodebook`):
   finite product codebooks filtered by prefix energy constraints, predicate-implication subset
   and cardinality bounds, endpoint collapse for conventional ESS, and multi-dimensional block-band
   energy sandwiches at block boundaries $n = d \cdot i$.
4. **Empirical 1D moments and permutation invariance**
   (`PaperLib.InformationTheory.SphereShaping.seqAvgEnergy`,
   `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude`,
   `PaperLib.InformationTheory.SphereShaping.seqAmplitudeCentralMoment`,
   `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance`):
   average energy, mean amplitude, $r$-th central amplitude moments, and energy variance on
   `Fin N → ℕ`, together with invariance under coordinate permutations
   $\pi \in \mathfrak{S}_N$ and a $4$-dimensional block-band separation witness of length $8$.

## Main declarations

* `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet`,
  `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet_def`,
  `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet_zero`,
  `PaperLib.InformationTheory.SphereShaping.mem_oddAmplitudeAlphabet_iff`,
  `PaperLib.InformationTheory.SphereShaping.mem_oddAmplitudeAlphabet_iff_odd_and_lt`,
  `PaperLib.InformationTheory.SphereShaping.card_oddAmplitudeAlphabet`,
  `PaperLib.InformationTheory.SphereShaping.pos_of_mem_oddAmplitudeAlphabet`,
  `PaperLib.InformationTheory.SphereShaping.odd_of_mem_oddAmplitudeAlphabet`,
  `PaperLib.InformationTheory.SphereShaping.lt_two_mul_of_mem_oddAmplitudeAlphabet`,
  `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet_mono`,
  `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet_four`.
* `PaperLib.InformationTheory.SphereShaping.partialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.partialEnergy_def`,
  `PaperLib.InformationTheory.SphereShaping.partialEnergy_zero`,
  `PaperLib.InformationTheory.SphereShaping.partialEnergy_succ`,
  `PaperLib.InformationTheory.SphereShaping.partialEnergy_mono`,
  `PaperLib.InformationTheory.SphereShaping.partialEnergy_mod_eight_of_odd`,
  `PaperLib.InformationTheory.SphereShaping.le_partialEnergy_of_odd`,
  `PaperLib.InformationTheory.SphereShaping.exists_eq_add_eight_mul_of_odd`.
* `PaperLib.InformationTheory.SphereShaping.finPartialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_def`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_zero`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_succ`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_succ_eq_ite`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_of_le`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_self`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_mono`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_le_total`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_add_le_of_pos`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_mod_eight_of_odd`,
  `PaperLib.InformationTheory.SphereShaping.le_finPartialEnergy_of_odd`,
  `PaperLib.InformationTheory.SphereShaping.exists_finPartialEnergy_eq_add_eight_mul_of_odd`.
* `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook_def`,
  `PaperLib.InformationTheory.SphereShaping.mem_energyShapedCodebook_iff`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook_subset_of_imp`,
  `PaperLib.InformationTheory.SphereShaping.card_energyShapedCodebook_le_of_imp`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook_subset_of_imp_le`,
  `PaperLib.InformationTheory.SphereShaping.card_energyShapedCodebook_le_of_imp_le`,
  `PaperLib.InformationTheory.SphereShaping.energyShapedCodebook_subset_of_subset`.
* `PaperLib.InformationTheory.SphereShaping.essStatePred`,
  `PaperLib.InformationTheory.SphereShaping.essStatePred_def`,
  `PaperLib.InformationTheory.SphereShaping.essStatePred_iff`,
  `PaperLib.InformationTheory.SphereShaping.instDecidableRelEssStatePred`,
  `PaperLib.InformationTheory.SphereShaping.essCodebook`,
  `PaperLib.InformationTheory.SphereShaping.essCodebook_def`,
  `PaperLib.InformationTheory.SphereShaping.mem_essCodebook_iff`,
  `PaperLib.InformationTheory.SphereShaping.essCodebook_mono_energy`,
  `PaperLib.InformationTheory.SphereShaping.card_essCodebook_le_pow`.
* `PaperLib.InformationTheory.SphereShaping.blockBandStatePred`,
  `PaperLib.InformationTheory.SphereShaping.blockBandStatePred_def`,
  `PaperLib.InformationTheory.SphereShaping.blockBandStatePred_iff`,
  `PaperLib.InformationTheory.SphereShaping.instDecidableRelBlockBandStatePred`,
  `PaperLib.InformationTheory.SphereShaping.blockBandCodebook`,
  `PaperLib.InformationTheory.SphereShaping.blockBandCodebook_def`,
  `PaperLib.InformationTheory.SphereShaping.mem_blockBandCodebook_iff`,
  `PaperLib.InformationTheory.SphereShaping.blockBandCodebook_subset_essCodebook`,
  `PaperLib.InformationTheory.SphereShaping.card_blockBandCodebook_le_essCodebook`,
  `PaperLib.InformationTheory.SphereShaping.finPartialEnergy_sandwiched_of_mem_blockBand`,
  `PaperLib.InformationTheory.SphereShaping.mem_blockBandCodebook_iff_of_pos`.
* `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy`,
  `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy_def`,
  `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude`,
  `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude_def`,
  `PaperLib.InformationTheory.SphereShaping.seqAmplitudeCentralMoment`,
  `PaperLib.InformationTheory.SphereShaping.seqAmplitudeCentralMoment_def`,
  `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance`,
  `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance_def`,
  `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy_comp_perm`,
  `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude_comp_perm`,
  `PaperLib.InformationTheory.SphereShaping.seqAmplitudeCentralMoment_comp_perm`,
  `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance_comp_perm`,
  `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy_nonneg`,
  `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude_nonneg`,
  `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance_nonneg`,
  `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy_eq_finPartialEnergy`,
  `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance_eq_avg_fourth_sub_sq`,
  `PaperLib.InformationTheory.SphereShaping.essAlternatingWitness`,
  `PaperLib.InformationTheory.SphereShaping.essClusteredWitness`,
  `PaperLib.InformationTheory.SphereShaping.essWitnessPerm`,
  `PaperLib.InformationTheory.SphereShaping.essClusteredWitness_eq_comp_perm`,
  `PaperLib.InformationTheory.SphereShaping.essAlternatingWitness_mem_blockBand`,
  `PaperLib.InformationTheory.SphereShaping.essClusteredWitness_mem_ess`,
  `PaperLib.InformationTheory.SphereShaping.essClusteredWitness_notMem_blockBand`.
-/

public section

namespace PaperLib.InformationTheory.SphereShaping

/-! ### 1. Odd-Amplitude Alphabets -/

section OddAlphabet

/-- The $K$-ary unipolar odd-amplitude alphabet $\{1, 3, \dots, 2K - 1\}$ as a `Finset ℕ`. -/
@[expose]
def oddAmplitudeAlphabet (K : ℕ) : Finset ℕ :=
  (Finset.range K).image (fun j ↦ 2 * j + 1)

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet`. -/
theorem oddAmplitudeAlphabet_def (K : ℕ) :
    oddAmplitudeAlphabet K = (Finset.range K).image (fun j ↦ 2 * j + 1) :=
  rfl

/-- For `K = 0`, the odd-amplitude alphabet `oddAmplitudeAlphabet 0` is empty. -/
@[simp, grind =]
theorem oddAmplitudeAlphabet_zero : oddAmplitudeAlphabet 0 = ∅ :=
  rfl

/-- Membership characterization of
`PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet`. -/
@[grind =]
theorem mem_oddAmplitudeAlphabet_iff {K a : ℕ} :
    a ∈ oddAmplitudeAlphabet K ↔ ∃ j < K, 2 * j + 1 = a := by
  simp [oddAmplitudeAlphabet_def]

/-- Parity-and-range characterization of membership in
`PaperLib.InformationTheory.SphereShaping.oddAmplitudeAlphabet`. -/
theorem mem_oddAmplitudeAlphabet_iff_odd_and_lt {K a : ℕ} :
    a ∈ oddAmplitudeAlphabet K ↔ Odd a ∧ a < 2 * K := by
  rw [mem_oddAmplitudeAlphabet_iff]
  refine ⟨fun ⟨j, _hj, ha⟩ ↦ ⟨⟨j, by omega⟩, by omega⟩,
    fun ⟨⟨j, ha⟩, _hj⟩ ↦ ⟨j, by omega, by omega⟩⟩

/-- The $K$-ary odd-amplitude alphabet `oddAmplitudeAlphabet K` has cardinality `K`. -/
@[simp, grind =]
theorem card_oddAmplitudeAlphabet (K : ℕ) : (oddAmplitudeAlphabet K).card = K := by
  rw [oddAmplitudeAlphabet_def, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by omega),
    Finset.card_range]

/-- Every element of `oddAmplitudeAlphabet K` is strictly positive. -/
theorem pos_of_mem_oddAmplitudeAlphabet {K a : ℕ} (ha : a ∈ oddAmplitudeAlphabet K) :
    0 < a := by
  obtain ⟨j, -, rfl⟩ := mem_oddAmplitudeAlphabet_iff.mp ha
  omega

/-- Every element of `oddAmplitudeAlphabet K` is odd. -/
theorem odd_of_mem_oddAmplitudeAlphabet {K a : ℕ} (ha : a ∈ oddAmplitudeAlphabet K) :
    Odd a := by
  obtain ⟨j, -, rfl⟩ := mem_oddAmplitudeAlphabet_iff.mp ha
  exact ⟨j, by ring⟩

/-- Every element of `oddAmplitudeAlphabet K` is strictly bounded above by `2 * K`. -/
theorem lt_two_mul_of_mem_oddAmplitudeAlphabet {K a : ℕ} (ha : a ∈ oddAmplitudeAlphabet K) :
    a < 2 * K := by
  obtain ⟨j, hj, rfl⟩ := mem_oddAmplitudeAlphabet_iff.mp ha
  omega

/-- Monotonicity of `oddAmplitudeAlphabet` with respect to the constellation size `K`. -/
theorem oddAmplitudeAlphabet_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    oddAmplitudeAlphabet K₁ ⊆ oddAmplitudeAlphabet K₂ := by
  rw [oddAmplitudeAlphabet_def, oddAmplitudeAlphabet_def]
  exact Finset.image_subset_image (Finset.range_mono h)

/-- Concrete $4$-amplitude unipolar ASK/PAM alphabet `{1, 3, 5, 7}`. -/
theorem oddAmplitudeAlphabet_four : oddAmplitudeAlphabet 4 = {1, 3, 5, 7} := by
  rw [oddAmplitudeAlphabet_def]
  decide

end OddAlphabet

/-! ### 2. Partial Energy on Infinite and Finite Sequences -/

section PartialEnergy

private lemma sq_mod_eight_of_odd {a : ℕ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨j, rfl⟩ := ha
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h : (2 * (m + m) + 1) ^ 2 = 8 * (m * (2 * m + 1)) + 1 := by ring
    omega
  · have h : (2 * (2 * m + 1) + 1) ^ 2 = 8 * ((m + 1) * (2 * m + 1)) + 1 := by ring
    omega

/-- Accumulated squared amplitude `∑ k ∈ Finset.range n, (w k) ^ 2` along `w : ℕ → ℕ`. -/
@[expose]
def partialEnergy (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (w k) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.partialEnergy`. -/
theorem partialEnergy_def (w : ℕ → ℕ) (n : ℕ) :
    partialEnergy w n = ∑ k ∈ Finset.range n, (w k) ^ 2 :=
  rfl

/-- At stage `n = 0`, the partial energy of any sequence is `0`. -/
@[simp, grind =]
theorem partialEnergy_zero (w : ℕ → ℕ) : partialEnergy w 0 = 0 := by
  simp [partialEnergy_def]

/-- One-step recurrence for `partialEnergy` along `w : ℕ → ℕ`. -/
@[simp, grind =]
theorem partialEnergy_succ (w : ℕ → ℕ) (n : ℕ) :
    partialEnergy w (n + 1) = partialEnergy w n + (w n) ^ 2 := by
  rw [partialEnergy_def, Finset.sum_range_succ, partialEnergy_def]

/-- `partialEnergy w` is monotone nondecreasing in the prefix length `n`. -/
theorem partialEnergy_mono {w : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    partialEnergy w m ≤ partialEnergy w n := by
  rw [partialEnergy_def, partialEnergy_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- For an odd-amplitude prefix `∀ k < n, Odd (w k)`, the partial energy satisfies
`partialEnergy w n ≡ n [MOD 8]`. -/
theorem partialEnergy_mod_eight_of_odd {w : ℕ → ℕ} {n : ℕ} (hw : ∀ k < n, Odd (w k)) :
    partialEnergy w n % 8 = n % 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmod := sq_mod_eight_of_odd (hw n (Nat.lt_succ_self n))
    have ihn := ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    rw [partialEnergy_succ]
    omega

/-- Every odd-amplitude prefix of length `n` has partial energy at least `n`. -/
theorem le_partialEnergy_of_odd {w : ℕ → ℕ} {n : ℕ} (hw : ∀ k < n, Odd (w k)) :
    n ≤ partialEnergy w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, hj⟩ := hw n (Nat.lt_succ_self n)
    have hsq : 1 ≤ (w n) ^ 2 := by rw [hj]; nlinarith
    have ihn := ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    rw [partialEnergy_succ]
    omega

/-- Trellis row decomposition: for an odd-amplitude prefix `∀ k < n, Odd (w k)`, there exists
`L : ℕ` such that `partialEnergy w n = n + 8 * L`. -/
theorem exists_eq_add_eight_mul_of_odd {w : ℕ → ℕ} {n : ℕ} (hw : ∀ k < n, Odd (w k)) :
    ∃ L, partialEnergy w n = n + 8 * L := by
  have hmod := partialEnergy_mod_eight_of_odd hw
  have hle := le_partialEnergy_of_odd hw
  exact ⟨(partialEnergy w n - n) / 8, by omega⟩

/-- Prefix squared-amplitude energy `∑ k : Fin N, if (k : ℕ) < n then (w k) ^ 2 else 0` of a
finite sequence `w : Fin N → ℕ`. -/
@[expose]
def finPartialEnergy {N : ℕ} (w : Fin N → ℕ) (n : ℕ) : ℕ :=
  ∑ k : Fin N, if (k : ℕ) < n then (w k) ^ 2 else 0

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.finPartialEnergy`. -/
theorem finPartialEnergy_def {N : ℕ} (w : Fin N → ℕ) (n : ℕ) :
    finPartialEnergy w n = ∑ k : Fin N, if (k : ℕ) < n then (w k) ^ 2 else 0 :=
  rfl

/-- At stage `n = 0`, the finite-sequence partial energy is `0`. -/
@[simp, grind =]
theorem finPartialEnergy_zero {N : ℕ} (w : Fin N → ℕ) : finPartialEnergy w 0 = 0 := by
  simp [finPartialEnergy_def]

/-- One-step recurrence for `finPartialEnergy` at stage `n < N`. -/
theorem finPartialEnergy_succ {N : ℕ} (w : Fin N → ℕ) {n : ℕ} (hn : n < N) :
    finPartialEnergy w (n + 1) = finPartialEnergy w n + (w ⟨n, hn⟩) ^ 2 := by
  let f₁ : Fin N → ℕ := fun k ↦ if (k : ℕ) < n + 1 then (w k) ^ 2 else 0
  let f₂ : Fin N → ℕ := fun k ↦ if (k : ℕ) < n then (w k) ^ 2 else 0
  change ∑ k : Fin N, f₁ k = (∑ k : Fin N, f₂ k) + (w ⟨n, hn⟩) ^ 2
  rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ ⟨n, hn⟩),
    ← Finset.add_sum_erase Finset.univ f₂ (Finset.mem_univ ⟨n, hn⟩)]
  have hf₁ : f₁ ⟨n, hn⟩ = (w ⟨n, hn⟩) ^ 2 := by simp [f₁]
  have hf₂ : f₂ ⟨n, hn⟩ = 0 := by simp [f₂]
  rw [hf₁, hf₂, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : (k : ℕ) ≠ n := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : (k : ℕ) < n + 1 ↔ (k : ℕ) < n := by omega
  simp [f₁, f₂, hiff]

/-- Unconditional one-step recurrence for `finPartialEnergy`. -/
theorem finPartialEnergy_succ_eq_ite {N : ℕ} (w : Fin N → ℕ) (n : ℕ) :
    finPartialEnergy w (n + 1) =
      finPartialEnergy w n + if h : n < N then (w ⟨n, h⟩) ^ 2 else 0 := by
  split_ifs with hn
  · exact finPartialEnergy_succ w hn
  · rw [finPartialEnergy_def, finPartialEnergy_def, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) < N := k.isLt
    have hiff : (k : ℕ) < n + 1 ↔ (k : ℕ) < n := by omega
    simp [hiff]

/-- Once `N ≤ n`, `finPartialEnergy w n` equals the total energy `∑ k : Fin N, (w k) ^ 2`. -/
theorem finPartialEnergy_of_le {N : ℕ} (w : Fin N → ℕ) {n : ℕ} (hn : N ≤ n) :
    finPartialEnergy w n = ∑ k : Fin N, (w k) ^ 2 := by
  rw [finPartialEnergy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rfl
  · exact absurd (lt_of_lt_of_le k.isLt hn) hk

/-- At `n = N`, `finPartialEnergy w N` equals the total sequence energy `∑ k : Fin N, (w k) ^ 2`. -/
@[simp, grind =]
theorem finPartialEnergy_self {N : ℕ} (w : Fin N → ℕ) :
    finPartialEnergy w N = ∑ k : Fin N, (w k) ^ 2 :=
  finPartialEnergy_of_le w le_rfl

/-- `finPartialEnergy w` is monotone nondecreasing in `n`. -/
theorem finPartialEnergy_mono {N : ℕ} {w : Fin N → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    finPartialEnergy w m ≤ finPartialEnergy w n := by
  rw [finPartialEnergy_def, finPartialEnergy_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hkm hkn hkn
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le hkm hmn) hkn
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every prefix energy `finPartialEnergy w n` is bounded above by the total sequence energy. -/
theorem finPartialEnergy_le_total {N : ℕ} (w : Fin N → ℕ) (n : ℕ) :
    finPartialEnergy w n ≤ ∑ k : Fin N, (w k) ^ 2 := by
  rw [← finPartialEnergy_self w]
  rcases le_total n N with hnN | hNn
  · exact finPartialEnergy_mono hnN
  · rw [finPartialEnergy_of_le w hNn, finPartialEnergy_self]

/-- Strict-positivity lower bound on prefix energy growth: if `∀ k, 0 < w k`, `m ≤ n`, and
`n ≤ N`, then `finPartialEnergy w m + (n - m) ≤ finPartialEnergy w n`. -/
theorem finPartialEnergy_add_le_of_pos {N : ℕ} {w : Fin N → ℕ} (hw : ∀ k, 0 < w k)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N) :
    finPartialEnergy w m + (n - m) ≤ finPartialEnergy w n := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ m ≤ (k : ℕ) ∧ (k : ℕ) < n
  have hcard : s.card = n - m := by
    rw [← Nat.card_Ico m n]
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr hk
    · obtain ⟨hmj, hjn⟩ := Finset.mem_Ico.mp hj
      refine ⟨⟨j, lt_of_lt_of_le hjn hn⟩, ?_, rfl⟩
      simp [s, hmj, hjn]
  have hsum_s : s.card = ∑ k : Fin N, if m ≤ (k : ℕ) ∧ (k : ℕ) < n then 1 else 0 :=
    Finset.card_filter _ _
  rw [← hcard, hsum_s, finPartialEnergy_def, finPartialEnergy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hwk : 1 ≤ (w k) ^ 2 := by
    have hk0 : 1 ≤ w k := hw k
    nlinarith
  split_ifs <;> omega

private lemma finPartialEnergy_eq_partialEnergy {N : ℕ} (w : Fin N → ℕ) (n : ℕ) :
    finPartialEnergy w n =
      partialEnergy (fun k ↦ if h : k < N then w ⟨k, h⟩ else 0) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finPartialEnergy_succ_eq_ite, partialEnergy_succ, ih]
    split_ifs <;> simp

/-- For an odd-amplitude sequence `w : Fin N → ℕ` and `n ≤ N`,
`finPartialEnergy w n ≡ n [MOD 8]`. -/
theorem finPartialEnergy_mod_eight_of_odd {N : ℕ} {w : Fin N → ℕ} (hw : ∀ k, Odd (w k))
    {n : ℕ} (hn : n ≤ N) : finPartialEnergy w n % 8 = n % 8 := by
  rw [finPartialEnergy_eq_partialEnergy]
  refine partialEnergy_mod_eight_of_odd fun k hk ↦ ?_
  have hkN : k < N := lt_of_lt_of_le hk hn
  simp [hkN, hw ⟨k, hkN⟩]

/-- For an odd-amplitude sequence `w : Fin N → ℕ` and `n ≤ N`, `n ≤ finPartialEnergy w n`. -/
theorem le_finPartialEnergy_of_odd {N : ℕ} {w : Fin N → ℕ} (hw : ∀ k, Odd (w k))
    {n : ℕ} (hn : n ≤ N) : n ≤ finPartialEnergy w n := by
  rw [finPartialEnergy_eq_partialEnergy]
  refine le_partialEnergy_of_odd fun k hk ↦ ?_
  have hkN : k < N := lt_of_lt_of_le hk hn
  simp [hkN, hw ⟨k, hkN⟩]

/-- Trellis row decomposition for finite odd-amplitude sequences: for `n ≤ N`, there exists
`L : ℕ` such that `finPartialEnergy w n = n + 8 * L`. -/
theorem exists_finPartialEnergy_eq_add_eight_mul_of_odd {N : ℕ} {w : Fin N → ℕ}
    (hw : ∀ k, Odd (w k)) {n : ℕ} (hn : n ≤ N) :
    ∃ L, finPartialEnergy w n = n + 8 * L := by
  have hmod := finPartialEnergy_mod_eight_of_odd hw hn
  have hle := le_finPartialEnergy_of_odd hw hn
  exact ⟨(finPartialEnergy w n - n) / 8, by omega⟩

end PartialEnergy

/-! ### 3. Energy-Shaped, ESS, and Block-Band Codebooks -/

section Codebooks

/-- Codebook of length-`N` sequences over alphabet `A : Finset ℕ` whose prefix energies satisfy
`P n (finPartialEnergy w n)` at every stage `n : Fin (N + 1)`. -/
@[expose]
def energyShapedCodebook (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ A).filter fun w ↦
    ∀ n : Fin (N + 1), P n (finPartialEnergy w n)

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.energyShapedCodebook`. -/
theorem energyShapedCodebook_def (A : Finset ℕ) (N : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    energyShapedCodebook A N P =
      (Fintype.piFinset fun _ : Fin N ↦ A).filter fun w ↦
        ∀ n : Fin (N + 1), P n (finPartialEnergy w n) :=
  rfl

/-- Membership characterization of
`PaperLib.InformationTheory.SphereShaping.energyShapedCodebook`. -/
@[grind =]
theorem mem_energyShapedCodebook_iff {A : Finset ℕ} {N : ℕ} {P : ℕ → ℕ → Prop}
    [DecidableRel P] {w : Fin N → ℕ} :
    w ∈ energyShapedCodebook A N P ↔
      (∀ k, w k ∈ A) ∧ ∀ n : Fin (N + 1), P n (finPartialEnergy w n) := by
  simp [energyShapedCodebook_def]

/-- Stage-bounded implication shrinks `energyShapedCodebook`. -/
theorem energyShapedCodebook_subset_of_imp_le {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ n ≤ N, ∀ e, P n e → Q n e) :
    energyShapedCodebook A N P ⊆ energyShapedCodebook A N Q := by
  intro w hw
  rw [mem_energyShapedCodebook_iff] at hw ⊢
  exact ⟨hw.1, fun n ↦ hPQ n (Nat.le_of_lt_succ n.isLt) (finPartialEnergy w n) (hw.2 n)⟩

/-- Stage-bounded implication reduces `energyShapedCodebook` cardinality. -/
theorem card_energyShapedCodebook_le_of_imp_le {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ n ≤ N, ∀ e, P n e → Q n e) :
    (energyShapedCodebook A N P).card ≤ (energyShapedCodebook A N Q).card :=
  Finset.card_le_card (energyShapedCodebook_subset_of_imp_le hPQ)

/-- Pointwise strengthening of the state predicate shrinks `energyShapedCodebook`. -/
theorem energyShapedCodebook_subset_of_imp {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ n e, P n e → Q n e) :
    energyShapedCodebook A N P ⊆ energyShapedCodebook A N Q :=
  energyShapedCodebook_subset_of_imp_le fun n _ ↦ hPQ n

/-- Pointwise strengthening of the state predicate reduces `energyShapedCodebook` cardinality. -/
theorem card_energyShapedCodebook_le_of_imp {A : Finset ℕ} {N : ℕ} {P Q : ℕ → ℕ → Prop}
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ n e, P n e → Q n e) :
    (energyShapedCodebook A N P).card ≤ (energyShapedCodebook A N Q).card :=
  Finset.card_le_card (energyShapedCodebook_subset_of_imp hPQ)

/-- Monotonicity of `energyShapedCodebook` with respect to the symbol alphabet `A`. -/
theorem energyShapedCodebook_subset_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) (N : ℕ)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    energyShapedCodebook A N P ⊆ energyShapedCodebook B N P := by
  intro w hw
  rw [mem_energyShapedCodebook_iff] at hw ⊢
  exact ⟨fun k ↦ hAB (hw.1 k), hw.2⟩

/-- State predicate `e ≤ Emax` defining conventional enumerative sphere shaping (ESS). -/
@[expose]
def essStatePred (Emax _n e : ℕ) : Prop :=
  e ≤ Emax

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.essStatePred`. -/
theorem essStatePred_def (Emax n e : ℕ) : essStatePred Emax n e = (e ≤ Emax) :=
  rfl

/-- Logical characterization of `PaperLib.InformationTheory.SphereShaping.essStatePred`. -/
@[simp, grind =]
theorem essStatePred_iff (Emax n e : ℕ) : essStatePred Emax n e ↔ e ≤ Emax :=
  Iff.rfl

/-- Decidability of `essStatePred Emax`. -/
instance instDecidableRelEssStatePred (Emax : ℕ) : DecidableRel (essStatePred Emax) :=
  fun _ e ↦ inferInstanceAs (Decidable (e ≤ Emax))

/-- Conventional enumerative sphere shaping (ESS) codebook of length `N` over alphabet `A` with
maximum accumulated energy `Emax`. -/
@[expose]
def essCodebook (A : Finset ℕ) (N Emax : ℕ) : Finset (Fin N → ℕ) :=
  energyShapedCodebook A N (essStatePred Emax)

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.essCodebook`. -/
theorem essCodebook_def (A : Finset ℕ) (N Emax : ℕ) :
    essCodebook A N Emax = energyShapedCodebook A N (essStatePred Emax) :=
  rfl

/-- Endpoint membership characterization of `PaperLib.InformationTheory.SphereShaping.essCodebook`:
by monotonicity of partial energy, `w ∈ essCodebook A N Emax` if and only if all entries lie in `A`
and the total energy `finPartialEnergy w N` is at most `Emax`. -/
@[grind =]
theorem mem_essCodebook_iff {A : Finset ℕ} {N Emax : ℕ} {w : Fin N → ℕ} :
    w ∈ essCodebook A N Emax ↔ (∀ k, w k ∈ A) ∧ finPartialEnergy w N ≤ Emax := by
  rw [essCodebook_def, mem_energyShapedCodebook_iff]
  simp only [essStatePred_iff]
  refine ⟨fun ⟨hwA, hE⟩ ↦ ⟨hwA, hE (Fin.last N)⟩, fun ⟨hwA, hE⟩ ↦ ⟨hwA, fun n ↦ ?_⟩⟩
  exact (finPartialEnergy_mono (Nat.le_of_lt_succ n.isLt)).trans hE

/-- Monotonicity of `essCodebook` with respect to the energy cap `Emax`. -/
theorem essCodebook_mono_energy {A : Finset ℕ} {N E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) :
    essCodebook A N E₁ ⊆ essCodebook A N E₂ := by
  rw [essCodebook_def, essCodebook_def]
  exact energyShapedCodebook_subset_of_imp fun _ _ he ↦ he.trans hE

/-- Every ESS codebook of length `N` over `A` has cardinality at most `A.card ^ N`. -/
theorem card_essCodebook_le_pow (A : Finset ℕ) (N Emax : ℕ) :
    (essCodebook A N Emax).card ≤ A.card ^ N := by
  rw [essCodebook_def, energyShapedCodebook_def]
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp

/-- Multi-dimensional block-band state predicate: in addition to the global energy cap `e ≤ Emax`,
at every positive multiple `n = d * i` (`n % d = 0` and `0 < n`) the accumulated energy `e` is
sandwiched between `lb (n / d)` and `ub (n / d)`. -/
@[expose]
def blockBandStatePred (d Emax : ℕ) (lb ub : ℕ → ℕ) (n e : ℕ) : Prop :=
  e ≤ Emax ∧ (n % d = 0 → 0 < n → lb (n / d) ≤ e ∧ e ≤ ub (n / d))

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.blockBandStatePred`. -/
theorem blockBandStatePred_def (d Emax : ℕ) (lb ub : ℕ → ℕ) (n e : ℕ) :
    blockBandStatePred d Emax lb ub n e =
      (e ≤ Emax ∧ (n % d = 0 → 0 < n → lb (n / d) ≤ e ∧ e ≤ ub (n / d))) :=
  rfl

/-- Logical characterization of `PaperLib.InformationTheory.SphereShaping.blockBandStatePred`. -/
@[simp, grind =]
theorem blockBandStatePred_iff (d Emax : ℕ) (lb ub : ℕ → ℕ) (n e : ℕ) :
    blockBandStatePred d Emax lb ub n e ↔
      e ≤ Emax ∧ (n % d = 0 → 0 < n → lb (n / d) ≤ e ∧ e ≤ ub (n / d)) :=
  Iff.rfl

/-- Decidability of `blockBandStatePred d Emax lb ub`. -/
instance instDecidableRelBlockBandStatePred (d Emax : ℕ) (lb ub : ℕ → ℕ) :
    DecidableRel (blockBandStatePred d Emax lb ub) :=
  fun n e ↦ inferInstanceAs
    (Decidable (e ≤ Emax ∧ (n % d = 0 → 0 < n → lb (n / d) ≤ e ∧ e ≤ ub (n / d))))

/-- Multi-dimensional block-band sphere shaping codebook of `m` blocks of dimension `d` (total
length `d * m`) over alphabet `A` with global energy cap `Emax` and block energy bounds
`lb, ub : ℕ → ℕ`. -/
@[expose]
def blockBandCodebook (A : Finset ℕ) (d m Emax : ℕ) (lb ub : ℕ → ℕ) :
    Finset (Fin (d * m) → ℕ) :=
  energyShapedCodebook A (d * m) (blockBandStatePred d Emax lb ub)

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.blockBandCodebook`. -/
theorem blockBandCodebook_def (A : Finset ℕ) (d m Emax : ℕ) (lb ub : ℕ → ℕ) :
    blockBandCodebook A d m Emax lb ub =
      energyShapedCodebook A (d * m) (blockBandStatePred d Emax lb ub) :=
  rfl

/-- Membership characterization of `PaperLib.InformationTheory.SphereShaping.blockBandCodebook`. -/
@[grind =]
theorem mem_blockBandCodebook_iff {A : Finset ℕ} {d m Emax : ℕ} {lb ub : ℕ → ℕ}
    {w : Fin (d * m) → ℕ} :
    w ∈ blockBandCodebook A d m Emax lb ub ↔
      (∀ k, w k ∈ A) ∧ finPartialEnergy w (d * m) ≤ Emax ∧
        ∀ n : Fin (d * m + 1), (n : ℕ) % d = 0 → 0 < (n : ℕ) →
          lb ((n : ℕ) / d) ≤ finPartialEnergy w n ∧
            finPartialEnergy w n ≤ ub ((n : ℕ) / d) := by
  rw [blockBandCodebook_def, mem_energyShapedCodebook_iff]
  simp only [blockBandStatePred_iff]
  refine ⟨fun ⟨hwA, hP⟩ ↦ ⟨hwA, (hP (Fin.last (d * m))).1, fun n hmod hpos ↦
    (hP n).2 hmod hpos⟩, fun ⟨hwA, hE, hband⟩ ↦ ⟨hwA, fun n ↦ ⟨?_, hband n⟩⟩⟩
  exact (finPartialEnergy_mono (Nat.le_of_lt_succ n.isLt)).trans hE

/-- Every block-band sphere shaping codebook is a subset of the corresponding ESS codebook. -/
theorem blockBandCodebook_subset_essCodebook (A : Finset ℕ) (d m Emax : ℕ) (lb ub : ℕ → ℕ) :
    blockBandCodebook A d m Emax lb ub ⊆ essCodebook A (d * m) Emax := by
  rw [blockBandCodebook_def, essCodebook_def]
  exact energyShapedCodebook_subset_of_imp fun _ _ h ↦ h.1

/-- Cardinality of a block-band sphere shaping codebook is at most that of the ESS codebook. -/
theorem card_blockBandCodebook_le_essCodebook (A : Finset ℕ) (d m Emax : ℕ) (lb ub : ℕ → ℕ) :
    (blockBandCodebook A d m Emax lb ub).card ≤ (essCodebook A (d * m) Emax).card :=
  Finset.card_le_card (blockBandCodebook_subset_essCodebook A d m Emax lb ub)

/-- Block-boundary energy sandwich: for `0 < d`, every codeword `w` in
`blockBandCodebook A d m Emax lb ub` satisfies `lb i ≤ finPartialEnergy w (d * i) ≤ ub i`
at every block index `1 ≤ i ≤ m`. -/
theorem finPartialEnergy_sandwiched_of_mem_blockBand {A : Finset ℕ} {d m Emax : ℕ}
    {lb ub : ℕ → ℕ} {w : Fin (d * m) → ℕ}
    (hw : w ∈ blockBandCodebook A d m Emax lb ub)
    (hd : 0 < d) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    lb i ≤ finPartialEnergy w (d * i) ∧ finPartialEnergy w (d * i) ≤ ub i := by
  have hband := (mem_blockBandCodebook_iff.mp hw).2.2
    ⟨d * i, Nat.lt_succ_of_le (Nat.mul_le_mul_left d him)⟩
    (Nat.mul_mod_right d i) (Nat.mul_pos hd hi1)
  rwa [Nat.mul_div_cancel_left i hd] at hband

/-- Simplified membership characterization of `blockBandCodebook` when `0 < d`, indexed directly
by block counts `1 ≤ i ≤ m`. -/
theorem mem_blockBandCodebook_iff_of_pos {A : Finset ℕ} {d m Emax : ℕ} {lb ub : ℕ → ℕ}
    (hd : 0 < d) {w : Fin (d * m) → ℕ} :
    w ∈ blockBandCodebook A d m Emax lb ub ↔
      (∀ k, w k ∈ A) ∧ finPartialEnergy w (d * m) ≤ Emax ∧
        ∀ i, 1 ≤ i → i ≤ m →
          lb i ≤ finPartialEnergy w (d * i) ∧ finPartialEnergy w (d * i) ≤ ub i := by
  refine ⟨fun hw ↦ ⟨(mem_blockBandCodebook_iff.mp hw).1,
    (mem_blockBandCodebook_iff.mp hw).2.1,
    fun i hi1 him ↦ finPartialEnergy_sandwiched_of_mem_blockBand hw hd hi1 him⟩,
    fun ⟨hwA, hE, hi⟩ ↦ mem_blockBandCodebook_iff.mpr ⟨hwA, hE, fun n hmod hpos ↦ ?_⟩⟩
  obtain ⟨i, hi_eq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hi1 : 1 ≤ i := by
    rcases i with _ | i
    · rw [mul_zero] at hi_eq
      omega
    · omega
  have him : i ≤ m := by
    have hle : d * i ≤ d * m := hi_eq ▸ Nat.le_of_lt_succ n.isLt
    exact Nat.le_of_mul_le_mul_left hle hd
  have hsand := hi i hi1 him
  have hdiv : (n : ℕ) / d = i := by rw [hi_eq, Nat.mul_div_cancel_left i hd]
  rwa [hdiv, hi_eq]

end Codebooks

/-! ### 4. Empirical 1D Moments and Permutation Invariance -/

section Moments

/-- Empirical 1D average symbol energy `(1 / N) ∑ k : Fin N, (w k) ^ 2` of `w : Fin N → ℕ`. -/
noncomputable def seqAvgEnergy {N : ℕ} (w : Fin N → ℕ) : ℝ :=
  (∑ k : Fin N, (w k : ℝ) ^ 2) / N

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.seqAvgEnergy`. -/
theorem seqAvgEnergy_def {N : ℕ} (w : Fin N → ℕ) :
    seqAvgEnergy w = (∑ k : Fin N, (w k : ℝ) ^ 2) / N := by
  rfl

/-- Empirical 1D mean amplitude `(1 / N) ∑ k : Fin N, w k` of `w : Fin N → ℕ`. -/
noncomputable def seqMeanAmplitude {N : ℕ} (w : Fin N → ℕ) : ℝ :=
  (∑ k : Fin N, (w k : ℝ)) / N

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.seqMeanAmplitude`. -/
theorem seqMeanAmplitude_def {N : ℕ} (w : Fin N → ℕ) :
    seqMeanAmplitude w = (∑ k : Fin N, (w k : ℝ)) / N := by
  rfl

/-- Empirical 1D `r`-th central amplitude moment
`(1 / N) ∑ k : Fin N, (w k - seqMeanAmplitude w) ^ r` of `w : Fin N → ℕ`. -/
noncomputable def seqAmplitudeCentralMoment {N : ℕ} (w : Fin N → ℕ) (r : ℕ) : ℝ :=
  (∑ k : Fin N, ((w k : ℝ) - seqMeanAmplitude w) ^ r) / N

/-- Definitional unfolding of
`PaperLib.InformationTheory.SphereShaping.seqAmplitudeCentralMoment`. -/
theorem seqAmplitudeCentralMoment_def {N : ℕ} (w : Fin N → ℕ) (r : ℕ) :
    seqAmplitudeCentralMoment w r =
      (∑ k : Fin N, ((w k : ℝ) - seqMeanAmplitude w) ^ r) / N := by
  rfl

/-- Empirical 1D symbol-energy variance
`(1 / N) ∑ k : Fin N, ((w k) ^ 2 - seqAvgEnergy w) ^ 2` of `w : Fin N → ℕ`. -/
noncomputable def seqEnergyVariance {N : ℕ} (w : Fin N → ℕ) : ℝ :=
  (∑ k : Fin N, ((w k : ℝ) ^ 2 - seqAvgEnergy w) ^ 2) / N

/-- Definitional unfolding of `PaperLib.InformationTheory.SphereShaping.seqEnergyVariance`. -/
theorem seqEnergyVariance_def {N : ℕ} (w : Fin N → ℕ) :
    seqEnergyVariance w = (∑ k : Fin N, ((w k : ℝ) ^ 2 - seqAvgEnergy w) ^ 2) / N := by
  rfl

/-- Permutation invariance of the empirical 1D average symbol energy `seqAvgEnergy`. -/
@[simp, grind =]
theorem seqAvgEnergy_comp_perm {N : ℕ} (w : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    seqAvgEnergy (w ∘ π) = seqAvgEnergy w := by
  rw [seqAvgEnergy_def, seqAvgEnergy_def]
  congr 1
  exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Permutation invariance of the empirical 1D mean amplitude `seqMeanAmplitude`. -/
@[simp, grind =]
theorem seqMeanAmplitude_comp_perm {N : ℕ} (w : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    seqMeanAmplitude (w ∘ π) = seqMeanAmplitude w := by
  rw [seqMeanAmplitude_def, seqMeanAmplitude_def]
  congr 1
  exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Permutation invariance of the empirical 1D `r`-th central amplitude moment
`seqAmplitudeCentralMoment`. -/
@[simp, grind =]
theorem seqAmplitudeCentralMoment_comp_perm {N : ℕ} (w : Fin N → ℕ) (r : ℕ)
    (π : Equiv.Perm (Fin N)) :
    seqAmplitudeCentralMoment (w ∘ π) r = seqAmplitudeCentralMoment w r := by
  rw [seqAmplitudeCentralMoment_def, seqAmplitudeCentralMoment_def,
    seqMeanAmplitude_comp_perm]
  congr 1
  exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Permutation invariance of the empirical 1D symbol-energy variance `seqEnergyVariance`. -/
@[simp, grind =]
theorem seqEnergyVariance_comp_perm {N : ℕ} (w : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    seqEnergyVariance (w ∘ π) = seqEnergyVariance w := by
  rw [seqEnergyVariance_def, seqEnergyVariance_def, seqAvgEnergy_comp_perm]
  congr 1
  exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

/-- Nonnegativity of `seqAvgEnergy`. -/
theorem seqAvgEnergy_nonneg {N : ℕ} (w : Fin N → ℕ) : 0 ≤ seqAvgEnergy w :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `seqMeanAmplitude`. -/
theorem seqMeanAmplitude_nonneg {N : ℕ} (w : Fin N → ℕ) : 0 ≤ seqMeanAmplitude w :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg N)

/-- Nonnegativity of `seqEnergyVariance`. -/
theorem seqEnergyVariance_nonneg {N : ℕ} (w : Fin N → ℕ) : 0 ≤ seqEnergyVariance w :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Bridge relating `seqAvgEnergy w` to the total sequence energy `finPartialEnergy w N`. -/
theorem seqAvgEnergy_eq_finPartialEnergy {N : ℕ} (w : Fin N → ℕ) :
    seqAvgEnergy w = (finPartialEnergy w N : ℝ) / N := by
  rw [seqAvgEnergy_def, finPartialEnergy_self]
  push_cast
  rfl

/-- Centered-expansion identity
`seqEnergyVariance w = (1 / N) ∑ k, (w k) ^ 4 - seqAvgEnergy w ^ 2`. -/
theorem seqEnergyVariance_eq_avg_fourth_sub_sq {N : ℕ} (w : Fin N → ℕ) :
    seqEnergyVariance w = (∑ k : Fin N, (w k : ℝ) ^ 4) / N - (seqAvgEnergy w) ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [seqEnergyVariance_def, seqAvgEnergy_def]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsum2 : ∑ k : Fin N, (w k : ℝ) ^ 2 = (N : ℝ) * seqAvgEnergy w := by
    rw [seqAvgEnergy_def, mul_div_cancel₀ _ hNr]
  have hexp :
      ∑ k : Fin N, ((w k : ℝ) ^ 2 - seqAvgEnergy w) ^ 2 =
        ∑ k : Fin N, (w k : ℝ) ^ 4 - (N : ℝ) * (seqAvgEnergy w) ^ 2 := by
    have hpt : ∀ k : Fin N, ((w k : ℝ) ^ 2 - seqAvgEnergy w) ^ 2 =
        (w k : ℝ) ^ 4 - 2 * seqAvgEnergy w * (w k : ℝ) ^ 2 + (seqAvgEnergy w) ^ 2 :=
      fun k ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum2]
    ring
  rw [seqEnergyVariance_def, hexp, sub_div, mul_div_cancel_left₀ _ hNr]

/-! ### 5. Domain-Authentic 4D Block-Band Separation Witnesses -/

/-- Alternating length-`8` amplitude sequence `(1, 3, 1, 3, 1, 3, 1, 3)` with constant $4$-symbol
block energy `20`. -/
def essAlternatingWitness : Fin 8 → ℕ :=
  ![1, 3, 1, 3, 1, 3, 1, 3]

/-- Clustered length-`8` amplitude sequence `(3, 3, 3, 3, 1, 1, 1, 1)` obtained by permuting
`essAlternatingWitness`, with $4$-symbol block energies `36` and `4`. -/
def essClusteredWitness : Fin 8 → ℕ :=
  ![3, 3, 3, 3, 1, 1, 1, 1]

/-- Coordinate permutation on `Fin 8` mapping `essAlternatingWitness` to
`essClusteredWitness`. -/
def essWitnessPerm : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 5 * Equiv.swap 2 7

/-- `essClusteredWitness` is obtained from `essAlternatingWitness` by permuting coordinates via
`essWitnessPerm`. -/
theorem essClusteredWitness_eq_comp_perm :
    essClusteredWitness = essAlternatingWitness ∘ essWitnessPerm := by
  ext i
  fin_cases i <;> decide

/-- `essAlternatingWitness` lies in the $4$-dimensional block-band codebook over
`oddAmplitudeAlphabet 4` with `d = 4`, `m = 2`, `Emax = 48`, `lb i = 4 + 28 * (i - 1)`, and
`ub i = 28 + 28 * (i - 1)`. -/
theorem essAlternatingWitness_mem_blockBand :
    essAlternatingWitness ∈
      blockBandCodebook (oddAmplitudeAlphabet 4) 4 2 48
        (fun i ↦ 4 + 28 * (i - 1)) (fun i ↦ 28 + 28 * (i - 1)) := by
  rw [mem_blockBandCodebook_iff]
  decide

/-- `essClusteredWitness` lies in the conventional ESS codebook
`essCodebook (oddAmplitudeAlphabet 4) 8 48` (having total energy `40 ≤ 48` and identical 1D
empirical moments to `essAlternatingWitness`), yet violates the $4$-dimensional block-band
constraint. -/
theorem essClusteredWitness_mem_ess :
    essClusteredWitness ∈ essCodebook (oddAmplitudeAlphabet 4) 8 48 := by
  rw [mem_essCodebook_iff]
  decide

/-- `essClusteredWitness` is excluded from the $4$-dimensional block-band codebook because its
first $4$-symbol block has energy `36 > 28`. -/
theorem essClusteredWitness_notMem_blockBand :
    essClusteredWitness ∉
      blockBandCodebook (oddAmplitudeAlphabet 4) 4 2 48
        (fun i ↦ 4 + 28 * (i - 1)) (fun i ↦ 28 + 28 * (i - 1)) := by
  rw [mem_blockBandCodebook_iff]
  decide

end Moments

end PaperLib.InformationTheory.SphereShaping
