module

public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Binary Syndrome Decoding: Carrier, $\mathrm{NP}$ Membership, and $\mathrm{NP}$-Completeness

Formalizes the binary syndrome decoding (coset weights) decision problem of Berlekamp, McEliece,
and van Tilborg (1978) (`Computability.BinarySyndromeDecodingInstance`,
`Computability.binarySyndromeDecodingLanguage`,
`Computability.positiveWeightBinarySyndromeDecodingLanguage`) over $\mathbb{F}_2$ (`ZMod 2`) using
`Matrix` parity checks and `hammingNorm`, together with its prefix-free unary-header bit-string
encoding (`Computability.encodeBinarySyndromeDecoding`). Establishes polynomial-time decidability
of the zero-weight slice (`Computability.zeroWeightBinarySyndromeDecodingLanguage_inP`),
membership in `Computability.InNP` (`Computability.binarySyndromeDecodingLanguage_inNP`), and the
Berlekamp–McEliece–van Tilborg polynomial-time Karp reduction
(`Computability.x3cToBinarySyndromeDecoding`) from Exact Cover by 3-Sets
(`Computability.exactThreeCoverLanguage`), proving $\mathrm{NP}$-hardness and
$\mathrm{NP}$-completeness (`Computability.binarySyndromeDecodingLanguage_isNPComplete`,
`Computability.positiveWeightBinarySyndromeDecodingLanguage_isNPComplete`) under standard Lean
axioms.

## Main declarations

- **Carrier, languages, & witnesses**: `Computability.BinarySyndromeDecodingInstance`,
  `Computability.BinarySyndromeDecodingInstance.HasSolution`,
  `Computability.binarySyndromeDecodingLanguage`,
  `Computability.positiveWeightBinarySyndromeDecodingLanguage`,
  `Computability.zeroWeightBinarySyndromeDecodingLanguage`,
  `Computability.exists_mem_and_not_mem_binarySyndromeDecodingLanguage`,
  `Computability.exists_weightBound_sharpness_binarySyndromeDecoding`.
- **Encoding, extractors, & zero-weight $\mathrm{P}$ membership**:
  `Computability.encodeBinarySyndromeDecoding`,
  `Computability.encodeBinarySyndromeDecoding_injective`, `Computability.parityCheckBit`,
  `Computability.syndromeBit`, `Computability.computableInPolyTime_parityCheckBit`,
  `Computability.computableInPolyTime_syndromeBit`,
  `Computability.zeroWeightBinarySyndromeDecodingLanguage_inP`.
- **$\mathrm{NP}$ membership, X3C Karp reduction, & $\mathrm{NP}$-completeness**:
  `Computability.binarySyndromeDecodingLanguage_inNP`,
  `Computability.positiveWeightBinarySyndromeDecodingLanguage_inNP`,
  `Computability.x3cParityCheck`, `Computability.x3cToBinarySyndromeDecoding`,
  `Computability.x3cToBinarySyndromeDecoding_mem_iff`,
  `Computability.computableInPolyTime_x3cToBinarySyndromeDecoding`,
  `Computability.polyTimeManyOneReducible_exactThreeCover_binarySyndromeDecoding`,
  `Computability.binarySyndromeDecodingLanguage_isNPHard`,
  `Computability.binarySyndromeDecodingLanguage_isNPComplete`,
  `Computability.positiveWeightBinarySyndromeDecodingLanguage_isNPComplete`,
  `Computability.inP_binarySyndromeDecodingLanguage_iff_eq`.
-/

public section

namespace Computability

open scoped Matrix

/-! ### Section 1: Canonical Carrier, Languages, Zero-Weight Characterization, and Witnesses -/

/-- Canonical instance of binary syndrome decoding over `ZMod 2`: dimensions `(numRows, numCols)`,
parity-check matrix `parityCheck`, target `syndrome`, and Hamming weight bound `weightBound`. -/
structure BinarySyndromeDecodingInstance where
  /-- Number of parity-check equations (rows of `parityCheck`). -/
  numRows : ℕ
  /-- Codeword length (columns of `parityCheck`). -/
  numCols : ℕ
  /-- Parity-check matrix over `ZMod 2`. -/
  parityCheck : Matrix (Fin numRows) (Fin numCols) (ZMod 2)
  /-- Target syndrome vector over `ZMod 2`. -/
  syndrome : Fin numRows → ZMod 2
  /-- Target upper bound on the Hamming weight of the error vector. -/
  weightBound : ℕ

/-- Extensionality for `BinarySyndromeDecodingInstance`. -/
@[ext (iff := false)]
theorem BinarySyndromeDecodingInstance.ext {I₁ I₂ : BinarySyndromeDecodingInstance}
    (hr : I₁.numRows = I₂.numRows) (hn : I₁.numCols = I₂.numCols)
    (hH : ∀ (i : Fin I₁.numRows) (j : Fin I₁.numCols),
      I₁.parityCheck i j = I₂.parityCheck (Fin.cast hr i) (Fin.cast hn j))
    (hs : ∀ i : Fin I₁.numRows, I₁.syndrome i = I₂.syndrome (Fin.cast hr i))
    (ht : I₁.weightBound = I₂.weightBound) : I₁ = I₂ := by
  rcases I₁ with ⟨r₁, n₁, H₁, s₁, t₁⟩; rcases I₂ with ⟨r₂, n₂, H₂, s₂, t₂⟩
  dsimp only at hr hn ht; subst hr hn ht; congr
  · exact Matrix.ext hH
  · exact funext hs

namespace BinarySyndromeDecodingInstance

/-- Solvability of `I`: existence of `e : Fin I.numCols → ZMod 2` with
`hammingNorm e ≤ I.weightBound` and `I.parityCheck *ᵥ e = I.syndrome`. -/
def HasSolution (I : BinarySyndromeDecodingInstance) : Prop :=
  ∃ e : Fin I.numCols → ZMod 2, hammingNorm e ≤ I.weightBound ∧ I.parityCheck *ᵥ e = I.syndrome

lemma hasSolution_def (I : BinarySyndromeDecodingInstance) :
    I.HasSolution = (∃ e : Fin I.numCols → ZMod 2,
      hammingNorm e ≤ I.weightBound ∧ I.parityCheck *ᵥ e = I.syndrome) := by rfl

@[simp, grind =] lemma hasSolution_iff {I : BinarySyndromeDecodingInstance} :
    I.HasSolution ↔ ∃ e : Fin I.numCols → ZMod 2,
      hammingNorm e ≤ I.weightBound ∧ I.parityCheck *ᵥ e = I.syndrome := by rfl

/-- Decidability of `BinarySyndromeDecodingInstance.HasSolution` via finite enumeration. -/
instance instDecidableHasSolution (I : BinarySyndromeDecodingInstance) : Decidable I.HasSolution :=
  by rw [hasSolution_def]; infer_instance

/-- Every zero-syndrome instance admits `0` as a valid error vector. -/
theorem hasSolution_of_syndrome_eq_zero {I : BinarySyndromeDecodingInstance}
    (hs : I.syndrome = 0) : I.HasSolution := hasSolution_iff.mpr ⟨0, by simp, by simp [hs]⟩

/-- When `I.weightBound = 0`, `I.HasSolution` holds if and only if `I.syndrome = 0`. -/
theorem hasSolution_of_weightBound_eq_zero_iff {I : BinarySyndromeDecodingInstance}
    (ht : I.weightBound = 0) : I.HasSolution ↔ I.syndrome = 0 := by
  rw [hasSolution_iff, ht]
  refine ⟨fun ⟨e, he, hs⟩ ↦ ?_, fun hs ↦ ⟨0, by simp, by simp [hs]⟩⟩
  rw [hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero he), Matrix.mulVec_zero] at hs; exact hs.symm

end BinarySyndromeDecodingInstance

/-- Canonical binary syndrome decoding decision language. -/
def binarySyndromeDecodingLanguage : Set BinarySyndromeDecodingInstance := {I | I.HasSolution}

lemma binarySyndromeDecodingLanguage_def :
    binarySyndromeDecodingLanguage = {I : BinarySyndromeDecodingInstance | I.HasSolution} := by rfl

@[simp, grind =] lemma mem_binarySyndromeDecodingLanguage_iff {I : BinarySyndromeDecodingInstance} :
    I ∈ binarySyndromeDecodingLanguage ↔ I.HasSolution := by rfl

/-- Positive-weight binary syndrome decoding decision language (`0 < I.weightBound`). -/
def positiveWeightBinarySyndromeDecodingLanguage : Set BinarySyndromeDecodingInstance :=
  {I | 0 < I.weightBound ∧ I.HasSolution}

lemma positiveWeightBinarySyndromeDecodingLanguage_def :
    positiveWeightBinarySyndromeDecodingLanguage =
      {I : BinarySyndromeDecodingInstance | 0 < I.weightBound ∧ I.HasSolution} := by rfl

@[simp, grind =] lemma mem_positiveWeightBinarySyndromeDecodingLanguage_iff
    {I : BinarySyndromeDecodingInstance} :
    I ∈ positiveWeightBinarySyndromeDecodingLanguage ↔ 0 < I.weightBound ∧ I.HasSolution := by rfl

/-- Inclusion of the positive-weight variant into `binarySyndromeDecodingLanguage`. -/
theorem positiveWeightBinarySyndromeDecodingLanguage_subset :
    positiveWeightBinarySyndromeDecodingLanguage ⊆ binarySyndromeDecodingLanguage := fun _ h ↦ h.2

/-- Zero-weight slice of binary syndrome decoding (`I.weightBound = 0`). -/
def zeroWeightBinarySyndromeDecodingLanguage : Set BinarySyndromeDecodingInstance :=
  {I | I.weightBound = 0 ∧ I.HasSolution}

lemma zeroWeightBinarySyndromeDecodingLanguage_def :
    zeroWeightBinarySyndromeDecodingLanguage =
      {I : BinarySyndromeDecodingInstance | I.weightBound = 0 ∧ I.HasSolution} := by rfl

@[simp, grind =] lemma mem_zeroWeightBinarySyndromeDecodingLanguage_iff
    {I : BinarySyndromeDecodingInstance} :
    I ∈ zeroWeightBinarySyndromeDecodingLanguage ↔ I.weightBound = 0 ∧ I.HasSolution := by rfl

/-- Characterization of `zeroWeightBinarySyndromeDecodingLanguage` by vanishing target syndrome. -/
theorem mem_zeroWeightBinarySyndromeDecodingLanguage_iff_syndrome_eq_zero
    {I : BinarySyndromeDecodingInstance} :
    I ∈ zeroWeightBinarySyndromeDecodingLanguage ↔ I.weightBound = 0 ∧ I.syndrome = 0 := by
  rw [mem_zeroWeightBinarySyndromeDecodingLanguage_iff]
  exact ⟨fun ⟨ht, hsol⟩ ↦ ⟨ht, (I.hasSolution_of_weightBound_eq_zero_iff ht).mp hsol⟩,
    fun ⟨ht, hs⟩ ↦ ⟨ht, I.hasSolution_of_syndrome_eq_zero hs⟩⟩

/-- Concrete positive-weight solvable witness (`1 × 1` identity matrix, syndrome `1`, bound `1`). -/
def yesWitnessBinarySyndromeDecoding : BinarySyndromeDecodingInstance := ⟨1, 1, 1, fun _ ↦ 1, 1⟩

/-- Concrete positive-weight unsolvable witness (`1 × 1` zero matrix, syndrome `1`, bound `1`). -/
def noWitnessBinarySyndromeDecoding : BinarySyndromeDecodingInstance := ⟨1, 1, 0, fun _ ↦ 1, 1⟩

/-- `yesWitnessBinarySyndromeDecoding` belongs to `positiveWeightBinarySyndromeDecodingLanguage`. -/
theorem yesWitnessBinarySyndromeDecoding_mem_positive :
    yesWitnessBinarySyndromeDecoding ∈ positiveWeightBinarySyndromeDecodingLanguage := by
  rw [mem_positiveWeightBinarySyndromeDecodingLanguage_iff,
    BinarySyndromeDecodingInstance.hasSolution_iff]
  exact ⟨by decide, fun _ ↦ 1, by decide, by decide⟩

/-- `yesWitnessBinarySyndromeDecoding` belongs to `binarySyndromeDecodingLanguage`. -/
theorem yesWitnessBinarySyndromeDecoding_mem :
    yesWitnessBinarySyndromeDecoding ∈ binarySyndromeDecodingLanguage :=
  positiveWeightBinarySyndromeDecodingLanguage_subset yesWitnessBinarySyndromeDecoding_mem_positive

/-- `noWitnessBinarySyndromeDecoding` has positive weight bound. -/
theorem noWitnessBinarySyndromeDecoding_weightBound_pos :
    0 < noWitnessBinarySyndromeDecoding.weightBound := by decide

/-- `noWitnessBinarySyndromeDecoding` does not belong to `binarySyndromeDecodingLanguage`. -/
theorem noWitnessBinarySyndromeDecoding_not_mem :
    noWitnessBinarySyndromeDecoding ∉ binarySyndromeDecodingLanguage := by
  rw [mem_binarySyndromeDecodingLanguage_iff, BinarySyndromeDecodingInstance.hasSolution_iff]
  decide

/-- Non-vacuity of `positiveWeightBinarySyndromeDecodingLanguage`. -/
theorem exists_mem_and_not_mem_positiveWeightBinarySyndromeDecodingLanguage :
    ∃ I₁ I₂ : BinarySyndromeDecodingInstance,
      I₁ ∈ positiveWeightBinarySyndromeDecodingLanguage ∧
        I₂ ∉ positiveWeightBinarySyndromeDecodingLanguage :=
  ⟨yesWitnessBinarySyndromeDecoding, noWitnessBinarySyndromeDecoding,
    yesWitnessBinarySyndromeDecoding_mem_positive, fun h ↦
      noWitnessBinarySyndromeDecoding_not_mem
        (positiveWeightBinarySyndromeDecodingLanguage_subset h)⟩

/-- Non-vacuity of `binarySyndromeDecodingLanguage`. -/
theorem exists_mem_and_not_mem_binarySyndromeDecodingLanguage :
    ∃ I₁ I₂ : BinarySyndromeDecodingInstance,
      I₁ ∈ binarySyndromeDecodingLanguage ∧ I₂ ∉ binarySyndromeDecodingLanguage :=
  ⟨yesWitnessBinarySyndromeDecoding, noWitnessBinarySyndromeDecoding,
    yesWitnessBinarySyndromeDecoding_mem, noWitnessBinarySyndromeDecoding_not_mem⟩

/-- Sharpness of the Hamming weight bound on a consistent linear system (`2 × 2` identity matrix
with all-ones syndrome has unique solution of weight `2`, rejecting `t = 1` and accepting
`t = 2`). -/
theorem exists_weightBound_sharpness_binarySyndromeDecoding :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod 2)) (s : Fin 2 → ZMod 2),
      (⟨2, 2, H, s, 1⟩ : BinarySyndromeDecodingInstance) ∉ binarySyndromeDecodingLanguage ∧
        (⟨2, 2, H, s, 2⟩ : BinarySyndromeDecodingInstance) ∈
          positiveWeightBinarySyndromeDecodingLanguage := by
  refine ⟨1, fun _ ↦ 1, ?_, ?_⟩
  · rw [mem_binarySyndromeDecodingLanguage_iff, BinarySyndromeDecodingInstance.hasSolution_iff]
    rintro ⟨e, hw, hs⟩; have he : e = fun _ ↦ 1 := by simpa using hs
    subst he; exact absurd hw (by decide)
  · rw [mem_positiveWeightBinarySyndromeDecodingLanguage_iff,
      BinarySyndromeDecodingInstance.hasSolution_iff]
    exact ⟨by decide, fun _ ↦ 1, by decide, by simp⟩

/-! ### Section 2: Injective Bit-String Encoding and Polynomial-Time Extractors -/

/-- Canonical bit-string encoding of `I : BinarySyndromeDecodingInstance`: three prefix-free unary
tokens `(numRows, numCols, weightBound)` followed by `numRows * numCols` row-major parity-check
bits and `numRows` syndrome bits. -/
def encodeBinarySyndromeDecoding (I : BinarySyndromeDecodingInstance) : List Bool :=
  encodeUnaryNat I.numRows ++ encodeUnaryNat I.numCols ++ encodeUnaryNat I.weightBound ++
    ((List.finRange I.numRows).flatMap fun i ↦
      (List.finRange I.numCols).map fun j ↦ decide (I.parityCheck i j = 1)) ++
    ((List.finRange I.numRows).map fun i ↦ decide (I.syndrome i = 1))

lemma encodeBinarySyndromeDecoding_def (I : BinarySyndromeDecodingInstance) :
    encodeBinarySyndromeDecoding I =
      encodeUnaryNat I.numRows ++ encodeUnaryNat I.numCols ++ encodeUnaryNat I.weightBound ++
        ((List.finRange I.numRows).flatMap fun i ↦
          (List.finRange I.numCols).map fun j ↦ decide (I.parityCheck i j = 1)) ++
        ((List.finRange I.numRows).map fun i ↦ decide (I.syndrome i = 1)) := by rfl

/-- Exact bit-length of `encodeBinarySyndromeDecoding I`. -/
@[simp, grind =] theorem length_encodeBinarySyndromeDecoding (I : BinarySyndromeDecodingInstance) :
    (encodeBinarySyndromeDecoding I).length =
      I.numRows + I.numCols + I.weightBound + 3 + I.numRows * I.numCols + I.numRows := by
  simp only [encodeBinarySyndromeDecoding, List.length_append, length_encodeUnaryNat,
    List.length_flatMap, List.map_const', List.length_finRange, List.length_map,
    List.sum_replicate, smul_eq_mul]; omega

/-- `I.numRows` is bounded by `(encodeBinarySyndromeDecoding I).length`. -/
theorem numRows_le_length_encodeBinarySyndromeDecoding (I : BinarySyndromeDecodingInstance) :
    I.numRows ≤ (encodeBinarySyndromeDecoding I).length := by
  rw [length_encodeBinarySyndromeDecoding]; omega

/-- `I.numCols` is bounded by `(encodeBinarySyndromeDecoding I).length`. -/
theorem numCols_le_length_encodeBinarySyndromeDecoding (I : BinarySyndromeDecodingInstance) :
    I.numCols ≤ (encodeBinarySyndromeDecoding I).length := by
  rw [length_encodeBinarySyndromeDecoding]; omega

/-- `I.weightBound` is bounded by `(encodeBinarySyndromeDecoding I).length`. -/
theorem weightBound_le_length_encodeBinarySyndromeDecoding (I : BinarySyndromeDecodingInstance) :
    I.weightBound ≤ (encodeBinarySyndromeDecoding I).length := by
  rw [length_encodeBinarySyndromeDecoding]; omega

private lemma nthUnaryToken_encodeBinarySyndromeDecoding_zero (I : BinarySyndromeDecodingInstance) :
    nthUnaryToken (encodeBinarySyndromeDecoding I) 0 = I.numRows := by
  simp only [encodeBinarySyndromeDecoding, List.append_assoc]
  rw [nthUnaryToken_encodeUnaryNat_append]

private lemma nthUnaryToken_encodeBinarySyndromeDecoding_one (I : BinarySyndromeDecodingInstance) :
    nthUnaryToken (encodeBinarySyndromeDecoding I) 1 = I.numCols := by
  simp only [encodeBinarySyndromeDecoding, List.append_assoc]
  rw [nthUnaryToken_encodeUnaryNat_append]; dsimp only; rw [nthUnaryToken_encodeUnaryNat_append]

private lemma nthUnaryToken_encodeBinarySyndromeDecoding_two (I : BinarySyndromeDecodingInstance) :
    nthUnaryToken (encodeBinarySyndromeDecoding I) 2 = I.weightBound := by
  simp only [encodeBinarySyndromeDecoding, List.append_assoc]
  rw [nthUnaryToken_encodeUnaryNat_append]; dsimp only
  rw [nthUnaryToken_encodeUnaryNat_append]; dsimp only; rw [nthUnaryToken_encodeUnaryNat_append]

private lemma flatMap_finRange_rect_getElem {r n : ℕ} (f : Fin r → List Bool)
    (hlen : ∀ i : Fin r, (f i).length = n) (i : Fin r) (j : Fin n) :
    ((List.finRange r).flatMap f)[i.1 * n + j.1]'(by
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
          List.length_finRange, List.sum_replicate, smul_eq_mul]; nlinarith [i.2, j.2]) =
      (f i)[j.1]'(by rw [hlen i]; exact j.2) := by
  have haux : ∀ (L : List (Fin r)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * n + j.1 - (f a).length = k * n + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [Fin.eta] using haux (List.finRange r) i.1 (by simp)

private lemma getD_encodeBinarySyndromeDecoding_matrix (I : BinarySyndromeDecodingInstance)
    (i : Fin I.numRows) (j : Fin I.numCols) :
    (encodeBinarySyndromeDecoding I).getD
        (I.numRows + I.numCols + I.weightBound + 3 + (i.1 * I.numCols + j.1)) false =
      decide (I.parityCheck i j = 1) := by
  let hdr := encodeUnaryNat I.numRows ++ encodeUnaryNat I.numCols ++ encodeUnaryNat I.weightBound
  let matBits := (List.finRange I.numRows).flatMap fun a ↦
    (List.finRange I.numCols).map fun b ↦ decide (I.parityCheck a b = 1)
  let synBits := (List.finRange I.numRows).map fun a ↦ decide (I.syndrome a = 1)
  have hhdr : hdr.length = I.numRows + I.numCols + I.weightBound + 3 := by
    simp only [hdr, List.length_append, length_encodeUnaryNat]; omega
  have hidx : i.1 * I.numCols + j.1 < matBits.length := by
    have : matBits.length = I.numRows * I.numCols := by
      simp [matBits, List.length_flatMap, List.sum_replicate]
    rw [this]; nlinarith [i.2, j.2]
  have henc : encodeBinarySyndromeDecoding I = hdr ++ (matBits ++ synBits) := by
    simp [encodeBinarySyndromeDecoding, hdr, matBits, synBits, List.append_assoc]
  have htot : hdr.length + (i.1 * I.numCols + j.1) < (hdr ++ (matBits ++ synBits)).length := by
    simp only [List.length_append]; omega
  rw [henc, ← hhdr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htot, Option.getD_some,
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]; rw [List.getElem_append_left hidx]
  simpa [matBits] using flatMap_finRange_rect_getElem
    (fun a ↦ (List.finRange I.numCols).map fun b ↦ decide (I.parityCheck a b = 1))
    (fun _ ↦ by simp) i j

private lemma getD_encodeBinarySyndromeDecoding_syndrome (I : BinarySyndromeDecodingInstance)
    (i : Fin I.numRows) :
    (encodeBinarySyndromeDecoding I).getD
        (I.numRows + I.numCols + I.weightBound + 3 + I.numRows * I.numCols + i.1) false =
      decide (I.syndrome i = 1) := by
  let pre := encodeUnaryNat I.numRows ++ encodeUnaryNat I.numCols ++
    encodeUnaryNat I.weightBound ++ ((List.finRange I.numRows).flatMap fun a ↦
      (List.finRange I.numCols).map fun b ↦ decide (I.parityCheck a b = 1))
  let synBits := (List.finRange I.numRows).map fun a ↦ decide (I.syndrome a = 1)
  have hpre : pre.length = I.numRows + I.numCols + I.weightBound + 3 + I.numRows * I.numCols := by
    simp only [pre, List.length_append, length_encodeUnaryNat, List.length_flatMap,
      List.map_const', List.length_finRange, List.length_map, List.sum_replicate, smul_eq_mul]
    omega
  have htot : pre.length + i.1 < (pre ++ synBits).length := by
    simp only [List.length_append, synBits, List.length_map, List.length_finRange]; omega
  change (pre ++ synBits).getD _ false = _
  rw [← hpre, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htot, Option.getD_some,
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp [synBits]

private lemma zmod2_eq_of_decide_eq_one {x y : ZMod 2}
    (h : decide (x = 1) = decide (y = 1)) : x = y := by revert x y h; decide

/-- `encodeBinarySyndromeDecoding` is strictly injective on `BinarySyndromeDecodingInstance`. -/
theorem encodeBinarySyndromeDecoding_injective :
    Function.Injective encodeBinarySyndromeDecoding := by
  intro I₁ I₂ heq
  have hr : I₁.numRows = I₂.numRows := by
    simpa [nthUnaryToken_encodeBinarySyndromeDecoding_zero] using
      congrArg (fun s ↦ nthUnaryToken s 0) heq
  have hn : I₁.numCols = I₂.numCols := by
    simpa [nthUnaryToken_encodeBinarySyndromeDecoding_one] using
      congrArg (fun s ↦ nthUnaryToken s 1) heq
  have ht : I₁.weightBound = I₂.weightBound := by
    simpa [nthUnaryToken_encodeBinarySyndromeDecoding_two] using
      congrArg (fun s ↦ nthUnaryToken s 2) heq
  refine BinarySyndromeDecodingInstance.ext hr hn (fun i j ↦ zmod2_eq_of_decide_eq_one ?_)
    (fun i ↦ zmod2_eq_of_decide_eq_one ?_) ht
  · have h₁ := congrArg (fun s ↦
      s.getD (I₁.numRows + I₁.numCols + I₁.weightBound + 3 + (i.1 * I₁.numCols + j.1)) false) heq
    have h₂ := getD_encodeBinarySyndromeDecoding_matrix I₂ (Fin.cast hr i) (Fin.cast hn j)
    simp only [Fin.val_cast, ← hr, ← hn, ← ht] at h₂
    exact (getD_encodeBinarySyndromeDecoding_matrix I₁ i j).symm.trans (h₁.trans h₂)
  · have h₁ := congrArg (fun s ↦
      s.getD (I₁.numRows + I₁.numCols + I₁.weightBound + 3 + I₁.numRows * I₁.numCols + i.1) false)
      heq
    have h₂ := getD_encodeBinarySyndromeDecoding_syndrome I₂ (Fin.cast hr i)
    simp only [Fin.val_cast, ← hr, ← hn, ← ht] at h₂
    exact (getD_encodeBinarySyndromeDecoding_syndrome I₁ i).symm.trans (h₁.trans h₂)

/-- Computable decidable equality on `BinarySyndromeDecodingInstance`. -/
instance instDecidableEqBinarySyndromeDecodingInstance :
    DecidableEq BinarySyndromeDecodingInstance := encodeBinarySyndromeDecoding_injective.decidableEq

/-- Totalized Boolean entry `(i, j)` of `I.parityCheck` (`false` out of bounds). -/
def parityCheckBit (I : BinarySyndromeDecodingInstance) (i j : ℕ) : Bool :=
  if hi : i < I.numRows then
    if hj : j < I.numCols then decide (I.parityCheck ⟨i, hi⟩ ⟨j, hj⟩ = 1) else false
  else false

lemma parityCheckBit_def (I : BinarySyndromeDecodingInstance) (i j : ℕ) :
    parityCheckBit I i j = if hi : i < I.numRows then
      if hj : j < I.numCols then decide (I.parityCheck ⟨i, hi⟩ ⟨j, hj⟩ = 1) else false
    else false := by rfl

@[simp, grind =] lemma parityCheckBit_of_lt {I : BinarySyndromeDecodingInstance} {i j : ℕ}
    (hi : i < I.numRows) (hj : j < I.numCols) :
    parityCheckBit I i j = decide (I.parityCheck ⟨i, hi⟩ ⟨j, hj⟩ = 1) := by
  simp [parityCheckBit, hi, hj]

/-- Totalized Boolean entry `i` of `I.syndrome` (`false` out of bounds). -/
def syndromeBit (I : BinarySyndromeDecodingInstance) (i : ℕ) : Bool :=
  if hi : i < I.numRows then decide (I.syndrome ⟨i, hi⟩ = 1) else false

lemma syndromeBit_def (I : BinarySyndromeDecodingInstance) (i : ℕ) :
    syndromeBit I i =
      if hi : i < I.numRows then decide (I.syndrome ⟨i, hi⟩ = 1) else false := by rfl

@[simp, grind =] lemma syndromeBit_of_lt {I : BinarySyndromeDecodingInstance} {i : ℕ}
    (hi : i < I.numRows) :
    syndromeBit I i = decide (I.syndrome ⟨i, hi⟩ = 1) := by simp [syndromeBit, hi]

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

/-- Viewing `encodeBinarySyndromeDecoding I` as a bit-string is computable in polynomial time. -/
theorem binarySyndromeDecoding_encode_id :
    ComputableInPolyTime encodeBinarySyndromeDecoding (id : List Bool → List Bool)
      encodeBinarySyndromeDecoding :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `I.numRows` in unary is computable in polynomial time. -/
theorem computableInPolyTime_numRows_binarySyndromeDecoding :
    ComputableInPolyTime encodeBinarySyndromeDecoding unaryUnit (fun I ↦ I.numRows) :=
  ((binarySyndromeDecoding_encode_id.prodMk (pconst 0)).comp
    computableInPolyTime_nthUnaryToken).of_eq nthUnaryToken_encodeBinarySyndromeDecoding_zero

/-- Extracting `I.numCols` in unary is computable in polynomial time. -/
theorem computableInPolyTime_numCols_binarySyndromeDecoding :
    ComputableInPolyTime encodeBinarySyndromeDecoding unaryUnit (fun I ↦ I.numCols) :=
  ((binarySyndromeDecoding_encode_id.prodMk (pconst 1)).comp
    computableInPolyTime_nthUnaryToken).of_eq nthUnaryToken_encodeBinarySyndromeDecoding_one

/-- Extracting `I.weightBound` in unary is computable in polynomial time. -/
theorem computableInPolyTime_weightBound_binarySyndromeDecoding :
    ComputableInPolyTime encodeBinarySyndromeDecoding unaryUnit (fun I ↦ I.weightBound) :=
  ((binarySyndromeDecoding_encode_id.prodMk (pconst 2)).comp
    computableInPolyTime_nthUnaryToken).of_eq nthUnaryToken_encodeBinarySyndromeDecoding_two

private lemma computableInPolyTime_headerOffset_binarySyndromeDecoding :
    ComputableInPolyTime encodeBinarySyndromeDecoding unaryUnit
      (fun I ↦ I.numRows + I.numCols + I.weightBound + 3) :=
  padd (padd (padd computableInPolyTime_numRows_binarySyndromeDecoding
    computableInPolyTime_numCols_binarySyndromeDecoding)
    computableInPolyTime_weightBound_binarySyndromeDecoding) (pconst 3)

/-- Extracting `parityCheckBit` is computable in polynomial time. -/
theorem computableInPolyTime_parityCheckBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinarySyndromeDecoding unaryUnit) unaryUnit)
      encodeBool (fun p ↦ parityCheckBit p.1.1 p.1.2 p.2) := by
  let encIJ := encodeProdList (encodeProdList encodeBinarySyndromeDecoding unaryUnit) unaryUnit
  have hI : ComputableInPolyTime encIJ encodeBinarySyndromeDecoding (fun p ↦ p.1.1) :=
    pfst.comp pfst
  have hi : ComputableInPolyTime encIJ unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hr := hI.comp computableInPolyTime_numRows_binarySyndromeDecoding
  have hn := hI.comp computableInPolyTime_numCols_binarySyndromeDecoding
  have hoff := hI.comp computableInPolyTime_headerOffset_binarySyndromeDecoding
  have hbit := pgetD (hI.comp binarySyndromeDecoding_encode_id)
    (padd hoff (padd (pmul hi hn) psnd))
  refine (ComputableInPolyTime.ite ((plt hi hr).and (plt psnd hn)) hbit
    (pconst (ea := encIJ) false)).of_eq fun ⟨⟨I, i⟩, j⟩ ↦ ?_
  by_cases hi' : i < I.numRows
  · by_cases hj' : j < I.numCols
    · simp only [hi', hj', decide_true, Bool.and_self, ↓reduceIte, parityCheckBit_of_lt hi' hj',
        Function.comp_apply]
      exact getD_encodeBinarySyndromeDecoding_matrix I ⟨i, hi'⟩ ⟨j, hj'⟩
    · simp [parityCheckBit, hi', hj']
  · simp [parityCheckBit, hi']

/-- Extracting `syndromeBit` is computable in polynomial time. -/
theorem computableInPolyTime_syndromeBit :
    ComputableInPolyTime (encodeProdList encodeBinarySyndromeDecoding unaryUnit) encodeBool
      (fun p ↦ syndromeBit p.1 p.2) := by
  let encI := encodeProdList encodeBinarySyndromeDecoding unaryUnit
  have hI : ComputableInPolyTime encI encodeBinarySyndromeDecoding Prod.fst := pfst
  have hr := hI.comp computableInPolyTime_numRows_binarySyndromeDecoding
  have hn := hI.comp computableInPolyTime_numCols_binarySyndromeDecoding
  have hoff := hI.comp computableInPolyTime_headerOffset_binarySyndromeDecoding
  have hbit := pgetD (hI.comp binarySyndromeDecoding_encode_id) (padd (padd hoff (pmul hr hn)) psnd)
  refine (ComputableInPolyTime.ite (plt psnd hr) hbit (pconst (ea := encI) false)).of_eq
    fun ⟨I, i⟩ ↦ ?_
  by_cases hi' : i < I.numRows
  · simp only [hi', decide_true, ↓reduceIte, syndromeBit_of_lt hi', Function.comp_apply]
    exact getD_encodeBinarySyndromeDecoding_syndrome I ⟨i, hi'⟩
  · simp [syndromeBit, hi']

/-- The zero-weight slice `zeroWeightBinarySyndromeDecodingLanguage` belongs unconditionally to
`InP encodeBinarySyndromeDecoding`. -/
theorem zeroWeightBinarySyndromeDecodingLanguage_inP :
    InP encodeBinarySyndromeDecoding zeroWeightBinarySyndromeDecodingLanguage := by
  have ht0 := peq computableInPolyTime_weightBound_binarySyndromeDecoding (pconst 0)
  have hall0 := computableInPolyTime_numRows_binarySyndromeDecoding.forall_lt
    computableInPolyTime_syndromeBit.not
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, ht0.and hall0⟩
  rw [mem_zeroWeightBinarySyndromeDecodingLanguage_iff_syndrome_eq_zero]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  refine and_congr_right fun _ ↦ ⟨fun hs i hi ↦ ?_, fun hs ↦ ?_⟩
  · rw [syndromeBit_of_lt hi, hs, Pi.zero_apply]; decide
  · ext ⟨i, hi⟩; have hbi := hs i hi; rw [syndromeBit_of_lt hi, decide_eq_true_eq] at hbi
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (hz (I.syndrome ⟨i, hi⟩)).resolve_right hbi

/-! ### Section 3: Unconditional $\mathrm{NP}$ Membership -/

private lemma length_filter_range_eq_card_fin (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).length = (Finset.univ.filter fun j : Fin n ↦ P j.1 = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter P)]
  have hset : (Finset.univ.filter fun j : Fin n ↦ P j.1 = true).map ⟨Fin.val, Fin.val_injective⟩ =
      ((List.range n).filter P).toFinset := by
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨j, hP, hjk⟩ ↦ ⟨hjk ▸ j.2, hjk ▸ hP⟩, fun ⟨hkn, hPk⟩ ↦ ⟨⟨k, hkn⟩, hPk, rfl⟩⟩
  rw [← hset, Finset.card_map]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_eq_ite_decide (x : ZMod 2) : x = if decide (x = 1) then 1 else 0 := by
  revert x; decide

private lemma zmod2_natCast_eq_iff (c : ℕ) (x : ZMod 2) :
    ((c : ZMod 2) = x) ↔ c % 2 = if decide (x = 1) then 1 else 0 := by
  rw [← (ZMod.val_injective (n := 2)).eq_iff, ZMod.val_natCast]
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    simp [show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]

private def witnessVec (n : ℕ) (w : List Bool) : Fin n → ZMod 2 :=
  fun j ↦ if w.getD j.1 false then 1 else 0

private lemma hammingNorm_witnessVec (n : ℕ) (w : List Bool) :
    hammingNorm (witnessVec n w) = ((List.range n).filter fun j ↦ w.getD j false).length := by
  rw [length_filter_range_eq_card_fin, hammingNorm]; congr 1; ext j
  cases w.getD j.1 false <;> simp [witnessVec]

private lemma mulVec_witnessVec_eq_iff (I : BinarySyndromeDecodingInstance) (w : List Bool)
    (i : Fin I.numRows) :
    (I.parityCheck *ᵥ witnessVec I.numCols w) i = I.syndrome i ↔
      ((List.range I.numCols).filter fun j ↦ parityCheckBit I i.1 j && w.getD j false).length % 2 =
        if syndromeBit I i.1 then 1 else 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hsum : (∑ j : Fin I.numCols, I.parityCheck i j * witnessVec I.numCols w j) =
      (((Finset.univ.filter fun j : Fin I.numCols ↦
        (parityCheckBit I i.1 j && w.getD j.1 false) = true).card : ℕ) : ZMod 2) := by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [parityCheckBit_of_lt i.2 j.2, witnessVec]
    rcases zmod2_eq_zero_or_one (I.parityCheck i j) with hH | hH <;>
      cases w.getD j.1 false <;> simp [hH]
  have hcard := length_filter_range_eq_card_fin I.numCols
    (fun j ↦ parityCheckBit I i.1 j && w.getD j false)
  rw [hsum, ← hcard, zmod2_natCast_eq_iff, syndromeBit_of_lt i.2]

/-- `binarySyndromeDecodingLanguage` belongs unconditionally to
`InNP encodeBinarySyndromeDecoding`. -/
theorem binarySyndromeDecodingLanguage_inNP :
    InNP encodeBinarySyndromeDecoding binarySyndromeDecodingLanguage := by
  let enc := encodeProdList encodeBinarySyndromeDecoding (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit; let encIJ := encodeProdList encI unaryUnit
  have hI_enc : ComputableInPolyTime enc encodeBinarySyndromeDecoding Prod.fst := pfst
  have hw_I : ComputableInPolyTime encI (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    pfst.comp psnd
  have hw_ok := ple
    ((hI_enc.comp computableInPolyTime_numCols_binarySyndromeDecoding).count_lt (pgetD hw_I psnd))
    (hI_enc.comp computableInPolyTime_weightBound_binarySyndromeDecoding)
  have hI_I : ComputableInPolyTime encI encodeBinarySyndromeDecoding (fun p ↦ p.1.1) :=
    pfst.comp pfst
  have hmat_arg : ComputableInPolyTime encIJ
      (encodeProdList (encodeProdList encodeBinarySyndromeDecoding unaryUnit) unaryUnit)
      (fun r ↦ ((r.1.1.1, r.1.2), r.2)) :=
    ((pfst.comp hI_I).prodMk (pfst.comp psnd)).prodMk psnd
  have hrow_cnt := (hI_I.comp computableInPolyTime_numCols_binarySyndromeDecoding).count_lt
    ((hmat_arg.comp computableInPolyTime_parityCheckBit).and (pgetD (pfst.comp hw_I) psnd))
  have hsyn_arg : ComputableInPolyTime encI
      (encodeProdList encodeBinarySyndromeDecoding unaryUnit) (fun q ↦ (q.1.1, q.2)) :=
    hI_I.prodMk psnd
  have hsyn_val := ComputableInPolyTime.ite (hsyn_arg.comp computableInPolyTime_syndromeBit)
    (pconst (ea := encI) (eb := unaryUnit) 1) (pconst (ea := encI) (eb := unaryUnit) 0)
  have hall_rows := (hI_enc.comp computableInPolyTime_numRows_binarySyndromeDecoding).forall_lt
    (peq (pmod hrow_cnt (pconst 2)) hsyn_val)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hw_ok.and hall_rows, fun I ↦ ?_⟩
  simp only [mem_binarySyndromeDecodingLanguage_iff, BinarySyndromeDecodingInstance.hasSolution_iff,
    Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨e, hw, hs⟩
    let w : List Bool := (List.finRange I.numCols).map fun j ↦ decide (e j = 1)
    have hw_eq : witnessVec I.numCols w = e := by
      ext j; have hj : j.1 < w.length := by simp [w, j.2]
      rw [witnessVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [w, List.getElem_map, List.getElem_finRange]; exact (zmod2_eq_ite_decide (e j)).symm
    refine ⟨w, ?_, ?_, fun i hi ↦ ?_⟩
    · simp only [w, List.length_map, List.length_finRange]
      exact numCols_le_length_encodeBinarySyndromeDecoding I
    · rw [← hammingNorm_witnessVec, hw_eq]; exact hw
    · rw [← mulVec_witnessVec_eq_iff I w ⟨i, hi⟩, hw_eq, hs]
  · rintro ⟨w, _, hw, hrows⟩
    refine ⟨witnessVec I.numCols w, hammingNorm_witnessVec I.numCols w ▸ hw, ?_⟩
    ext ⟨i, hi⟩; exact (mulVec_witnessVec_eq_iff I w ⟨i, hi⟩).mpr (hrows i hi)

/-- `positiveWeightBinarySyndromeDecodingLanguage` belongs unconditionally to
`InNP encodeBinarySyndromeDecoding`. -/
theorem positiveWeightBinarySyndromeDecodingLanguage_inNP :
    InNP encodeBinarySyndromeDecoding positiveWeightBinarySyndromeDecodingLanguage := by
  have hpos : InP encodeBinarySyndromeDecoding
      {I : BinarySyndromeDecodingInstance | 0 < I.weightBound} := by
    simpa [decide_eq_true_eq] using InP.of_bool_computableInPolyTime _
      (plt (pconst 0) computableInPolyTime_weightBound_binarySyndromeDecoding)
  have heq : positiveWeightBinarySyndromeDecodingLanguage =
      binarySyndromeDecodingLanguage ∩ {I | 0 < I.weightBound} := by ext I; simp [and_comm]
  exact heq ▸ binarySyndromeDecodingLanguage_inNP.inter_inP hpos

/-! ### Section 4: Berlekamp–McEliece–van Tilborg Karp Reduction from X3C -/

/-- Binary element-triple incidence parity-check matrix associated with
`I : ExactThreeCoverInstance` over `ZMod 2`. -/
def x3cParityCheck (I : ExactThreeCoverInstance) :
    Matrix (Fin I.numElts) (Fin I.triples.length) (ZMod 2) :=
  Matrix.of fun i j ↦
    if i.1 = tripleA1 I j.1 ∨ i.1 = tripleA2 I j.1 ∨ i.1 = tripleA3 I j.1 then 1 else 0

lemma x3cParityCheck_def (I : ExactThreeCoverInstance) :
    x3cParityCheck I = Matrix.of fun i j ↦
      if i.1 = tripleA1 I j.1 ∨ i.1 = tripleA2 I j.1 ∨ i.1 = tripleA3 I j.1 then 1 else 0 := by rfl

@[simp, grind =] lemma x3cParityCheck_apply (I : ExactThreeCoverInstance) (i : Fin I.numElts)
    (j : Fin I.triples.length) :
    x3cParityCheck I i j =
      if i ∈ (I.triples[j.1]'j.2).toFinset I.numElts then 1 else 0 := by
  simp only [x3cParityCheck, Matrix.of_apply, ExactThreeCoverTriple.mem_toFinset_iff,
    tripleA1_of_lt j.2, tripleA2_of_lt j.2, tripleA3_of_lt j.2]

/-- Berlekamp–McEliece–van Tilborg (1978) reduction mapping `I : ExactThreeCoverInstance` to a
binary syndrome decoding instance with incidence matrix `x3cParityCheck I`, all-ones syndrome, and
weight bound `I.numElts / 3` on nonempty well-formed inputs. -/
def x3cToBinarySyndromeDecoding (I : ExactThreeCoverInstance) : BinarySyndromeDecodingInstance :=
  if decide I.IsWellFormed then
    if I.numElts = 0 then yesWitnessBinarySyndromeDecoding
    else ⟨I.numElts, I.triples.length, x3cParityCheck I, fun _ ↦ 1, I.numElts / 3⟩
  else noWitnessBinarySyndromeDecoding

lemma x3cToBinarySyndromeDecoding_def (I : ExactThreeCoverInstance) :
    x3cToBinarySyndromeDecoding I =
      if decide I.IsWellFormed then
        if I.numElts = 0 then yesWitnessBinarySyndromeDecoding
        else ⟨I.numElts, I.triples.length, x3cParityCheck I, fun _ ↦ 1, I.numElts / 3⟩
      else noWitnessBinarySyndromeDecoding := by rfl

/-- Every output of `x3cToBinarySyndromeDecoding` has strictly positive `weightBound`. -/
theorem x3cToBinarySyndromeDecoding_weightBound_pos (I : ExactThreeCoverInstance) :
    0 < (x3cToBinarySyndromeDecoding I).weightBound := by
  rw [x3cToBinarySyndromeDecoding_def]
  by_cases hwf : I.IsWellFormed
  · simp only [hwf, decide_true, ↓reduceIte]
    by_cases hq : I.numElts = 0
    · simp [hq, yesWitnessBinarySyndromeDecoding]
    · simp only [hq, ↓reduceIte]; rcases hwf.1 with ⟨k, hk⟩; omega
  · simp only [hwf, decide_false, Bool.false_eq_true, ↓reduceIte, noWitnessBinarySyndromeDecoding]
    decide

private lemma exactThreeCover_of_wellFormed_numElts_eq_zero {I : ExactThreeCoverInstance}
    (hwf : I.IsWellFormed) (hq : I.numElts = 0) : I ∈ exactThreeCoverLanguage :=
  ⟨hwf, ∅, Finset.empty_subset _, fun x ↦ absurd x.2 (by omega)⟩

/-- Correctness of the Berlekamp–McEliece–van Tilborg reduction: `x3cToBinarySyndromeDecoding I`
is solvable if and only if `I ∈ exactThreeCoverLanguage`. -/
theorem x3cToBinarySyndromeDecoding_mem_iff (I : ExactThreeCoverInstance) :
    x3cToBinarySyndromeDecoding I ∈ binarySyndromeDecodingLanguage ↔
      I ∈ exactThreeCoverLanguage := by
  by_cases hwf : I.IsWellFormed
  · by_cases hq : I.numElts = 0
    · simp only [x3cToBinarySyndromeDecoding_def, hwf, decide_true, hq, ↓reduceIte]
      exact ⟨fun _ ↦ exactThreeCover_of_wellFormed_numElts_eq_zero hwf hq,
        fun _ ↦ yesWitnessBinarySyndromeDecoding_mem⟩
    · simp only [x3cToBinarySyndromeDecoding_def, hwf, decide_true, hq, ↓reduceIte,
        mem_binarySyndromeDecodingLanguage_iff, BinarySyndromeDecodingInstance.hasSolution_iff,
        mem_exactThreeCoverLanguage_iff, true_and]
      rcases hwf.1 with ⟨k, hk⟩; have hdiv : I.numElts / 3 = k := by omega
      constructor
      · rintro ⟨e, hwt, hsyn⟩
        let J : Finset (Fin I.triples.length) := Finset.univ.filter fun j ↦ e j ≠ 0
        have hJ_card : J.card ≤ k := by simpa [J, hammingNorm, hdiv] using hwt
        let T : Fin I.triples.length → Finset (Fin I.numElts) :=
          fun j ↦ (I.triples[j.1]'j.2).toFinset I.numElts
        let c : Fin I.numElts → ℕ := fun x ↦ (J.filter fun j ↦ x ∈ T j).card
        have hc_pos : ∀ x : Fin I.numElts, 1 ≤ c x := fun x ↦ by
          have hx := congrFun hsyn x; rw [Matrix.mulVec_apply_eq_sum] at hx
          have hsum : (∑ j : Fin I.triples.length, x3cParityCheck I x j * e j) =
              ((c x : ℕ) : ZMod 2) := by
            simp only [c, ← Finset.sum_boole]; rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hej : e j = 1 :=
                (zmod2_eq_zero_or_one (e j)).resolve_left (Finset.mem_filter.mp hj).2
              simp [hej, T]
            · intro j _ hjJ; have he0 : e j = 0 := by simpa [J] using hjJ
              simp [he0]
          rw [hsum] at hx; by_contra h0; have hc0 : c x = 0 := by omega
          rw [hc0] at hx; exact zero_ne_one hx
        have hdouble : (∑ x : Fin I.numElts, c x) = 3 * J.card := by
          have hswap : (∑ x : Fin I.numElts, (J.filter fun j ↦ x ∈ T j).card) =
              ∑ j ∈ J, (Finset.univ.filter fun x : Fin I.numElts ↦ x ∈ T j).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
          have hcard3 : ∀ j ∈ J,
              (Finset.univ.filter fun x : Fin I.numElts ↦ x ∈ T j).card = 3 := fun j _ ↦ by
            have hfilter : (Finset.univ.filter fun x : Fin I.numElts ↦ x ∈ T j) = T j := by
              ext x; simp
            rw [hfilter]; exact ExactThreeCoverTriple.card_toFinset_of_wellFormed
              (hwf.2 (I.triples[j.1]'j.2) (List.getElem_mem j.2))
          rw [hswap, Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum_ge : I.numElts ≤ ∑ x : Fin I.numElts, c x := by
          calc I.numElts = ∑ _ : Fin I.numElts, 1 := by simp
            _ ≤ ∑ x : Fin I.numElts, c x := Finset.sum_le_sum fun x _ ↦ hc_pos x
        have hsum_eq : (∑ x : Fin I.numElts, c x) = ∑ _ : Fin I.numElts, 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        have hc_eq_one : ∀ x : Fin I.numElts, c x = 1 := fun x ↦
          ((Finset.sum_eq_sum_iff_of_le fun y _ ↦ hc_pos y).mp hsum_eq.symm
            x (Finset.mem_univ x)).symm
        refine ⟨J.image T, fun S hS ↦ ?_, fun x ↦ ?_⟩
        · rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
          exact ExactThreeCoverInstance.mem_collection_iff.mpr
            ⟨I.triples[j.1]'j.2, List.getElem_mem j.2, rfl⟩
        · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hc_eq_one x)
          have hj₀_mem : j₀ ∈ J.filter (fun j ↦ x ∈ T j) := by rw [hj₀]; simp
          rcases Finset.mem_filter.mp hj₀_mem with ⟨hj₀J, hxj₀⟩
          refine ⟨T j₀, ⟨Finset.mem_image_of_mem T hj₀J, hxj₀⟩, fun S' ⟨hS'C, hxS'⟩ ↦ ?_⟩
          rcases Finset.mem_image.mp hS'C with ⟨j', hj'J, rfl⟩
          have hj'_mem : j' ∈ J.filter (fun j ↦ x ∈ T j) := Finset.mem_filter.mpr ⟨hj'J, hxS'⟩
          rw [hj₀, Finset.mem_singleton] at hj'_mem; rw [hj'_mem]
      · rintro ⟨C, hC⟩
        have hC_card : C.card = k := by have := hwf.card_cover_mul_three hC; omega
        classical
        rcases hC with ⟨hsub, huniq⟩
        let chooseIdx : ∀ S ∈ C, Fin I.triples.length := fun S hS ↦
          let hmem := ExactThreeCoverInstance.mem_collection_iff.mp (hsub hS)
          let hget := List.getElem_of_mem (Classical.choose_spec hmem).1
          ⟨Classical.choose hget, (Classical.choose_spec hget).1⟩
        have hchoose_spec : ∀ (S : Finset (Fin I.numElts)) (hS : S ∈ C),
            (I.triples[(chooseIdx S hS).1]'(chooseIdx S hS).2).toFinset I.numElts = S := by
          intro S hS; dsimp only [chooseIdx]; generalize_proofs hmem hget
          rw [(Classical.choose_spec hget).2]; exact (Classical.choose_spec hmem).2
        let J : Finset (Fin I.triples.length) := C.attach.image fun s ↦ chooseIdx s.1 s.2
        let e : Fin I.triples.length → ZMod 2 := fun j ↦ if j ∈ J then 1 else 0
        have he_supp : (Finset.univ.filter fun j ↦ e j ≠ 0) = J := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
          split_ifs with hj <;> simp [hj]
        refine ⟨e, ?_, ?_⟩
        · rw [hammingNorm, he_supp, hdiv]
          exact Finset.card_image_le.trans (by rw [Finset.card_attach, hC_card])
        · ext x; rw [Matrix.mulVec_apply_eq_sum]
          obtain ⟨S₀, ⟨hS₀C, hxS₀⟩, hS₀uniq⟩ := huniq x; let j₀ := chooseIdx S₀ hS₀C
          have hj₀J : j₀ ∈ J := Finset.mem_image.mpr ⟨⟨S₀, hS₀C⟩, Finset.mem_attach _ _, rfl⟩
          rw [Finset.sum_eq_single j₀]
          · have hxj₀ : x ∈ (I.triples[j₀.1]'j₀.2).toFinset I.numElts := by
              rw [hchoose_spec S₀ hS₀C]; exact hxS₀
            simp [e, hj₀J, hxj₀]
          · intro j _ hne; by_cases hjJ : j ∈ J
            · rcases Finset.mem_image.mp hjJ with ⟨⟨S, hSC⟩, _, rfl⟩
              have hSS₀ : S ≠ S₀ := fun heqS ↦ by subst heqS; exact hne rfl
              have hxnot : x ∉ (I.triples[(chooseIdx S hSC).1]'(chooseIdx S hSC).2).toFinset
                  I.numElts := by
                rw [hchoose_spec S hSC]; exact fun hxS ↦ hSS₀ (hS₀uniq S ⟨hSC, hxS⟩)
              simp [hxnot]
            · simp [e, hjJ]
          · exact fun habs ↦ absurd (Finset.mem_univ j₀) habs
  · simp only [x3cToBinarySyndromeDecoding_def, hwf, decide_false, Bool.false_eq_true, ↓reduceIte,
      mem_exactThreeCoverLanguage_iff, false_and, iff_false]
    exact noWitnessBinarySyndromeDecoding_not_mem

/-- Positive-weight reduction equivalence for `x3cToBinarySyndromeDecoding`. -/
theorem x3cToBinarySyndromeDecoding_mem_positive_iff (I : ExactThreeCoverInstance) :
    x3cToBinarySyndromeDecoding I ∈ positiveWeightBinarySyndromeDecodingLanguage ↔
      I ∈ exactThreeCoverLanguage := by
  rw [mem_positiveWeightBinarySyndromeDecodingLanguage_iff,
    and_iff_right (x3cToBinarySyndromeDecoding_weightBound_pos I),
    ← mem_binarySyndromeDecodingLanguage_iff, x3cToBinarySyndromeDecoding_mem_iff]

private lemma finRange_map_val_eq_range_map {α : Type*} (n : ℕ) (f : ℕ → α) :
    ((List.finRange n).map fun i : Fin n ↦ f i.1) = (List.range n).map f :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma finRange_flatMap_val_eq_range_flatMap {α : Type*} (n : ℕ) (f : ℕ → List α) :
    ((List.finRange n).flatMap fun i : Fin n ↦ f i.1) = (List.range n).flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, finRange_map_val_eq_range_map]

private lemma decide_ite_zmod2_one (P : Prop) [Decidable P] :
    decide ((if P then (1 : ZMod 2) else 0) = 1) = decide P := by
  by_cases h : P
  · simp [h]
  · simp [h]

private lemma encodeBinarySyndromeDecoding_x3cNonEmpty (I : ExactThreeCoverInstance) :
    encodeBinarySyndromeDecoding
        ⟨I.numElts, I.triples.length, x3cParityCheck I, fun _ ↦ 1, I.numElts / 3⟩ =
      encodeUnaryNat I.numElts ++ encodeUnaryNat I.triples.length ++
        encodeUnaryNat (I.numElts / 3) ++
        ((List.range I.numElts).flatMap fun i ↦
          (List.range I.triples.length).map fun j ↦
            (decide (i = tripleA1 I j) || decide (i = tripleA2 I j)) ||
              decide (i = tripleA3 I j)) ++
        List.replicate I.numElts true := by
  rw [encodeBinarySyndromeDecoding_def]; congr 1
  · congr 1
    let rowFn : ℕ → List Bool := fun k ↦ (List.range I.triples.length).map fun j ↦
      (decide (k = tripleA1 I j) || decide (k = tripleA2 I j)) || decide (k = tripleA3 I j)
    have hmat : ((List.finRange I.numElts).flatMap fun i : Fin I.numElts ↦
        (List.finRange I.triples.length).map fun j : Fin I.triples.length ↦
          decide (x3cParityCheck I i j = 1)) =
        (List.finRange I.numElts).flatMap fun i : Fin I.numElts ↦ rowFn i.1 := by
      refine List.flatMap_congr fun i _ ↦ ?_
      dsimp only [rowFn]; rw [← finRange_map_val_eq_range_map]
      refine List.map_congr_left fun j _ ↦ ?_
      rw [x3cParityCheck_def, Matrix.of_apply, decide_ite_zmod2_one, Bool.decide_or,
        Bool.decide_or, Bool.or_assoc]
    exact hmat.trans (finRange_flatMap_val_eq_range_flatMap I.numElts rowFn)
  · simp [List.map_const']

/-- `x3cToBinarySyndromeDecoding` is computable in deterministic polynomial time under
`(encodeExactThreeCover, encodeBinarySyndromeDecoding)`. -/
theorem computableInPolyTime_x3cToBinarySyndromeDecoding :
    ComputableInPolyTime encodeExactThreeCover encodeBinarySyndromeDecoding
      x3cToBinarySyndromeDecoding := by
  let encI := encodeProdList encodeExactThreeCover unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  have hq := computableInPolyTime_numElts_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hhdr := papp (papp (hq.comp computableInPolyTime_encodeUnaryNat)
    (hm.comp computableInPolyTime_encodeUnaryNat))
    ((pdiv hq (pconst 3)).comp computableInPolyTime_encodeUnaryNat)
  have hmI : ComputableInPolyTime encI unaryUnit (fun p : ExactThreeCoverInstance × ℕ ↦
      p.1.triples.length) := pfst.comp hm
  have hIJ_pair : ComputableInPolyTime encIJ (encodeProdList encodeExactThreeCover unaryUnit)
      (fun r : (ExactThreeCoverInstance × ℕ) × ℕ ↦ (r.1.1, r.2)) :=
    (pfst.comp pfst).prodMk psnd
  have hi_IJ : ComputableInPolyTime encIJ unaryUnit
      (fun r : (ExactThreeCoverInstance × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hhit := ((peq hi_IJ (hIJ_pair.comp computableInPolyTime_tripleA1)).or
    (peq hi_IJ (hIJ_pair.comp computableInPolyTime_tripleA2))).or
    (peq hi_IJ (hIJ_pair.comp computableInPolyTime_tripleA3))
  have hmain := papp (papp hhdr (hq.build_flatMap_bool (hmI.build_bool_list hhit)))
    ((hq.prodMk (pconst true)).comp computableInPolyTime_list_replicate)
  have hyes := pconst (ea := encodeExactThreeCover) (eb := id)
    (encodeBinarySyndromeDecoding yesWitnessBinarySyndromeDecoding)
  have hno := pconst (ea := encodeExactThreeCover) (eb := id)
    (encodeBinarySyndromeDecoding noWitnessBinarySyndromeDecoding)
  refine (ComputableInPolyTime.ite computableInPolyTime_isWellFormed_exactThreeCover
    (ComputableInPolyTime.ite (peq hq (pconst 0)) hyes hmain) hno).of_encode_eq fun I ↦ ?_
  rw [x3cToBinarySyndromeDecoding_def]
  by_cases hwf : I.IsWellFormed
  · by_cases hq0 : I.numElts = 0
    · simp only [hwf, decide_true, hq0, ↓reduceIte]
    · simp only [hwf, decide_true, hq0, decide_false, Bool.false_eq_true, ↓reduceIte,
        Function.comp_apply]
      exact encodeBinarySyndromeDecoding_x3cNonEmpty I
  · simp only [hwf, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Section 5: Many-One Reductions, $\mathrm{NP}$-Hardness, and $\mathrm{NP}$-Completeness -/

/-- `exactThreeCoverLanguage` is polynomial-time many-one reducible to
`binarySyndromeDecodingLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_binarySyndromeDecoding :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinarySyndromeDecoding
      exactThreeCoverLanguage binarySyndromeDecodingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨x3cToBinarySyndromeDecoding,
    computableInPolyTime_x3cToBinarySyndromeDecoding,
    fun I ↦ (x3cToBinarySyndromeDecoding_mem_iff I).symm⟩

/-- `exactThreeCoverLanguage` is polynomial-time many-one reducible to
`positiveWeightBinarySyndromeDecodingLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_positiveWeightBinarySyndromeDecoding :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinarySyndromeDecoding
      exactThreeCoverLanguage positiveWeightBinarySyndromeDecodingLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨x3cToBinarySyndromeDecoding,
    computableInPolyTime_x3cToBinarySyndromeDecoding,
    fun I ↦ (x3cToBinarySyndromeDecoding_mem_positive_iff I).symm⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to
`binarySyndromeDecodingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_binarySyndromeDecoding :
    PolyTimeManyOneReducible encodeThreeSAT encodeBinarySyndromeDecoding
      threeSATLanguage binarySyndromeDecodingLanguage :=
  polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
    polyTimeManyOneReducible_exactThreeCover_binarySyndromeDecoding

/-- `threeSATLanguage` is polynomial-time many-one reducible to
`positiveWeightBinarySyndromeDecodingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_positiveWeightBinarySyndromeDecoding :
    PolyTimeManyOneReducible encodeThreeSAT encodeBinarySyndromeDecoding
      threeSATLanguage positiveWeightBinarySyndromeDecodingLanguage :=
  polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
    polyTimeManyOneReducible_exactThreeCover_positiveWeightBinarySyndromeDecoding

/-- Berlekamp–McEliece–van Tilborg (1978): `binarySyndromeDecodingLanguage` is
$\mathrm{NP}$-hard. -/
theorem binarySyndromeDecodingLanguage_isNPHard :
    IsNPHard encodeBinarySyndromeDecoding binarySyndromeDecodingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_binarySyndromeDecoding

/-- Berlekamp–McEliece–van Tilborg (1978): `binarySyndromeDecodingLanguage` is
$\mathrm{NP}$-complete. -/
theorem binarySyndromeDecodingLanguage_isNPComplete :
    IsNPComplete encodeBinarySyndromeDecoding binarySyndromeDecodingLanguage :=
  IsNPComplete.of_threeSAT_reducible binarySyndromeDecodingLanguage_inNP
    polyTimeManyOneReducible_threeSAT_binarySyndromeDecoding

/-- `positiveWeightBinarySyndromeDecodingLanguage` is $\mathrm{NP}$-hard. -/
theorem positiveWeightBinarySyndromeDecodingLanguage_isNPHard :
    IsNPHard encodeBinarySyndromeDecoding positiveWeightBinarySyndromeDecodingLanguage :=
  IsNPHard.of_threeSAT_reducible
    polyTimeManyOneReducible_threeSAT_positiveWeightBinarySyndromeDecoding

/-- `positiveWeightBinarySyndromeDecodingLanguage` is $\mathrm{NP}$-complete. -/
theorem positiveWeightBinarySyndromeDecodingLanguage_isNPComplete :
    IsNPComplete encodeBinarySyndromeDecoding positiveWeightBinarySyndromeDecodingLanguage :=
  IsNPComplete.of_threeSAT_reducible positiveWeightBinarySyndromeDecodingLanguage_inNP
    polyTimeManyOneReducible_threeSAT_positiveWeightBinarySyndromeDecoding

/-- `binarySyndromeDecodingLanguage` lies in `InP encodeBinarySyndromeDecoding` if and only if
`P` and `NP` coincide over `encodeBinarySyndromeDecoding`. -/
theorem inP_binarySyndromeDecodingLanguage_iff_eq :
    InP encodeBinarySyndromeDecoding binarySyndromeDecodingLanguage ↔
      {S : Set BinarySyndromeDecodingInstance | InP encodeBinarySyndromeDecoding S} =
        {S : Set BinarySyndromeDecodingInstance | InNP encodeBinarySyndromeDecoding S} :=
  binarySyndromeDecodingLanguage_isNPComplete.inP_iff_eq

end Computability
