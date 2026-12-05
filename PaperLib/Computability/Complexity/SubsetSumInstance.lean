module

public import PaperLib.Computability.Complexity.BinaryArithmetic
public import PaperLib.Computability.Complexity.PvsNP
public import PaperLib.Computability.Complexity.MaxKCover.Encoding

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Binary `SubsetSum` and Karp Reduction from `Partition`

Defines binary `SubsetSum` instances (`Computability.SubsetSumInstance`), subset weights
(`Computability.subsetWeight`), strictly positive bounded instances
(`Computability.SubsetSumInstance.IsPositiveInstance`), the unrestricted and restricted decision
languages (`Computability.subsetSumInstLanguage`, `Computability.restrictedSubsetSumLanguage`),
their prefix-free binary encoding (`Computability.encodeSubsetSum`) together with polynomial-time
token-decoding and instance-extractor primitives (`Computability.tokenIdx`,
`Computability.numTokens`, `Computability.readToken`, `Computability.subsetSumTargetBits`,
`Computability.subsetSumNumWeights`, `Computability.subsetSumWeightBits`), unconditional
$\mathrm{NP}$ membership (`Computability.subsetSumInstLanguage_inNP`,
`Computability.restrictedSubsetSumLanguage_inNP`), Karp's polynomial-time reduction from
positive `Partition` (`Computability.posPartitionToSubsetSumInst`), and unconditional
$\mathrm{NP}$-completeness and $\mathrm{P} = \mathrm{NP}$ collapse equivalences.

## Main declarations

- **Carriers & decision languages**: `Computability.SubsetSumInstance`,
  `Computability.subsetWeight`, `Computability.subsetWeight_def`,
  `Computability.SubsetSumInstance.IsPositiveInstance`,
  `Computability.SubsetSumInstance.isPositiveInstance_nonempty`,
  `Computability.subsetSumInstLanguage`, `Computability.restrictedSubsetSumLanguage`,
  `Computability.mem_subsetSumInstLanguage_iff_maskedSum`.
- **Binary encoding & token decoding**: `Computability.encodeSubsetSum`,
  `Computability.encodeSubsetSum_injective`, `Computability.length_le_length_encodeSubsetSum`,
  `Computability.trimFalseBits_eq_encodeBinaryNat`, `Computability.tokenIdx`,
  `Computability.numTokens`, `Computability.readToken`,
  `Computability.numTokens_encodeBinaryNatList`, `Computability.readToken_encodeBinaryNatList`,
  `Computability.binVal_readToken_encodeBinaryNatList`,
  `Computability.computableInPolyTime_numTokens_id`,
  `Computability.computableInPolyTime_readToken_id`.
- **Instance extractors & $\mathrm{NP}$ membership**: `Computability.subsetSumTargetBits`,
  `Computability.subsetSumNumWeights`, `Computability.subsetSumWeightBits`,
  `Computability.binVal_subsetSumTargetBits`, `Computability.binVal_subsetSumWeightBits`,
  `Computability.computableInPolyTime_encodeSubsetSum`,
  `Computability.computableInPolyTime_subsetSumTargetBits`,
  `Computability.computableInPolyTime_subsetSumNumWeights`,
  `Computability.computableInPolyTime_subsetSumWeightBits`,
  `Computability.subsetSumInstLanguage_inNP`, `Computability.restrictedSubsetSumLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `Computability.posPartitionToSubsetSumInst`,
  `Computability.isPositiveInstance_posPartitionToSubsetSumInst`,
  `Computability.posPartitionToSubsetSumInst_mem_iff`,
  `Computability.computableInPolyTime_posPartitionToSubsetSumInst`,
  `Computability.polyTimeManyOneReducible_posPartition_restrictedSubsetSum`,
  `Computability.restrictedSubsetSumLanguage_isNPHard`,
  `Computability.restrictedSubsetSumLanguage_isNPComplete`,
  `Computability.subsetSumInstLanguage_isNPComplete`,
  `Computability.inP_restrictedSubsetSumLanguage_iff_pEqNP`,
  `Computability.inP_subsetSumInstLanguage_iff_pEqNP`.
-/

public section

namespace Computability
open PaperLib.Computability.Complexity PaperLib.Computability.Complexity.MaxKCover

section PolyTimeCombinators
private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe
end PolyTimeCombinators

/-! ### Section 1: Subset-Sum Instances, Weights, and Decision Languages -/

/-- An instance of the binary `SubsetSum` decision problem, consisting of a list of
natural-number weights `weights` and a target sum `target`. -/
@[ext]
structure SubsetSumInstance where
  /-- List of item weights $w_0, \dots, w_{m-1} \in \mathbb{N}$. -/
  weights : List ℕ
  /-- Target sum $T \in \mathbb{N}$. -/
  target : ℕ
  deriving DecidableEq

/-- Total weight $\sum_{i \in S} \mathrm{weights}[i]$ of a finite index subset
`S : Finset (Fin weights.length)`. -/
def subsetWeight (weights : List ℕ) (S : Finset (Fin weights.length)) : ℕ :=
  ∑ i ∈ S, weights[i]

/-- Definitional unfolding of `Computability.subsetWeight`. -/
lemma subsetWeight_def (weights : List ℕ) (S : Finset (Fin weights.length)) :
    subsetWeight weights S = ∑ i ∈ S, weights[i] := by rfl

/-- Weight of the empty index subset `∅`. -/
@[simp, grind =]
lemma subsetWeight_empty (weights : List ℕ) : subsetWeight weights ∅ = 0 := by
  simp [subsetWeight_def]

/-- Weight update upon inserting a fresh index `i ∉ S`. -/
@[simp, grind =]
lemma subsetWeight_insert (weights : List ℕ) (S : Finset (Fin weights.length))
    {i : Fin weights.length} (hi : i ∉ S) :
    subsetWeight weights (insert i S) = weights[i] + subsetWeight weights S := by
  rw [subsetWeight_def, Finset.sum_insert hi, subsetWeight_def]

/-- Weight update upon erasing an existing index `i ∈ S`. -/
@[simp, grind =]
lemma subsetWeight_erase (weights : List ℕ) (S : Finset (Fin weights.length))
    {i : Fin weights.length} (hi : i ∈ S) :
    subsetWeight weights (S.erase i) = subsetWeight weights S - weights[i] := by
  have h := Finset.add_sum_erase S (fun j : Fin weights.length ↦ weights[j]) hi
  rw [subsetWeight_def, subsetWeight_def]; omega

namespace SubsetSumInstance

/-- Positivity and target-bounding regularity condition for `SubsetSumInstance`: every weight is
strictly positive (`0 < a`) and at most `inst.target`, while `inst.target < inst.weights.sum`. -/
def IsPositiveInstance (inst : SubsetSumInstance) : Prop :=
  (∀ a ∈ inst.weights, 0 < a) ∧ (∀ a ∈ inst.weights, a ≤ inst.target) ∧
    inst.target < inst.weights.sum

/-- Definitional unfolding of `Computability.SubsetSumInstance.IsPositiveInstance`. -/
lemma isPositiveInstance_def (inst : SubsetSumInstance) :
    inst.IsPositiveInstance =
      ((∀ a ∈ inst.weights, 0 < a) ∧ (∀ a ∈ inst.weights, a ≤ inst.target) ∧
        inst.target < inst.weights.sum) := by rfl

/-- Equivalence characterization of `Computability.SubsetSumInstance.IsPositiveInstance`. -/
@[simp, grind =]
lemma isPositiveInstance_iff (inst : SubsetSumInstance) :
    inst.IsPositiveInstance ↔
      (∀ a ∈ inst.weights, 0 < a) ∧ (∀ a ∈ inst.weights, a ≤ inst.target) ∧
        inst.target < inst.weights.sum := by rfl

/-- Decidability of `SubsetSumInstance.IsPositiveInstance`. -/
instance instDecidableIsPositiveInstance (inst : SubsetSumInstance) :
    Decidable inst.IsPositiveInstance :=
  inferInstanceAs (Decidable ((∀ a ∈ inst.weights, 0 < a) ∧
    (∀ a ∈ inst.weights, a ≤ inst.target) ∧ inst.target < inst.weights.sum))

/-- Every positive bounded `SubsetSumInstance` has a nonempty weight list. -/
theorem isPositiveInstance_nonempty {inst : SubsetSumInstance} (h : inst.IsPositiveInstance) :
    inst.weights ≠ [] := by
  rcases h with ⟨_, _, hsum⟩; intro heq; rw [heq, List.sum_nil] at hsum; omega

end SubsetSumInstance

/-- The unrestricted `SubsetSum` decision language: instances admitting a subset of indices whose
weights sum to `inst.target`. -/
def subsetSumInstLanguage : Set SubsetSumInstance :=
  {inst | ∃ S : Finset (Fin inst.weights.length), subsetWeight inst.weights S = inst.target}

/-- Definitional unfolding of `Computability.subsetSumInstLanguage`. -/
lemma subsetSumInstLanguage_def :
    subsetSumInstLanguage =
      {inst | ∃ S : Finset (Fin inst.weights.length),
        subsetWeight inst.weights S = inst.target} := by rfl

/-- Equivalence characterization of membership in `Computability.subsetSumInstLanguage`. -/
@[simp, grind =]
lemma mem_subsetSumInstLanguage_iff (inst : SubsetSumInstance) :
    inst ∈ subsetSumInstLanguage ↔
      ∃ S : Finset (Fin inst.weights.length), subsetWeight inst.weights S = inst.target := by rfl

/-- The positive bounded `SubsetSum` decision language: instances satisfying `IsPositiveInstance`
and belonging to `subsetSumInstLanguage`. -/
def restrictedSubsetSumLanguage : Set SubsetSumInstance :=
  {inst | inst.IsPositiveInstance ∧ inst ∈ subsetSumInstLanguage}

/-- Definitional unfolding of `Computability.restrictedSubsetSumLanguage`. -/
lemma restrictedSubsetSumLanguage_def :
    restrictedSubsetSumLanguage =
      {inst | inst.IsPositiveInstance ∧ inst ∈ subsetSumInstLanguage} := by rfl

/-- Equivalence characterization of membership in `Computability.restrictedSubsetSumLanguage`. -/
@[simp, grind =]
lemma mem_restrictedSubsetSumLanguage_iff (inst : SubsetSumInstance) :
    inst ∈ restrictedSubsetSumLanguage ↔
      inst.IsPositiveInstance ∧ inst ∈ subsetSumInstLanguage := by rfl

private lemma maskedSum_eq_sum_fin_local (ds : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ds.length) :
    maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.1 false = side then ds[i] else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have hs := Fin.sum_univ_succ (n := ds.length) fun i : Fin (ds.length + 1) ↦
        if (b :: bs).getD i.1 false = side then (d :: ds)[i] else 0
      rw [maskedSum_cons, ih bs (by simpa using h)]; exact hs.symm

/-- Boolean-mask characterization of `Computability.subsetSumInstLanguage`:
`inst ∈ subsetSumInstLanguage` if and only if some length-matched Boolean mask has
`maskedSum inst.weights mask true = inst.target`. -/
theorem mem_subsetSumInstLanguage_iff_maskedSum (inst : SubsetSumInstance) :
    inst ∈ subsetSumInstLanguage ↔
      ∃ mask : List Bool, mask.length = inst.weights.length ∧
        maskedSum inst.weights mask true = inst.target := by
  rw [mem_subsetSumInstLanguage_iff]; refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨mask, hlen, hm⟩ ↦ ?_⟩
  · let mask : List Bool := (List.finRange inst.weights.length).map fun i ↦ decide (i ∈ S)
    have hget : ∀ i : Fin inst.weights.length,
        mask.getD i.1 false = decide (i ∈ S) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    refine ⟨mask, by simp [mask], ?_⟩
    have hfilt : Finset.univ.filter
        (fun i : Fin inst.weights.length ↦ mask.getD i.1 false = true) = S := by
      ext i; rw [Finset.mem_filter, hget]; simp
    rw [maskedSum_eq_sum_fin_local inst.weights mask true (by simp [mask]), ← Finset.sum_filter,
      hfilt, ← subsetWeight_def, hS]
  · refine ⟨Finset.univ.filter fun i : Fin inst.weights.length ↦ mask.getD i.1 false = true, ?_⟩
    rw [subsetWeight_def, Finset.sum_filter, ← maskedSum_eq_sum_fin_local _ mask true hlen, hm]

/-! ### Section 2: Prefix-Free Binary Encoding and `encodeBinaryNatList` Token Toolkit -/

/-- Canonical prefix-free binary encoding of a `SubsetSumInstance` as
`encodeBinaryNatList (inst.target :: inst.weights)`. -/
def encodeSubsetSum (inst : SubsetSumInstance) : List Bool :=
  encodeBinaryNatList (inst.target :: inst.weights)

/-- Definitional unfolding of `Computability.encodeSubsetSum`. -/
lemma encodeSubsetSum_def (inst : SubsetSumInstance) :
    encodeSubsetSum inst = encodeBinaryNatList (inst.target :: inst.weights) := by rfl

/-- Injectivity of `Computability.encodeSubsetSum`. -/
theorem encodeSubsetSum_injective : Function.Injective encodeSubsetSum := by
  rintro ⟨w₁, t₁⟩ ⟨w₂, t₂⟩ h; cases encodeBinaryNatList_injective h; rfl

/-- The encoding length of `encodeSubsetSum inst` is at least `inst.weights.length + 1`. -/
theorem length_le_length_encodeSubsetSum (inst : SubsetSumInstance) :
    inst.weights.length + 1 ≤ (encodeSubsetSum inst).length := by
  simpa [encodeSubsetSum_def] using
    length_le_length_encodeBinaryNatList (inst.target :: inst.weights)

private lemma binVal_eq_dyadicCode (w : List Bool) :
    binVal w = dyadicCode (decodeBoolListToFinsetNat w) := by
  rw [dyadicCode_def, decodeBoolListToFinsetNat_def, Finset.sum_filter]
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Finset.sum_range_succ', binVal_cons, ih, Finset.mul_sum]
    cases b <;> simp [pow_succ']; ring

/-- Canonical trimming `trimFalseBits w` agrees with `encodeBinaryNat (binVal w)`. -/
theorem trimFalseBits_eq_encodeBinaryNat (w : List Bool) :
    trimFalseBits w = encodeBinaryNat (binVal w) := by
  rw [trimFalseBits_def, encodeFinsetNat_eq_encodeBinaryNat_dyadicCode, binVal_eq_dyadicCode]

private lemma pair_block_getD_local (bs r : List Bool) :
    (bs.flatMap (fun b ↦ [true, b]) ++ r).length = 2 * bs.length + r.length ∧
    (∀ q < bs.length,
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
    (∀ q, (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false =
      r.getD q false) := by
  induction bs with
  | nil => exact ⟨by simp, fun _ h ↦ by simp at h, fun _ ↦ by simp⟩
  | cons b bs ih =>
    refine ⟨by simp [ih.1]; omega, fun q hq ↦ ?_, fun q ↦ ?_⟩
    · cases q with
      | zero => simp
      | succ q' =>
        simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
          show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using ih.2.1 q' (by simpa using hq)
    · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using ih.2.2 q

private lemma encodeBinaryNatList_length_even (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hlen := (pair_block_getD_local (encodeBinaryNat d) []).1
    simp only [List.append_nil, List.length_nil, add_zero] at hlen
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hlen]
    simp only [List.length_cons, List.length_nil]; omega

private lemma getD_encodeBinaryNatList_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 ∧
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false := by
  have hev := encodeBinaryNatList_length_even ds
  have hpb := pair_block_getD_local (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds)
  rw [encodeBinaryNatList_cons, List.append_assoc]
  refine ⟨by rw [hpb.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    hpb.2.1 p, by simpa using hpb.2.2 0, ?_, ?_⟩
  · simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hpb.2.2 (2 * p + 2)
  · simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hpb.2.2 (2 * p + 3)

private lemma list_range_add_local (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-- Index of the paired-bit token containing pair position `p` in `L : List Bool`, defined as the
number of delimiter pairs `2 * q < 2 * p` with even bit `false`. -/
def tokenIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Definitional unfolding of `Computability.tokenIdx`. -/
lemma tokenIdx_def (L : List Bool) (p : ℕ) :
    tokenIdx L p = ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length := by rfl

/-- Number of paired-bit tokens encoded in `L : List Bool`. -/
def numTokens (L : List Bool) : ℕ := tokenIdx L (L.length / 2)

/-- Definitional unfolding of `Computability.numTokens`. -/
lemma numTokens_def (L : List Bool) : numTokens L = tokenIdx L (L.length / 2) := by rfl

/-- Extracts the `k`-th LSB-first binary token from a paired-bit encoded list `L : List Bool`. -/
def readToken (L : List Bool) (k : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (tokenIdx L p = k) then
      [L.getD (2 * p + 1) false]
    else []

/-- Definitional unfolding of `Computability.readToken`. -/
lemma readToken_def (L : List Bool) (k : ℕ) :
    readToken L k = (List.range (L.length / 2)).flatMap fun p ↦
      if L.getD (2 * p) false && decide (tokenIdx L p = k) then
        [L.getD (2 * p + 1) false]
      else [] := by rfl

private lemma tokenIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, tokenIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, tokenIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + tokenIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length; let L := encodeBinaryNatList (d :: ds)
  have hc := getD_encodeBinaryNatList_cons d ds
  have hzero : ∀ p ≤ m,
      ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 := by
    intro p hp; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; rw [((hc q).2.1 (by have := List.mem_range.mp hq; omega)).1]; simp
  refine ⟨hzero, fun q ↦ ?_⟩
  rw [tokenIdx, list_range_add_local (m + 1), List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append, hzero m le_rfl, Nat.zero_add,
    List.filter_singleton, (hc 0).2.2.1, List.filter_map, List.length_map, tokenIdx]
  simp only [Bool.not_false]; congr 2
  exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_def]; rw [(hc r).2.2.2.1]

/-- `numTokens (encodeBinaryNatList ds)` recovers `ds.length`. -/
theorem numTokens_encodeBinaryNatList (ds : List ℕ) :
    numTokens (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numTokens, tokenIdx]
  | cons d ds ih =>
    rw [numTokens, (getD_encodeBinaryNatList_cons d ds 0).1, (tokenIdx_cons d ds).2,
      ← numTokens, ih, List.length_cons, Nat.add_comm]

/-- `readToken (encodeBinaryNatList ds) k` recovers `encodeBinaryNat (ds.getD k 0)`. -/
theorem readToken_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    readToken (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
  induction ds generalizing k with
  | nil => simp [readToken]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length; let L := encodeBinaryNatList (d :: ds)
    have hc := getD_encodeBinaryNatList_cons d ds; have hti := tokenIdx_cons d ds
    rw [readToken, (hc 0).1, list_range_add_local (m + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_map, List.flatMap_singleton, (hc 0).2.2.1]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hpre : (List.range m).flatMap (fun p ↦ if L.getD (2 * p) false &&
        decide (tokenIdx L p = k) then [L.getD (2 * p + 1) false] else []) =
        if k = 0 then encodeBinaryNat d else [] := by
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_left rfl]
        have hcongr : (List.range m).flatMap (fun p ↦ if L.getD (2 * p) false &&
            decide (tokenIdx L p = 0) then [L.getD (2 * p + 1) false] else []) =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false := by
          rw [← List.flatMap_singleton' (List.map (fun p ↦ (encodeBinaryNat d).getD p false)
            (List.range m)), List.flatMap_map]
          refine List.flatMap_congr fun p hp ↦ ?_
          have hp' : p < m := List.mem_range.mp hp
          rw [((hc p).2.1 hp').1, ((hc p).2.1 hp').2, hti.1 p hp'.le]; rfl
        rw [hcongr]; exact List.ext_getElem (by simp [m]) fun i hi _ ↦ by
          simp only [List.length_map, List.length_range] at hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hi)]
      · rw [ite_eq_right hk0, List.flatMap_eq_nil_iff]; intro p hp
        rw [hti.1 p (by have := List.mem_range.mp hp; omega), decide_eq_false (Ne.symm hk0),
          Bool.and_false]; rfl
    have hpost : (List.range ((encodeBinaryNatList ds).length / 2)).flatMap (fun x ↦
        if L.getD (2 * (m + 1 + x)) false && decide (tokenIdx L (m + 1 + x) = k) then
          [L.getD (2 * (m + 1 + x) + 1) false] else []) =
        if k = 0 then [] else readToken (encodeBinaryNatList ds) (k - 1) := by
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_left rfl, List.flatMap_eq_nil_iff]; intro q _; rw [hti.2 q]; simp
      · rw [ite_eq_right hk0, readToken]; refine List.flatMap_congr fun q _ ↦ ?_
        rw [(hc q).2.2.2.1, (hc q).2.2.2.2, hti.2 q,
          show decide (1 + tokenIdx (encodeBinaryNatList ds) q = k) =
            decide (tokenIdx (encodeBinaryNatList ds) q = k - 1) by
              simp only [decide_eq_decide]; omega]
    rw [hpre, hpost]; cases k with | zero => simp | succ k' => simp [ih k']

/-- Binary value of the `k`-th token decoded from `encodeBinaryNatList ds`. -/
theorem binVal_readToken_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    binVal (readToken (encodeBinaryNatList ds) k) = ds.getD k 0 := by
  rw [readToken_encodeBinaryNatList, binVal_encodeBinaryNat]

private lemma length_readToken_le (L : List Bool) (k : ℕ) :
    (readToken L k).length ≤ L.length + 1 := by
  have hsub : (readToken L k).length ≤ ((List.range (L.length / 2)).map fun _ ↦ 1).sum := by
    rw [readToken, List.length_flatMap]; exact List.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range] at hsub
  omega

/-- `tokenIdx` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_tokenIdx_id :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ tokenIdx p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not

/-- `numTokens` is computable in deterministic polynomial time on bit-strings. -/
theorem computableInPolyTime_numTokens_id :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit numTokens :=
  ((computableInPolyTime_id idB).prodMk
    (pdiv (computableInPolyTime_length idB) (pconst 2))).comp computableInPolyTime_tokenIdx_id

/-- `readToken` is computable in deterministic polynomial time on bit-strings and unary
indices. -/
theorem computableInPolyTime_readToken_id :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ readToken p.1 p.2) := by
  let enc := encodeProdList idB unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length idB)) (pconst 2)
  have h1 : ComputableInPolyTime (encodeProdList enc unaryUnit) enc Prod.fst := pfst
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) idB (fun q ↦ q.1.1) :=
    h1.comp pfst
  have hcond := (pgetD hL (pmul (pconst 2) psnd)).and
    (peq ((hL.prodMk psnd).comp computableInPolyTime_tokenIdx_id) (h1.comp psnd))
  have hbit := (pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (hB.build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun _ ↦ rfl

private def sumTokens : List Bool → List Bool :=
  iterTableDP numTokens (fun _ ↦ [])
    (fun q : (List Bool × ℕ) × List Bool ↦ binAdd q.2 (readToken q.1.1 q.1.2))

private lemma binVal_sumTokens_prefix (L : List Bool) (k : ℕ) :
    binVal (iterUnary
      (fun q : (List Bool × ℕ) × List Bool ↦ binAdd q.2 (readToken q.1.1 q.1.2))
      (fun _ ↦ []) L k) = ∑ j ∈ Finset.range k, binVal (readToken L j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterUnary_succ, binVal_binAdd, ih, Finset.sum_range_succ]

private lemma binVal_sumTokens_encodeBinaryNatList (ds : List ℕ) :
    binVal (sumTokens (encodeBinaryNatList ds)) = ds.sum := by
  rw [sumTokens, iterTableDP_def, binVal_sumTokens_prefix, numTokens_encodeBinaryNatList]
  simp_rw [binVal_readToken_encodeBinaryNatList]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
    simp only [List.getD_cons_succ, ih]; ring

private lemma computableInPolyTime_sumTokens_id : ComputableInPolyTime idB idB sumTokens := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun q ↦ binAdd q.2 (readToken q.1.1 q.1.2)
  have hstep :
      ComputableInPolyTime (encodeProdList (encodeProdList idB unaryUnit) idB) idB step :=
    pbinAdd psnd (pfst.comp computableInPolyTime_readToken_id)
  have hlen : ∀ L j, j < numTokens L →
      (step ((L, j), iterUnary step (fun _ ↦ []) L j)).length ≤
        (L.length + 2) * (numTokens L + 1) := fun L j hj ↦ by
    have hinv : ∀ k,
        (iterUnary step (fun _ ↦ []) L k).length ≤ k * (L.length + 2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterUnary_succ]
        change (binAdd (iterUnary step (fun _ ↦ []) L k) (readToken L k)).length ≤ _
        rw [length_binAdd]; have hr := length_readToken_le L k
        have hmul : k * (L.length + 2) + (L.length + 2) = (k + 1) * (L.length + 2) := by ring
        omega
    rw [← iterUnary_succ step (fun _ ↦ []) L j, Nat.mul_comm (L.length + 2)]
    exact (hinv (j + 1)).trans (Nat.mul_le_mul_right _ (by omega))
  exact computableInPolyTime_numTokens_id.fixedWidthTableDP (pconst []) hstep
    (pmul (padd (computableInPolyTime_length idB) (pconst 2))
      (padd computableInPolyTime_numTokens_id (pconst 1))) hlen

private lemma computableInPolyTime_binWordBlock :
    ComputableInPolyTime idB idB
      (fun w ↦ (trimFalseBits w).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  have hbody := (computableInPolyTime_trimFalseBits.comp
    (computableInPolyTime_length idB)).build_flatMap_bool
    (pcons (pconst true) (pcons (pgetD (pfst.comp computableInPolyTime_trimFalseBits) psnd)
      (pconst [])))
  refine (pappend hbody (pconst [false, false])).of_eq fun w ↦ ?_
  have hrb : trimFalseBits w =
      (List.range (trimFalseBits w).length).map fun i ↦ (trimFalseBits w).getD i false :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  dsimp only [Function.comp_apply, idB, id_eq]; conv_rhs => rw [hrb, List.flatMap_map]

private lemma forall_getD_iff_forall_mem (ds : List ℕ) (P : ℕ → Prop) :
    (∀ k < ds.length, P (ds.getD k 0)) ↔ ∀ d ∈ ds, P d := by
  refine ⟨fun h d hd ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h k hk
  · exact h (ds.getD k 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)

/-! ### Section 3: Instance Extractors and Unconditional `InNP` Membership of `SubsetSum` -/

/-- `encodeSubsetSum` is computable in deterministic polynomial time from `encodeSubsetSum` to
raw bit-strings. -/
theorem computableInPolyTime_encodeSubsetSum :
    ComputableInPolyTime encodeSubsetSum (id : List Bool → List Bool) encodeSubsetSum :=
  (computableInPolyTime_id idB).reencode fun _ ↦ rfl

/-- Extracts the LSB-first binary bit-list of the target sum from `encodeSubsetSum inst`. -/
def subsetSumTargetBits (inst : SubsetSumInstance) : List Bool :=
  readToken (encodeSubsetSum inst) 0

/-- Definitional unfolding of `Computability.subsetSumTargetBits`. -/
lemma subsetSumTargetBits_def (inst : SubsetSumInstance) :
    subsetSumTargetBits inst = readToken (encodeSubsetSum inst) 0 := by rfl

/-- Binary value of `subsetSumTargetBits inst` equals `inst.target`. -/
theorem binVal_subsetSumTargetBits (inst : SubsetSumInstance) :
    binVal (subsetSumTargetBits inst) = inst.target := by
  simpa [subsetSumTargetBits_def, encodeSubsetSum_def] using
    binVal_readToken_encodeBinaryNatList (inst.target :: inst.weights) 0

/-- `subsetSumTargetBits` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_subsetSumTargetBits :
    ComputableInPolyTime encodeSubsetSum (id : List Bool → List Bool) subsetSumTargetBits :=
  (computableInPolyTime_encodeSubsetSum.prodMk (pconst 0)).comp computableInPolyTime_readToken_id

/-- Number of item weights in a `SubsetSumInstance`. -/
def subsetSumNumWeights (inst : SubsetSumInstance) : ℕ := inst.weights.length

/-- Definitional unfolding of `Computability.subsetSumNumWeights`. -/
lemma subsetSumNumWeights_def (inst : SubsetSumInstance) :
    subsetSumNumWeights inst = inst.weights.length := by rfl

/-- `subsetSumNumWeights` is computable in deterministic polynomial time in unary. -/
theorem computableInPolyTime_subsetSumNumWeights :
    ComputableInPolyTime encodeSubsetSum unaryUnit subsetSumNumWeights :=
  (psub (computableInPolyTime_encodeSubsetSum.comp computableInPolyTime_numTokens_id)
    (pconst 1)).of_eq fun inst ↦ by
      dsimp only [Function.comp_apply]
      rw [subsetSumNumWeights_def, encodeSubsetSum_def, numTokens_encodeBinaryNatList,
        List.length_cons, Nat.add_sub_cancel]

/-- Extracts the LSB-first binary bit-list of weight `j` from `encodeSubsetSum inst`. -/
def subsetSumWeightBits (inst : SubsetSumInstance) (j : ℕ) : List Bool :=
  readToken (encodeSubsetSum inst) (j + 1)

/-- Definitional unfolding of `Computability.subsetSumWeightBits`. -/
lemma subsetSumWeightBits_def (inst : SubsetSumInstance) (j : ℕ) :
    subsetSumWeightBits inst j = readToken (encodeSubsetSum inst) (j + 1) := by rfl

/-- Binary value of `subsetSumWeightBits inst j` equals `inst.weights.getD j 0`. -/
theorem binVal_subsetSumWeightBits (inst : SubsetSumInstance) (j : ℕ) :
    binVal (subsetSumWeightBits inst j) = inst.weights.getD j 0 := by
  rw [subsetSumWeightBits_def, encodeSubsetSum_def, binVal_readToken_encodeBinaryNatList,
    List.getD_cons_succ]

/-- `subsetSumWeightBits` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_subsetSumWeightBits :
    ComputableInPolyTime (encodeProdList encodeSubsetSum unaryUnit) (id : List Bool → List Bool)
      (fun p : SubsetSumInstance × ℕ ↦ subsetSumWeightBits p.1 p.2) :=
  ((pfst.comp computableInPolyTime_encodeSubsetSum).prodMk (padd psnd (pconst 1))).comp
    computableInPolyTime_readToken_id

/-- `subsetSumInstLanguage` belongs to `InNP encodeSubsetSum` (unconditionally). -/
theorem subsetSumInstLanguage_inNP : InNP encodeSubsetSum subsetSumInstLanguage := by
  let enc := encodeProdList encodeSubsetSum idB
  let step : ((SubsetSumInstance × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    if q.1.1.2.getD q.1.2 false then
      binAdd q.2 (subsetSumWeightBits q.1.1.1 q.1.2) else q.2
  have hstep :
      ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) idB) idB step := by
    have h0 : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) idB)
        (encodeProdList enc unaryUnit) Prod.fst := pfst
    have hPair : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) idB)
        enc (fun q ↦ q.1.1) := h0.comp pfst
    have hj : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) idB)
        unaryUnit (fun q ↦ q.1.2) := h0.comp psnd
    have hw : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) idB) idB
        (fun q ↦ subsetSumWeightBits q.1.1.1 q.1.2) :=
      (((hPair.comp pfst).prodMk hj).comp computableInPolyTime_subsetSumWeightBits).of_eq
        fun _ ↦ rfl
    exact (ComputableInPolyTime.ite (pgetD (hPair.comp psnd) hj) (pbinAdd psnd hw) psnd).of_eq
      fun _ ↦ rfl
  have hsum : ComputableInPolyTime enc idB
      (iterTableDP (fun p : SubsetSumInstance × List Bool ↦ p.1.weights.length)
        (fun _ ↦ []) step) := by
    have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
      pfst.comp computableInPolyTime_subsetSumNumWeights
    have hL : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeSubsetSum p.1).length) :=
      (pfst.comp computableInPolyTime_encodeSubsetSum).comp (computableInPolyTime_length idB)
    refine hm.fixedWidthTableDP (pconst []) hstep
      (pmul (padd hL (pconst 2)) (padd hm (pconst 1))) fun ⟨inst, mask⟩ j hj ↦ ?_
    have hinv : ∀ k, (iterUnary step (fun _ ↦ []) (inst, mask) k).length ≤
        k * ((encodeSubsetSum inst).length + 2) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterUnary_succ]
        change (if mask.getD k false then
          binAdd (iterUnary step (fun _ ↦ []) (inst, mask) k) (subsetSumWeightBits inst k)
          else iterUnary step (fun _ ↦ []) (inst, mask) k).length ≤ _
        have hr := length_readToken_le (encodeSubsetSum inst) (k + 1)
        rw [← subsetSumWeightBits_def] at hr
        have hmul : k * ((encodeSubsetSum inst).length + 2) +
            ((encodeSubsetSum inst).length + 2) =
            (k + 1) * ((encodeSubsetSum inst).length + 2) := by ring
        split_ifs <;> [rw [length_binAdd]; skip] <;> omega
    rw [← iterUnary_succ step (fun _ ↦ []) (inst, mask) j,
      Nat.mul_comm ((encodeSubsetSum inst).length + 2)]
    exact (hinv (j + 1)).trans (Nat.mul_le_mul_right _ (by omega))
  have htgt : ComputableInPolyTime enc idB (fun p ↦ subsetSumTargetBits p.1) :=
    pfst.comp computableInPolyTime_subsetSumTargetBits
  refine inNP_iff.mpr
    ⟨Polynomial.X, _, (pbinLe hsum htgt).and (pbinLe htgt hsum), fun inst ↦ ?_⟩
  have hval : ∀ (mask : List Bool) (k : ℕ), k ≤ inst.weights.length →
      binVal (iterUnary step (fun _ ↦ []) (inst, mask) k) =
        ∑ j ∈ Finset.range k,
          if mask.getD j false = true then inst.weights.getD j 0 else 0 := fun mask k _ ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, Finset.sum_range_succ, ← ih (by omega)]; dsimp only [step]
      cases mask.getD k false <;> simp [binVal_subsetSumWeightBits]
  have hbij : ∀ mask : List Bool,
      (∑ j ∈ Finset.range inst.weights.length,
          if mask.getD j false = true then inst.weights.getD j 0 else 0) =
        ∑ i : Fin inst.weights.length,
          if mask.getD i.1 false = true then inst.weights[i] else 0 := fun mask ↦
    Finset.sum_bij (fun (j : ℕ) hj ↦ (⟨j, Finset.mem_range.mp hj⟩ : Fin inst.weights.length))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
      (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.eta i i.2⟩) fun j hj ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.mp hj)]
  rw [mem_subsetSumInstLanguage_iff]; refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨mask, _, hVm⟩ ↦ ?_⟩
  · let mask := (List.finRange inst.weights.length).map fun i ↦ decide (i ∈ S)
    refine ⟨mask, by
      simp only [mask, List.length_map, List.length_finRange, Polynomial.eval_X]
      exact (Nat.le_succ _).trans (length_le_length_encodeSubsetSum inst), ?_⟩
    dsimp only [Function.comp_apply]
    simp only [Bool.and_eq_true, binLe_eq_decide, decide_eq_true_eq, iterTableDP_def,
      binVal_subsetSumTargetBits, hval mask inst.weights.length le_rfl, hbij mask]
    have hSeq : (∑ i : Fin inst.weights.length,
        if mask.getD i.1 false = true then inst.weights[i] else 0) = inst.target := by
      rw [← Finset.sum_filter, ← hS, subsetWeight_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp [mask, List.getD_eq_getElem?_getD]
    omega
  · dsimp only [Function.comp_apply] at hVm
    simp only [Bool.and_eq_true, binLe_eq_decide, decide_eq_true_eq, iterTableDP_def,
      binVal_subsetSumTargetBits, hval mask inst.weights.length le_rfl, hbij mask] at hVm
    refine ⟨Finset.univ.filter
      fun i : Fin inst.weights.length ↦ mask.getD i.1 false = true, ?_⟩
    rw [subsetWeight_def, Finset.sum_filter]; omega

private lemma computableInPolyTime_isPositiveInstance :
    ComputableInPolyTime encodeSubsetSum encodeBool
      (fun inst ↦ decide inst.IsPositiveInstance) := by
  have hWsum := ((computableInPolyTime_encodeSubsetSum.comp
    computableInPolyTime_sumTokens_id).prodMk computableInPolyTime_subsetSumTargetBits).comp
      computableInPolyTime_binSub
  have hPosAll := computableInPolyTime_subsetSumNumWeights.forall_lt
    (pbinLe (pconst [true]) computableInPolyTime_subsetSumWeightBits)
  have hLeAll := computableInPolyTime_subsetSumNumWeights.forall_lt
    (pbinLe computableInPolyTime_subsetSumWeightBits
      (pfst.comp computableInPolyTime_subsetSumTargetBits))
  have hSumLt := pbinLe (pbinAdd computableInPolyTime_subsetSumTargetBits (pconst [true])) hWsum
  refine ((hPosAll.and hLeAll).and hSumLt).of_eq fun inst ↦ ?_
  have h1 : binVal (sumTokens (encodeSubsetSum inst)) = inst.target + inst.weights.sum := by
    rw [encodeSubsetSum_def, binVal_sumTokens_encodeBinaryNatList, List.sum_cons]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, binLe_eq_decide,
    decide_eq_true_eq, binVal_binAdd, binVal_binSub, binVal_cons, binVal_nil, Bool.toNat_true,
    mul_zero, add_zero, SubsetSumInstance.isPositiveInstance_iff, Function.comp_apply,
    binVal_subsetSumTargetBits, binVal_subsetSumWeightBits, subsetSumNumWeights_def, h1]
  rw [← forall_getD_iff_forall_mem inst.weights (fun a ↦ 0 < a),
    ← forall_getD_iff_forall_mem inst.weights (fun a ↦ a ≤ inst.target), and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; omega

/-- `restrictedSubsetSumLanguage` belongs to `InNP encodeSubsetSum` (unconditionally). -/
theorem restrictedSubsetSumLanguage_inNP : InNP encodeSubsetSum restrictedSubsetSumLanguage := by
  have hIsPos : InP encodeSubsetSum {inst : SubsetSumInstance | inst.IsPositiveInstance} :=
    inP_iff.mpr ⟨fun inst ↦ decide inst.IsPositiveInstance, fun _ ↦ by simp,
      computableInPolyTime_isPositiveInstance⟩
  rw [show restrictedSubsetSumLanguage =
    subsetSumInstLanguage ∩ {inst : SubsetSumInstance | inst.IsPositiveInstance} by
      ext inst; simp [restrictedSubsetSumLanguage_def, and_comm]]
  exact subsetSumInstLanguage_inNP.inter_inP hIsPos

/-! ### Section 4: Karp Reduction from `posPartitionLanguage` and $\mathrm{NP}$-Completeness -/

/-- Karp reduction mapping `ds : List ℕ` to `⟨ds, ds.sum / 2⟩` when `2 ≤ ds.length`, all entries
are at least `1`, `ds.sum` is even, and every entry is at most `ds.sum / 2`, and otherwise to the
canonical positive no-instance `⟨[2, 2, 2], 3⟩`. -/
def posPartitionToSubsetSumInst (ds : List ℕ) : SubsetSumInstance :=
  if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2) then
    ⟨ds, ds.sum / 2⟩
  else ⟨[2, 2, 2], 3⟩

/-- Definitional unfolding of `Computability.posPartitionToSubsetSumInst`. -/
lemma posPartitionToSubsetSumInst_def (ds : List ℕ) :
    posPartitionToSubsetSumInst ds =
      if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2) then
        ⟨ds, ds.sum / 2⟩
      else ⟨[2, 2, 2], 3⟩ := by rfl

/-- `posPartitionToSubsetSumInst ds` always satisfies `IsPositiveInstance`. -/
theorem isPositiveInstance_posPartitionToSubsetSumInst (ds : List ℕ) :
    (posPartitionToSubsetSumInst ds).IsPositiveInstance := by
  rw [posPartitionToSubsetSumInst_def]; split_ifs with h
  · rcases h with ⟨hlen, hpos, _, hle⟩
    refine ⟨hpos, hle, ?_⟩
    have h2 : 2 ≤ ds.sum := by
      rcases ds with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩ <;> simp at hlen ⊢
      have := hpos d₀ (by simp); have := hpos d₁ (by simp); omega
    simp only; omega
  · exact ⟨by decide, by decide, by decide⟩

private lemma twoTwoTwo_not_mem_subsetSumInstLanguage :
    ¬ (⟨[2, 2, 2], 3⟩ : SubsetSumInstance) ∈ subsetSumInstLanguage := by
  rw [mem_subsetSumInstLanguage_iff_maskedSum]
  rintro ⟨_ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩, hm, heq⟩ <;> simp at hm
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at heq

private lemma polyTimeManyOneReducible_restricted_subsetSum :
    PolyTimeManyOneReducible encodeSubsetSum encodeSubsetSum
      restrictedSubsetSumLanguage subsetSumInstLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨fun inst ↦ if inst.IsPositiveInstance then inst else ⟨[2, 2, 2], 3⟩,
     (ComputableInPolyTime.ite computableInPolyTime_isPositiveInstance
       (computableInPolyTime_id encodeSubsetSum) (pconst ⟨[2, 2, 2], 3⟩)).of_eq fun inst ↦ by
       by_cases h : inst.IsPositiveInstance
       · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]; rfl
       · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h],
     fun inst ↦ by
       rw [mem_restrictedSubsetSumLanguage_iff]; beta_reduce
       by_cases h : inst.IsPositiveInstance
       · rw [ite_eq_left h]; exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨h, hm⟩⟩
       · rw [ite_eq_right h]
         exact ⟨fun ⟨hp, _⟩ ↦ (h hp).elim,
           fun hm ↦ (twoTwoTwo_not_mem_subsetSumInstLanguage hm).elim⟩⟩

/-- Correctness of the Karp reduction:
`posPartitionToSubsetSumInst ds ∈ restrictedSubsetSumLanguage` iff `ds ∈ posPartitionLanguage`. -/
theorem posPartitionToSubsetSumInst_mem_iff (ds : List ℕ) :
    posPartitionToSubsetSumInst ds ∈ restrictedSubsetSumLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [mem_restrictedSubsetSumLanguage_iff, mem_subsetSumInstLanguage_iff_maskedSum,
    mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
  by_cases h :
      2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2)
  · have hpos := isPositiveInstance_posPartitionToSubsetSumInst ds
    rw [posPartitionToSubsetSumInst_def, ite_eq_left h] at hpos ⊢
    refine ⟨fun ⟨_, ⟨mask, hm, heq⟩⟩ ↦ ⟨h.1, h.2.1, mask, hm, ?_⟩,
      fun ⟨_, _, mask, hm, heq⟩ ↦ ⟨hpos, ⟨mask, hm, ?_⟩⟩⟩ <;>
      have := maskedSum_true_add_false ds mask hm <;> dsimp only at * <;> omega
  · rw [posPartitionToSubsetSumInst_def, ite_eq_right h]
    have hno := twoTwoTwo_not_mem_subsetSumInstLanguage
    rw [mem_subsetSumInstLanguage_iff_maskedSum] at hno
    refine ⟨fun ⟨_, hbad⟩ ↦ (hno hbad).elim, fun ⟨h2, hpos, mask, hm, heq⟩ ↦ ?_⟩
    have hadd := maskedSum_true_add_false ds mask hm
    have hle : ∀ d ∈ ds, d ≤ ds.sum / 2 := fun d hd ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      have hbd : ∀ (l : List ℕ) (m : List Bool) (sd : Bool) (j : ℕ), m.length = l.length →
          ∀ hj : j < l.length, m.getD j false = sd → l[j]'hj ≤ maskedSum l m sd := by
        intro l; induction l with
        | nil => intro _ _ _ _ hj; simp at hj
        | cons a as ih =>
          rintro (_ | ⟨b, bs⟩) sd j hl hj hmsd
          · simp at hl
          · cases j with
            | zero =>
              simp only [List.getD_cons_zero] at hmsd
              simp [hmsd, maskedSum_cons]
            | succ j' =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
              simp only [List.getD_cons_succ] at hmsd
              have := ih bs sd j' hl (by simp only [List.length_cons] at hj; omega) hmsd
              simp only [List.getElem_cons_succ, maskedSum_cons]; omega
      cases hms : mask.getD k false <;>
        have := hbd ds mask _ k hm hk hms <;> omega
    exact (h ⟨h2, hpos, by omega, hle⟩).elim

/-- `posPartitionToSubsetSumInst` is computable in deterministic polynomial time from
`encodeBinaryNatList` to `encodeSubsetSum`. -/
theorem computableInPolyTime_posPartitionToSubsetSumInst :
    ComputableInPolyTime encodeBinaryNatList encodeSubsetSum posPartitionToSubsetSumInst := by
  let enc1 := encodeProdList encodeBinaryNatList unaryUnit
  have hL : ComputableInPolyTime encodeBinaryNatList idB encodeBinaryNatList :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hNum := hL.comp computableInPolyTime_numTokens_id
  have hSum := hL.comp computableInPolyTime_sumTokens_id
  have hHalf := (hSum.prodMk (pconst [false, true])).comp computableInPolyTime_binDiv
  have hElem : ComputableInPolyTime enc1 idB
      (fun p : List ℕ × ℕ ↦ readToken (encodeBinaryNatList p.1) p.2) :=
    ((pfst.comp hL).prodMk psnd).comp computableInPolyTime_readToken_id
  have hEven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (ds.sum % 2 = 0)) :=
    ((hSum.comp computableInPolyTime_list_headD).not).of_eq fun ds ↦ by
      have hs := binVal_sumTokens_encodeBinaryNatList ds
      rcases h : sumTokens (encodeBinaryNatList ds) with _ | ⟨_ | _, _⟩ <;>
        simp [h] at hs ⊢ <;> omega
  have hCond : ComputableInPolyTime encodeBinaryNatList encodeBool (fun ds ↦
      decide (2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧
        (∀ d ∈ ds, d ≤ ds.sum / 2))) := by
    refine (((ple (pconst 2) hNum |>.and (hNum.forall_lt (pbinLe (pconst [true]) hElem))).and
        hEven).and (hNum.forall_lt (pbinLe hElem (pfst.comp hHalf)))).of_eq fun ds ↦ ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, binLe_eq_decide,
      decide_eq_true_eq, binVal_readToken_encodeBinaryNatList, numTokens_encodeBinaryNatList,
      Function.comp_apply, binVal_binDiv, binVal_sumTokens_encodeBinaryNatList, binVal_cons,
      binVal_nil, Bool.toNat_true, Bool.toNat_false, mul_zero, add_zero, zero_add]
    rw [← forall_getD_iff_forall_mem ds (fun d ↦ 1 ≤ d),
      ← forall_getD_iff_forall_mem ds (fun d ↦ d ≤ ds.sum / 2), and_assoc, and_assoc]
  have hGood := pappend (hHalf.comp computableInPolyTime_binWordBlock) hL
  have hRaw := ComputableInPolyTime.ite hCond hGood (pconst (encodeSubsetSum ⟨[2, 2, 2], 3⟩))
  rcases computableInPolyTime_iff.mp hRaw with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun ds ↦ ?_ }⟩
  have heq : (if decide (2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧
        (∀ d ∈ ds, d ≤ ds.sum / 2)) = true then
      ((trimFalseBits (binDiv (sumTokens (encodeBinaryNatList ds)) [false, true])).flatMap
        (fun b ↦ [true, b]) ++ [false, false]) ++ encodeBinaryNatList ds
      else encodeSubsetSum ⟨[2, 2, 2], 3⟩) = encodeSubsetSum (posPartitionToSubsetSumInst ds) := by
    rw [posPartitionToSubsetSumInst_def]
    by_cases h :
        2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 ∧ (∀ d ∈ ds, d ≤ ds.sum / 2)
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h, encodeSubsetSum_def,
        encodeBinaryNatList_cons, trimFalseBits_eq_encodeBinaryNat,
        binVal_binDiv, binVal_sumTokens_encodeBinaryNatList]
      have h2 : binVal [false, true] = 2 := by simp [binVal_cons, binVal_nil]
      rw [h2, List.append_assoc]
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
  simpa [← heq] using M.outputsFun ds

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to
`restrictedSubsetSumLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_restrictedSubsetSum :
    PolyTimeManyOneReducible encodeBinaryNatList encodeSubsetSum
      posPartitionLanguage restrictedSubsetSumLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨posPartitionToSubsetSumInst,
    computableInPolyTime_posPartitionToSubsetSumInst,
    fun ds ↦ (posPartitionToSubsetSumInst_mem_iff ds).symm⟩

/-- `restrictedSubsetSumLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeSubsetSum`. -/
theorem restrictedSubsetSumLanguage_isNPHard :
    IsNPHard encodeSubsetSum restrictedSubsetSumLanguage :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_restrictedSubsetSum)

/-- `restrictedSubsetSumLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeSubsetSum`. -/
theorem restrictedSubsetSumLanguage_isNPComplete :
    IsNPComplete encodeSubsetSum restrictedSubsetSumLanguage :=
  isNPComplete_iff.mpr ⟨restrictedSubsetSumLanguage_inNP, restrictedSubsetSumLanguage_isNPHard⟩

/-- `subsetSumInstLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeSubsetSum`. -/
theorem subsetSumInstLanguage_isNPComplete :
    IsNPComplete encodeSubsetSum subsetSumInstLanguage :=
  restrictedSubsetSumLanguage_isNPComplete.of_manyOneReducible subsetSumInstLanguage_inNP
    polyTimeManyOneReducible_restricted_subsetSum

private lemma inP_restrictedSubsetSumLanguage_iff_pEqNP_aux :
    PolyTimeManyOneReducible encodeThreeSAT encodeSubsetSum
      threeSATLanguage restrictedSubsetSumLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_restrictedSubsetSum

/-- `restrictedSubsetSumLanguage ∈ InP encodeSubsetSum` holds if and only if `PEqNP` holds. -/
theorem inP_restrictedSubsetSumLanguage_iff_pEqNP :
    InP encodeSubsetSum restrictedSubsetSumLanguage ↔ PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible restrictedSubsetSumLanguage_inNP
    inP_restrictedSubsetSumLanguage_iff_pEqNP_aux).symm

/-- `subsetSumInstLanguage ∈ InP encodeSubsetSum` holds if and only if `PEqNP` holds. -/
theorem inP_subsetSumInstLanguage_iff_pEqNP :
    InP encodeSubsetSum subsetSumInstLanguage ↔ PEqNP :=
  (pEqNP_iff_inP_of_inNP_of_threeSAT_reducible subsetSumInstLanguage_inNP
    (inP_restrictedSubsetSumLanguage_iff_pEqNP_aux.trans
      polyTimeManyOneReducible_restricted_subsetSum)).symm

end Computability
