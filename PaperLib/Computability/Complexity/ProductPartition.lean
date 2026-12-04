module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.RingTheory.Ideal.ChineseRemainder.PrimorialCrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Product Partition Problem and $\mathrm{NP}$-Completeness (Ng et al. 2010)

This module defines the multiplicative subset-product functional `Computability.maskedProd` and the
binary **Product Partition** decision language `Computability.productPartitionLanguage` over
`Computability.encodeBinaryNatList`, proves its unconditional membership in `Computability.InNP`
under standard Lean axioms using multi-precision binary multiplication, proves square-product
necessity together with concrete positive and negative sharpness witnesses, proves unconditional
$\mathrm{NP}$-hardness under standard Lean axioms via a polynomial-time prime-encoding Karp
reduction from canonical Exact Cover by 3-Sets (`Computability.canonicalExactThreeCoverLanguage`),
and derives $\mathrm{NP}$-completeness and the $\mathrm{P} = \mathrm{NP}$ collapse criterion.

## Main definitions

- `Computability.maskedProd`: masked subset product functional on `List ℕ`.
- `Computability.productPartitionLanguage`: binary Product Partition decision language.

## Main results

- `Computability.maskedProd_true_mul_false`, `Computability.mem_productPartitionLanguage_iff`,
  `Computability.mem_productPartitionLanguage_iff_finset`: product-splitting and finite-subset
  characterizations.
- `Computability.computableInPolyTime_maskedProd_binary`,
  `Computability.productPartitionLanguage_inNP`: unconditional membership in
  `Computability.InNP encodeBinaryNatList`.
- `Computability.not_mem_productPartitionLanguage_of_not_isSquare_prod`,
  `Computability.productPartitionLanguage_witness_mem`,
  `Computability.productPartitionLanguage_witness_not_mem`: square-product necessity and concrete
  positive/negative sharpness witnesses.
- `Computability.productPartitionLanguage_isNPHard`,
  `Computability.productPartitionLanguage_isNPComplete`,
  `Computability.productPartitionLanguage_inP_iff_eq`: unconditional $\mathrm{NP}$-hardness,
  $\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$ collapse criterion under standard
  Lean axioms.

## References

- C. T. Ng, M. S. Barketau, T. C. E. Cheng, and M. Y. Kovalyov,
  "Product partition and related problems of scheduling and systems reliability: Computational
  complexity and approximation," *European Journal of Operational Research* **207** (2010),
  no. 2, 601–604, Theorem 1.
-/

public section

namespace Computability

/-! ### 1. Masked Subset Product and the Product Partition Decision Language -/

/-- Masked subset product of `ws : List ℕ` multiplying entries `w` at indices where
`mask[i] = side` (and `1` elsewhere). -/
def maskedProd : List ℕ → List Bool → Bool → ℕ
  | [], _, _ => 1
  | _, [], _ => 1
  | w :: ws, b :: bs, side => (if b = side then w else 1) * maskedProd ws bs side

/-- Definitional unfolding of `Computability.maskedProd`. -/
lemma maskedProd_def (ws : List ℕ) (mask : List Bool) (side : Bool) :
    maskedProd ws mask side =
      match ws, mask with
      | [], _ => 1
      | _, [] => 1
      | w :: ws', b :: bs' => (if b = side then w else 1) * maskedProd ws' bs' side := by
  cases ws <;> cases mask <;> rfl

/-- Empty-list simplification for `Computability.maskedProd`. -/
@[simp, grind =]
lemma maskedProd_nil (m : List Bool) (s : Bool) : maskedProd [] m s = 1 := by rfl

/-- Empty-mask simplification for `Computability.maskedProd`. -/
@[simp, grind =]
lemma maskedProd_nil_right (ws : List ℕ) (s : Bool) : maskedProd ws [] s = 1 := by
  cases ws <;> rfl

/-- Cons-step simplification for `Computability.maskedProd`. -/
@[simp, grind =]
lemma maskedProd_cons (w : ℕ) (ws : List ℕ) (b : Bool) (bs : List Bool) (s : Bool) :
    maskedProd (w :: ws) (b :: bs) s = (if b = s then w else 1) * maskedProd ws bs s := by rfl

/-- Complementary masks partition the total product `ws.prod`. -/
theorem maskedProd_true_mul_false (ws : List ℕ) (mask : List Bool)
    (h : mask.length = ws.length) :
    maskedProd ws mask true * maskedProd ws mask false = ws.prod := by
  induction ws generalizing mask with
  | nil => simp
  | cons w ws ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have ih' := ih bs (by simpa using h)
      cases b <;>
        simp only [maskedProd_cons, List.prod_cons, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, one_mul]
      · rw [← ih']; ring
      · rw [← ih']; ring

/-- The binary **Product Partition** decision language: lists `ws : List ℕ` of length at least `2`
with positive entries (`∀ w ∈ ws, 1 ≤ w`) admitting a bipartition into two sublists with equal
product. -/
def productPartitionLanguage : Set (List ℕ) :=
  {ws : List ℕ | 2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
    ∃ mask : List Bool, mask.length = ws.length ∧
      maskedProd ws mask true = maskedProd ws mask false}

/-- Definitional unfolding of `Computability.productPartitionLanguage`. -/
lemma productPartitionLanguage_def :
    productPartitionLanguage =
      {ws : List ℕ | 2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
        ∃ mask : List Bool, mask.length = ws.length ∧
          maskedProd ws mask true = maskedProd ws mask false} := by
  rfl

/-- Membership characterization for `Computability.productPartitionLanguage`. -/
@[simp, grind =]
theorem mem_productPartitionLanguage_iff (ws : List ℕ) :
    ws ∈ productPartitionLanguage ↔
      2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
        ∃ mask : List Bool, mask.length = ws.length ∧
          maskedProd ws mask true = maskedProd ws mask false := by
  rfl

private lemma maskedProd_eq_prod_fin (ws : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ws.length) :
    maskedProd ws mask side =
      ∏ i : Fin ws.length, if mask.getD i.1 false = side then ws[i] else 1 := by
  induction ws generalizing mask with
  | nil => simp
  | cons w ws ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have hp : (∏ i : Fin (w :: ws).length,
          if (b :: bs).getD i.1 false = side then (w :: ws)[i] else 1) =
          (if b = side then w else 1) *
            ∏ i : Fin ws.length, if bs.getD i.1 false = side then ws[i] else 1 :=
        Fin.prod_univ_succ (n := ws.length) fun i : Fin (ws.length + 1) ↦
          if (b :: bs).getD i.1 false = side then (w :: ws)[i] else 1
      rw [maskedProd_cons, hp, ih bs (by simpa using h)]

/-- Finite-subset characterization of `Computability.productPartitionLanguage` via complementary
`Finset (Fin ws.length)` products. -/
theorem mem_productPartitionLanguage_iff_finset (ws : List ℕ) :
    ws ∈ productPartitionLanguage ↔
      2 ≤ ws.length ∧ (∀ w ∈ ws, 1 ≤ w) ∧
        ∃ E : Finset (Fin ws.length), ∏ i ∈ E, ws[i] = ∏ i ∈ Eᶜ, ws[i] := by
  rw [mem_productPartitionLanguage_iff]
  refine ⟨fun ⟨h2, hpos, mask, hlen, heq⟩ ↦ ?_, fun ⟨h2, hpos, E, hE⟩ ↦ ?_⟩
  · let E : Finset (Fin ws.length) := Finset.univ.filter fun i ↦ mask.getD i.1 false = true
    have hT : maskedProd ws mask true = ∏ i ∈ E, ws[i] := by
      rw [maskedProd_eq_prod_fin ws mask true hlen, ← Finset.prod_filter]
    have hF : maskedProd ws mask false = ∏ i ∈ Eᶜ, ws[i] := by
      rw [maskedProd_eq_prod_fin ws mask false hlen, ← Finset.prod_filter]
      congr 1; ext i; simp [E]
    exact ⟨h2, hpos, E, hT.symm.trans (heq.trans hF)⟩
  · let mask : List Bool := (List.finRange ws.length).map fun i ↦ decide (i ∈ E)
    have hget : ∀ i : Fin ws.length, mask.getD i.1 false = decide (i ∈ E) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
    refine ⟨h2, hpos, mask, by simp [mask], ?_⟩
    rw [maskedProd_eq_prod_fin ws mask true (by simp [mask]),
      maskedProd_eq_prod_fin ws mask false (by simp [mask]),
      ← Finset.prod_filter, ← Finset.prod_filter,
      show Finset.univ.filter (fun i : Fin ws.length ↦ mask.getD i.1 false = true) = E by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, decide_eq_true_eq],
      show Finset.univ.filter (fun i : Fin ws.length ↦ mask.getD i.1 false = false) = Eᶜ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget,
          decide_eq_false_iff_not, Finset.mem_compl],
      hE]

/-! ### 2. Polynomial-Time Subset Product and Unconditional $\mathrm{NP}$ Membership -/

section PolyTimeHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma maskedProd_eq_prod_range (ws : List ℕ) (mask : List Bool) (side : Bool) :
    maskedProd ws mask side = ∏ i ∈ Finset.range ws.length,
      if i < mask.length ∧ mask.getD i false = side then ws.getD i 0 else 1 := by
  induction ws generalizing mask with
  | nil => simp
  | cons w ws ih =>
    cases mask with
    | nil =>
      rw [maskedProd_nil_right]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by simp
    | cons b bs =>
      rw [maskedProd_cons, List.length_cons, Finset.prod_range_succ']
      simp only [List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero, true_and,
        List.getD_cons_succ, Nat.add_lt_add_iff_right]
      rw [ih bs, mul_comm]

private lemma sum_length_encodeBinaryNat_le (ws : List ℕ) :
    ∑ i ∈ Finset.range ws.length, (encodeBinaryNat (ws.getD i 0)).length ≤
      (encodeBinaryNatList ws).length := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ _ => simp; omega
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, encodeBinaryNatList_cons,
      List.length_append, List.length_append, hfm]
    have hcongr :
        ∑ i ∈ Finset.range ws.length, (encodeBinaryNat ((w :: ws).getD (i + 1) 0)).length =
          ∑ i ∈ Finset.range ws.length, (encodeBinaryNat (ws.getD i 0)).length :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr]
    simp only [List.length_cons, List.length_nil]
    omega

private lemma partialMaskedProd_le_two_pow (ws : List ℕ) (mask : List Bool) (side : Bool)
    (k : ℕ) :
    (∏ i ∈ Finset.range k,
      if i < mask.length ∧ mask.getD i false = side then ws.getD i 0 else 1) ≤
      2 ^ ∑ i ∈ Finset.range k, (encodeBinaryNat (ws.getD i 0)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]
    refine Nat.mul_le_mul ih ?_
    split_ifs
    · exact (lt_two_pow_length_encodeBinaryNat (ws.getD k 0)).le
    · exact Nat.one_le_two_pow

end PolyTimeHelpers

/-- Computing `maskedProd ws mask side` under `encodeBinaryNatList × id` is computable in
polynomial time into `encodeBinaryNat`. -/
theorem computableInPolyTime_maskedProd_binary (side : Bool) :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ maskedProd p.1 p.2 side) := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let encS := encodeProdList enc1 (id : List Bool → List Bool)
  let step : ((List ℕ × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    if decide (q.1.2 < q.1.1.2.length) && (q.1.1.2.getD q.1.2 false == side) then
      encodeBinaryNat (natOfBits q.2 * q.1.1.1.getD q.1.2 0)
    else q.2
  have hmaskLen : ComputableInPolyTime encS unaryUnit
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ q.1.1.2.length) :=
    (pfst.comp (pfst.comp psnd)).comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hidx : ComputableInPolyTime encS encodeBool
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ decide (q.1.2 < q.1.1.2.length)) :=
    ((pfst.comp psnd).prodMk hmaskLen).comp computableInPolyTime_lt_unary
  have hgetBool : ComputableInPolyTime encS encodeBool
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
    ((pfst.comp (pfst.comp psnd)).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hbit : ComputableInPolyTime encS encodeBool
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦
        q.1.1.2.getD q.1.2 false == side) :=
    hgetBool.beq_bool (pconst side)
  have hacc : ComputableInPolyTime encS encodeBinaryNat
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ natOfBits q.2) :=
    psnd.comp natOfBitsPoly
  have helem : ComputableInPolyTime encS encodeBinaryNat
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 0) :=
    ((pfst.comp (pfst.comp pfst)).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hmul : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((List ℕ × List Bool) × ℕ) × List Bool ↦
        encodeBinaryNat (natOfBits q.2 * q.1.1.1.getD q.1.2 0)) :=
    ((hacc.prodMk helem).comp computableInPolyTime_mul_binary).comp encBinPoly
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length) :=
    pfst.comp computableInPolyTime_length_binaryNatList
  have hinv : ∀ ws mask k,
      iterUnary step (fun _ ↦ encodeBinaryNat 1) (ws, mask) k =
        encodeBinaryNat (∏ i ∈ Finset.range k,
          if i < mask.length ∧ mask.getD i false = side then ws.getD i 0 else 1) := by
    intro ws mask k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [Finset.prod_range_succ, natOfBits_encodeBinaryNat]
      have hiff : ((decide (k < mask.length) && (mask.getD k false == side)) = true) ↔
          (k < mask.length ∧ mask.getD k false = side) := by
        simp [Bool.and_eq_true, beq_iff_eq]
      by_cases hk : k < mask.length ∧ mask.getD k false = side
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (fun h' ↦ hk (hiff.mp h')), ite_eq_right hk, mul_one]
  have hiter := hbound.iterate_unary (pconst (encodeBinaryNat 1))
    (ComputableInPolyTime.ite (hidx.and hbit) hmul psnd)
    (Polynomial.X + Polynomial.C 1) fun ⟨ws, mask⟩ j hj ↦ by
      rw [hinv ws mask j]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, enc,
        length_encodeProdList, id_eq]
      have hpow : 2 ^ ∑ i ∈ Finset.range j, (encodeBinaryNat (ws.getD i 0)).length ≤
          2 ^ (encodeBinaryNatList ws).length := by
        refine Nat.pow_le_pow_right (by decide) ?_
        exact (Finset.sum_le_sum_of_subset (Finset.range_mono hj)).trans
          (sum_length_encodeBinaryNat_le ws)
      have hpos : 0 < 2 ^ (encodeBinaryNatList ws).length := Nat.two_pow_pos _
      have hlt :
          (∏ i ∈ Finset.range j,
            if i < mask.length ∧ mask.getD i false = side then ws.getD i 0 else 1) <
            2 ^ ((encodeBinaryNatList ws).length + 1) := by
        have h1 := (partialMaskedProd_le_two_pow ws mask side j).trans hpow
        rw [pow_succ']
        omega
      exact (length_encodeBinaryNat_le_of_lt_two_pow _ _ hlt).trans (by omega)
  refine (hiter.comp natOfBitsPoly).of_eq fun ⟨ws, mask⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hinv ws mask ws.length, natOfBits_encodeBinaryNat, maskedProd_eq_prod_range]

/-- `Computability.productPartitionLanguage` belongs unconditionally to
`Computability.InNP encodeBinaryNatList`. -/
theorem productPartitionLanguage_inNP :
    InNP encodeBinaryNatList productPartitionLanguage := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  have hws : ComputableInPolyTime enc encodeBinaryNatList (fun p : List ℕ × List Bool ↦ p.1) :=
    pfst
  have hwsLen : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length) :=
    hws.comp computableInPolyTime_length_binNatList
  have hmaskLen : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hlen2 : ComputableInPolyTime enc encodeBool
      (fun p : List ℕ × List Bool ↦ decide (2 ≤ p.1.length)) :=
    ((pconst 2).prodMk hwsLen).comp computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime enc encodeBool
      (fun p : List ℕ × List Bool ↦ (List.range p.1.length).all fun j ↦ decide (1 ≤
        p.1.getD j 0)) :=
    hwsLen.forall_lt (((pconst 1).prodMk
      (((pfst.comp hws).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binary)
  have hmaskEq : ComputableInPolyTime enc encodeBool
      (fun p : List ℕ × List Bool ↦ decide (p.2.length = p.1.length)) :=
    (hmaskLen.prodMk hwsLen).comp computableInPolyTime_eq_unary
  have hprodEq : ComputableInPolyTime enc encodeBool
      (fun p : List ℕ × List Bool ↦
        decide (maskedProd p.1 p.2 true = maskedProd p.1 p.2 false)) :=
    ((computableInPolyTime_maskedProd_binary true).prodMk
      (computableInPolyTime_maskedProd_binary false)).comp computableInPolyTime_eq_binary
  refine inNP_iff.mpr ⟨Polynomial.X, _, (((hlen2.and hallPos).and hmaskEq).and hprodEq),
    fun ws ↦ ?_⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨mask, _, hV⟩ ↦ ?_⟩
  · obtain ⟨h2, hpos, mask, hlen, hprod⟩ := (mem_productPartitionLanguage_iff ws).mp hmem
    refine ⟨mask, ?_, ?_⟩
    · simp only [Polynomial.eval_X]
      exact hlen ▸ length_le_length_encodeBinaryNatList ws
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨h2, (forall_mem_one_le_iff_all_range ws).mp hpos⟩, hlen⟩, hprod⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨h2, hall⟩, hlen⟩, hprod⟩ := hV
    exact (mem_productPartitionLanguage_iff ws).mpr
      ⟨h2, (forall_mem_one_le_iff_all_range ws).mpr hall, mask, hlen, hprod⟩

/-! ### 3. Square-Product Necessity and Concrete Sharpness Witnesses -/

/-- Necessity of square total product: if `ws.prod` is not a perfect square in `ℕ`, then
`ws ∉ Computability.productPartitionLanguage`. -/
theorem not_mem_productPartitionLanguage_of_not_isSquare_prod (ws : List ℕ)
    (hnsq : ¬ ∃ r : ℕ, r * r = ws.prod) :
    ws ∉ productPartitionLanguage := by
  rintro ⟨_, _, mask, hlen, heq⟩
  refine hnsq ⟨maskedProd ws mask true, ?_⟩
  calc maskedProd ws mask true * maskedProd ws mask true
      = maskedProd ws mask true * maskedProd ws mask false := by rw [heq]
    _ = ws.prod := maskedProd_true_mul_false ws mask hlen

/-- Positive non-vacuity witnesses for `Computability.productPartitionLanguage`:
`[2, 3, 6]` ($2 \cdot 3 = 6$) and `[4, 9, 6, 6]` ($4 \cdot 9 = 6 \cdot 6$). -/
theorem productPartitionLanguage_witness_mem :
    ([2, 3, 6] : List ℕ) ∈ productPartitionLanguage ∧
      ([4, 9, 6, 6] : List ℕ) ∈ productPartitionLanguage := by
  refine ⟨⟨by decide, fun w hw ↦ by simp at hw; omega, ⟨[true, true, false], rfl, rfl⟩⟩,
    ⟨by decide, fun w hw ↦ by simp at hw; omega, ⟨[true, true, false, false], rfl, rfl⟩⟩⟩

/-- Negative sharpness witnesses for `Computability.productPartitionLanguage`:
`[2, 3]` (product `6`, non-square), `[1]` (length `< 2`), `[0, 2, 0]` (contains `0`), and
`[2, 2, 9]` (square total product `36 = 6 * 6`, yet no equal-product bipartition). -/
theorem productPartitionLanguage_witness_not_mem :
    ([2, 3] : List ℕ) ∉ productPartitionLanguage ∧
      ([1] : List ℕ) ∉ productPartitionLanguage ∧
      ([0, 2, 0] : List ℕ) ∉ productPartitionLanguage ∧
      ([2, 2, 9] : List ℕ) ∉ productPartitionLanguage := by
  have h23 : ([2, 3] : List ℕ) ∉ productPartitionLanguage := by
    refine not_mem_productPartitionLanguage_of_not_isSquare_prod [2, 3] fun ⟨r, hr⟩ ↦ ?_
    simp only [List.prod_cons, List.prod_nil, mul_one] at hr
    match r with
    | 0 | 1 | 2 => simp at hr
    | r + 3 => nlinarith
  have h1 : ([1] : List ℕ) ∉ productPartitionLanguage := by
    rintro ⟨h2, _⟩
    simp at h2
  have h020 : ([0, 2, 0] : List ℕ) ∉ productPartitionLanguage := by
    rintro ⟨_, hpos, _⟩
    have := hpos 0 (by simp)
    omega
  have h229 : ([2, 2, 9] : List ℕ) ∉ productPartitionLanguage := by
    rintro ⟨_, _, mask, hlen, heq⟩
    rcases mask with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;> simp at hlen
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at heq
  exact ⟨h23, h1, h020, h229⟩

/-! ### 4. $\mathrm{NP}$-Hardness (Ng et al. 2010) and $\mathrm{NP}$-Completeness -/

section NPHardnessReduction

private noncomputable def nthPrimeNat (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private lemma nthPrimeNat_prime (k : ℕ) : (nthPrimeNat k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nthPrimeNat_strictMono : StrictMono nthPrimeNat :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrimeNat_pos (k : ℕ) : 0 < nthPrimeNat k :=
  (nthPrimeNat_prime k).pos

private lemma count_nthPrimeNat (k : ℕ) : Nat.count Nat.Prime (nthPrimeNat k) = k :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k

private lemma list_prod_le_pow_length (L : List ℕ) (P : ℕ) (hL : ∀ x ∈ L, x ≤ P) :
    L.prod ≤ P ^ L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hL a (by simp)) (ih fun x hx ↦ hL x (by simp [hx]))

private lemma length_primesUpTo_eq_count (P : ℕ) :
    (PaperLib.Nat.primesUpTo P).length = Nat.count Nat.Prime (P + 1) := by
  rw [Nat.count_eq_card_filter_range,
    ← List.toFinset_card_of_nodup (PaperLib.Nat.nodup_primesUpTo P)]
  congr 1
  ext q
  simp only [List.mem_toFinset, PaperLib.Nat.mem_primesUpTo, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, and_comm]

private lemma nthPrimeNat_le_poly (k : ℕ) : nthPrimeNat k ≤ 64 * (k + 20) ^ 2 + 4 := by
  set x := k + 20 with hx_def
  set K := 16 * x ^ 2 with hK_def
  set P := 4 * K + 4 with hP_def
  have hP_eq : P = 64 * (k + 20) ^ 2 + 4 := by rw [hP_def, hK_def, hx_def]; ring
  have hP_ge : 25000 ≤ P := by nlinarith
  have htwo : 2 ^ K ≤ primorial P := by
    have h := PaperLib.Nat.two_pow_le_primorial K
    rwa [show max 25000 (4 * K + 4) = P from max_eq_right hP_ge] at h
  have hprim : primorial P ≤ P ^ Nat.count Nat.Prime (P + 1) := by
    rw [← PaperLib.Nat.prod_primesUpTo P, ← length_primesUpTo_eq_count P]
    exact list_prod_le_pow_length (PaperLib.Nat.primesUpTo P) P fun q hq ↦
      (PaperLib.Nat.mem_primesUpTo.mp hq).2
  have hP_le : P ≤ x ^ 4 := by nlinarith
  have hPk_lt : P ^ k < 2 ^ K := by
    have h1 : P ^ k ≤ (x ^ 4) ^ k := Nat.pow_le_pow_left hP_le k
    have h2 : (x ^ 4) ^ k = x ^ (4 * k) := by rw [← pow_mul]
    have h3 : x ^ (4 * k) ≤ (2 ^ x) ^ (4 * k) :=
      Nat.pow_le_pow_left Nat.lt_two_pow_self.le (4 * k)
    have h4 : (2 ^ x) ^ (4 * k) = 2 ^ (x * (4 * k)) := by rw [← pow_mul]
    have h5 : 2 ^ (x * (4 * k)) < 2 ^ K :=
      Nat.pow_lt_pow_right (by decide) (by nlinarith)
    omega
  have hlt_pow : P ^ k < P ^ Nat.count Nat.Prime (P + 1) := lt_of_lt_of_le hPk_lt (htwo.trans hprim)
  have hk_lt : k < Nat.count Nat.Prime (P + 1) := by
    by_contra hle
    push Not at hle
    exact absurd hlt_pow (not_lt_of_ge (Nat.pow_le_pow_right (by omega) hle))
  have hnth_lt : nthPrimeNat k < P + 1 := Nat.nth_lt_of_lt_count hk_lt
  omega

private lemma decide_prime_eq_all (d : ℕ) :
    decide d.Prime =
      (decide (2 ≤ d) &&
        (List.range d).all fun k ↦ decide (k < 2) || !(decide (d % k = 0))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.prime_def_lt]
  refine ⟨fun ⟨h2, hdiv⟩ ↦ ⟨h2, fun k hk ↦ ?_⟩, fun ⟨h2, hall⟩ ↦ ⟨h2, fun m hm hmd ↦ ?_⟩⟩
  · by_cases hk2 : k < 2
    · exact Or.inl hk2
    · refine Or.inr fun hmod ↦ ?_
      have h1 := hdiv k hk (Nat.dvd_of_mod_eq_zero hmod)
      omega
  · rcases hall m hm with hm2 | hmod
    · rcases m with _ | _ | _
      · exact absurd (zero_dvd_iff.mp hmd) (by omega)
      · rfl
      · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hmd) hmod

private lemma computableInPolyTime_isPrime_unary :
    ComputableInPolyTime unaryUnit encodeBool (fun d : ℕ ↦ decide d.Prime) := by
  have h2le : ComputableInPolyTime unaryUnit encodeBool (fun d : ℕ ↦ decide (2 ≤ d)) :=
    ((pconst 2).prodMk (computableInPolyTime_id unaryUnit)).comp computableInPolyTime_le_unary
  have hk2 : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.2 < 2)) :=
    (psnd.prodMk (pconst 2)).comp computableInPolyTime_lt_unary
  have hmod0 : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.1 % p.2 = 0)) :=
    (computableInPolyTime_mod_unary.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hall := (computableInPolyTime_id unaryUnit).forall_lt (hk2.or hmod0.not)
  exact (h2le.and hall).of_eq fun d ↦ (decide_prime_eq_all d).symm

private lemma count_prime_eq_filter_length (n : ℕ) :
    Nat.count Nat.Prime n = ((List.range n).filter fun d ↦ decide d.Prime).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hp : n.Prime <;> simp [hp]

private lemma computableInPolyTime_countPrime_unary :
    ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ Nat.count Nat.Prime n) :=
  ((computableInPolyTime_id unaryUnit).count_lt
    (psnd.comp computableInPolyTime_isPrime_unary)).of_eq fun n ↦
    (count_prime_eq_filter_length n).symm

private lemma filter_range_lt (B p : ℕ) (hp : p ≤ B) :
    (List.range B).filter (fun d ↦ decide (d < p)) = List.range p := by
  induction B with
  | zero =>
    have : p = 0 := by omega
    subst this; rfl
  | succ B ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : B < p
    · have hpB : p = B + 1 := by omega
      subst hpB
      have hself : (List.range B).filter (fun d ↦ decide (d < B + 1)) = List.range B :=
        List.filter_eq_self.mpr fun d hd ↦ by simp only [List.mem_range] at hd; simp; omega
      rw [hself, List.range_succ]
      simp
    · rw [ih (by omega)]
      simp [hlt]

private lemma nthPrimeNat_eq_count_filter (k : ℕ) :
    nthPrimeNat k =
      ((List.range (64 * (k + 20) ^ 2 + 5)).filter
        fun d ↦ decide (Nat.count Nat.Prime (d + 1) ≤ k)).length := by
  have hle : nthPrimeNat k ≤ 64 * (k + 20) ^ 2 + 5 := by
    have := nthPrimeNat_le_poly k; omega
  have hiff : ∀ d : ℕ, decide (Nat.count Nat.Prime (d + 1) ≤ k) = decide (d < nthPrimeNat k) := by
    intro d
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hck
      by_contra hge
      push Not at hge
      have h1 : nthPrimeNat k + 1 ≤ d + 1 := by omega
      have h2 := Nat.count_monotone Nat.Prime h1
      rw [Nat.count_succ, ite_eq_left (nthPrimeNat_prime k), count_nthPrimeNat] at h2
      omega
    · intro hdl
      have h2 := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hdl)
      rwa [count_nthPrimeNat] at h2
  have hfilt :
      (List.range (64 * (k + 20) ^ 2 + 5)).filter
          (fun d ↦ decide (Nat.count Nat.Prime (d + 1) ≤ k)) =
        (List.range (64 * (k + 20) ^ 2 + 5)).filter (fun d ↦ decide (d < nthPrimeNat k)) := by
    congr 1; funext d; exact hiff d
  rw [hfilt, filter_range_lt _ _ hle, List.length_range]

private lemma computableInPolyTime_nthPrimeNat_unary :
    ComputableInPolyTime unaryUnit unaryUnit nthPrimeNat := by
  have hadd20 : ComputableInPolyTime unaryUnit unaryUnit (fun k : ℕ ↦ k + 20) :=
    ((computableInPolyTime_id unaryUnit).prodMk (pconst 20)).comp computableInPolyTime_add_unary
  have hsq : ComputableInPolyTime unaryUnit unaryUnit (fun k : ℕ ↦ (k + 20) ^ 2) :=
    ((hadd20.prodMk hadd20).comp computableInPolyTime_mul_unary).of_eq fun k ↦ by
      dsimp only [Function.comp_apply]; ring
  have hbound : ComputableInPolyTime unaryUnit unaryUnit (fun k : ℕ ↦ 64 * (k + 20) ^ 2 + 5) :=
    ((((pconst 64).prodMk hsq).comp computableInPolyTime_mul_unary).prodMk (pconst 5)).comp
      computableInPolyTime_add_unary
  have hcnt : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p : ℕ × ℕ ↦ Nat.count Nat.Prime (p.2 + 1)) :=
    (psnd.comp computableInPolyTime_succ_unary).comp computableInPolyTime_countPrime_unary
  have hpred : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (Nat.count Nat.Prime (p.2 + 1) ≤ p.1)) :=
    (hcnt.prodMk pfst).comp computableInPolyTime_le_unary
  exact (hbound.count_lt hpred).of_eq fun k ↦ (nthPrimeNat_eq_count_filter k).symm

private lemma maskedProd_replicate_true (ws : List ℕ) :
    maskedProd ws (List.replicate ws.length true) true = ws.prod := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.replicate_succ, ih]

private lemma computableInPolyTime_prod_binNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.prod := by
  have hmask : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ws : List ℕ ↦ List.replicate ws.length true) :=
    (computableInPolyTime_length_binaryNatList.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  exact (((computableInPolyTime_id encodeBinaryNatList).prodMk hmask).comp
    (computableInPolyTime_maskedProd_binary true)).of_eq fun ws ↦
    maskedProd_replicate_true ws

private noncomputable def x3cTripleWeight (t : ExactThreeCoverTriple) : ℕ :=
  nthPrimeNat t.a₁ * nthPrimeNat t.a₂ * nthPrimeNat t.a₃

private noncomputable def x3cTripleWeights (I : ExactThreeCoverInstance) : List ℕ :=
  I.triples.map x3cTripleWeight

private noncomputable def x3cTargetProd (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, nthPrimeNat i

private noncomputable def x3cToProductPartition (I : ExactThreeCoverInstance) : List ℕ :=
  if I.IsCanonical then
    let ws := x3cTripleWeights I
    let M := ws.prod
    let P := x3cTargetProd I.numElts
    let q := nthPrimeNat I.numElts
    ws ++ [q * M, q * (P * P)]
  else [2, 3]

private lemma x3cTripleWeight_pos (t : ExactThreeCoverTriple) : 0 < x3cTripleWeight t := by
  unfold x3cTripleWeight
  exact Nat.mul_pos (Nat.mul_pos (nthPrimeNat_pos _) (nthPrimeNat_pos _)) (nthPrimeNat_pos _)

private lemma x3cTripleWeights_prod_pos (I : ExactThreeCoverInstance) :
    0 < (x3cTripleWeights I).prod := by
  unfold x3cTripleWeights
  exact List.prod_pos fun w hw ↦ by
    rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
    exact x3cTripleWeight_pos t

private lemma x3cTargetProd_pos (n : ℕ) : 0 < x3cTargetProd n :=
  Finset.prod_pos fun i _ ↦ nthPrimeNat_pos i

private lemma x3cTargetProd_eq_prod_fin (n : ℕ) :
    x3cTargetProd n = ∏ x : Fin n, nthPrimeNat x.1 := by
  unfold x3cTargetProd
  exact (Fin.prod_univ_eq_prod_range nthPrimeNat n).symm

private lemma x3cTripleWeight_eq_prod_toFinset {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) :
    x3cTripleWeight t = ∏ x ∈ t.toFinset n, nthPrimeNat x.1 := by
  rw [ExactThreeCoverTriple.toFinset_eq_of_wellFormed ht]
  have h12 : (⟨t.a₁, ht.a₁_lt⟩ : Fin n) ∉
      ({⟨t.a₂, ht.a₂_lt⟩, ⟨t.a₃, ht.a₃_lt⟩} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have := ht.1; have := ht.2.1; omega
  have h23 : (⟨t.a₂, ht.a₂_lt⟩ : Fin n) ≠ ⟨t.a₃, ht.a₃_lt⟩ := by
    simp only [ne_eq, Fin.ext_iff]; exact Nat.ne_of_lt ht.2.1
  rw [Finset.prod_insert h12, Finset.prod_pair h23, x3cTripleWeight]
  ring

private lemma maskedProd_append (ws₁ ws₂ : List ℕ) (m₁ m₂ : List Bool) (s : Bool)
    (h : m₁.length = ws₁.length) :
    maskedProd (ws₁ ++ ws₂) (m₁ ++ m₂) s = maskedProd ws₁ m₁ s * maskedProd ws₂ m₂ s := by
  induction ws₁ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons w ws₁ ih =>
    cases m₁ with
    | nil => simp at h
    | cons b m₁ =>
      simp only [List.cons_append, maskedProd_cons, ih m₁ (by simpa using h)]
      ring

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {L : List ℕ} (h : p ∣ L.prod) :
    ∃ x ∈ L, p ∣ x := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    exact absurd h hp.not_dvd_one
  | cons a as ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, by simp, ha⟩
    · rcases ih has with ⟨x, hx, hpx⟩
      exact ⟨x, by simp [hx], hpx⟩

private lemma not_dvd_x3cTargetProd (n : ℕ) : ¬ nthPrimeNat n ∣ x3cTargetProd n := by
  intro hdvd
  have hrange : ∀ m ≤ n, ¬ nthPrimeNat n ∣ ∏ i ∈ Finset.range m, nthPrimeNat i := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact (nthPrimeNat_prime n).not_dvd_one
    | succ m ih =>
      rw [Finset.prod_range_succ]
      intro h
      rcases (nthPrimeNat_prime n).dvd_mul.mp h with h1 | h2
      · exact ih (by omega) h1
      · have hlt : nthPrimeNat m < nthPrimeNat n := nthPrimeNat_strictMono (by omega)
        exact absurd (Nat.le_of_dvd (nthPrimeNat_pos m) h2) (not_le_of_gt hlt)
  exact hrange n le_rfl hdvd

private lemma not_dvd_x3cTripleWeights_prod {I : ExactThreeCoverInstance} (hI : I.IsWellFormed) :
    ¬ nthPrimeNat I.numElts ∣ (x3cTripleWeights I).prod := by
  intro hdvd
  unfold x3cTripleWeights at hdvd
  rcases prime_dvd_list_prod (nthPrimeNat_prime I.numElts) hdvd with ⟨w, hw, hwdvd⟩
  rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
  have hwf := hI.2 t ht
  unfold x3cTripleWeight at hwdvd
  have hq := nthPrimeNat_prime I.numElts
  rcases hq.dvd_mul.mp hwdvd with h12 | h3
  · rcases hq.dvd_mul.mp h12 with h1 | h2
    · exact absurd (Nat.le_of_dvd (nthPrimeNat_pos _) h1)
        (not_le_of_gt (nthPrimeNat_strictMono hwf.a₁_lt))
    · exact absurd (Nat.le_of_dvd (nthPrimeNat_pos _) h2)
        (not_le_of_gt (nthPrimeNat_strictMono hwf.a₂_lt))
  · exact absurd (Nat.le_of_dvd (nthPrimeNat_pos _) h3)
      (not_le_of_gt (nthPrimeNat_strictMono hwf.a₃_lt))

private lemma factorization_x3cTripleWeight {n : ℕ} {t : ExactThreeCoverTriple}
    (ht : t.WellFormed n) (x : Fin n) :
    (x3cTripleWeight t).factorization (nthPrimeNat x.1) =
      if x ∈ t.toFinset n then 1 else 0 := by
  rw [x3cTripleWeight_eq_prod_toFinset ht,
    Nat.factorization_prod (fun y _ ↦ (nthPrimeNat_pos y.1).ne'), Finset.sum_apply']
  have hterm : ∀ y ∈ t.toFinset n,
      (nthPrimeNat y.1).factorization (nthPrimeNat x.1) = if y = x then 1 else 0 := by
    intro y _
    rw [(nthPrimeNat_prime y.1).factorization, Finsupp.single_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : nthPrimeNat y.1 ≠ nthPrimeNat x.1 := fun h ↦
        hyx (Fin.ext (nthPrimeNat_strictMono.injective h))
      simp [hyx, hne]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma factorization_x3cTargetProd {n : ℕ} (x : Fin n) :
    (x3cTargetProd n).factorization (nthPrimeNat x.1) = 1 := by
  rw [x3cTargetProd_eq_prod_fin n,
    Nat.factorization_prod (fun y _ ↦ (nthPrimeNat_pos y.1).ne'), Finset.sum_apply']
  have hterm : ∀ y ∈ (Finset.univ : Finset (Fin n)),
      (nthPrimeNat y.1).factorization (nthPrimeNat x.1) = if y = x then 1 else 0 := by
    intro y _
    rw [(nthPrimeNat_prime y.1).factorization, Finsupp.single_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : nthPrimeNat y.1 ≠ nthPrimeNat x.1 := fun h ↦
        hyx (Fin.ext (nthPrimeNat_strictMono.injective h))
      simp [hyx, hne]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma x3cToProductPartition_mem_iff (I : ExactThreeCoverInstance) :
    x3cToProductPartition I ∈ productPartitionLanguage ↔
      I ∈ canonicalExactThreeCoverLanguage := by
  rw [mem_canonicalExactThreeCoverLanguage_iff]
  by_cases hcan : I.IsCanonical
  · simp only [x3cToProductPartition, hcan, ↓reduceIte, true_and]
    set ws := x3cTripleWeights I
    set M := ws.prod
    set P := x3cTargetProd I.numElts
    set q := nthPrimeNat I.numElts
    set W := ws ++ [q * M, q * (P * P)]
    have hM_pos : 0 < M := x3cTripleWeights_prod_pos I
    have hP_pos : 0 < P := x3cTargetProd_pos I.numElts
    have hq_pos : 0 < q := nthPrimeNat_pos I.numElts
    have hW_len : 2 ≤ W.length := by simp [W]
    have hW_pos : ∀ w ∈ W, 1 ≤ w := by
      intro w hw
      simp only [W, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
        exact x3cTripleWeight_pos t
      · exact Nat.mul_pos hq_pos hM_pos
      · exact Nat.mul_pos hq_pos (Nat.mul_pos hP_pos hP_pos)
    have hW_prod : W.prod = (q * M * P) * (q * M * P) := by
      simp only [W, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hinj : Function.Injective
        (fun j : Fin I.triples.length ↦ (I.triples[j]).toFinset I.numElts) := by
      intro j₁ j₂ hEq
      have htEq : I.triples[j₁] = I.triples[j₂] :=
        ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts
          (hcan.1.2 _ (List.getElem_mem j₁.2)) (hcan.1.2 _ (List.getElem_mem j₂.2)) hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hcan.nodup_triples).mp htEq)
    constructor
    · intro hmem
      obtain ⟨_, _, mask, hmlen, hmeq⟩ := (mem_productPartitionLanguage_iff W).mp hmem
      have hWlen_eq : W.length = ws.length + 2 := by simp [W]
      have hm_take : mask.take ws.length ++ mask.drop ws.length = mask := List.take_append_drop _ _
      set m := mask.take ws.length
      have hm_len : m.length = ws.length := by
        simp [m, hmlen, hWlen_eq]
      have hdrop_len : (mask.drop ws.length).length = 2 := by
        simp [hmlen, hWlen_eq]
      obtain ⟨b₁, b₂, hdrop⟩ : ∃ b₁ b₂ : Bool, mask.drop ws.length = [b₁, b₂] := by
        rcases h : mask.drop ws.length with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩ <;>
          simp [h] at hdrop_len ⊢
      have hmask_split : mask = m ++ [b₁, b₂] := by rw [← hm_take, hdrop]
      have hsq : maskedProd W mask true * maskedProd W mask true =
          (q * M * P) * (q * M * P) := by
        calc maskedProd W mask true * maskedProd W mask true
            = maskedProd W mask true * maskedProd W mask false := by rw [hmeq]
          _ = W.prod := maskedProd_true_mul_false W mask hmlen
          _ = (q * M * P) * (q * M * P) := hW_prod
      have hval_true : maskedProd W mask true = q * M * P := by
        rcases lt_trichotomy (maskedProd W mask true) (q * M * P) with hlt | heq | hgt
        · exact absurd hsq (Nat.ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
        · exact heq
        · exact absurd hsq (Nat.ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
      have hval_false : maskedProd W mask false = q * M * P := hmeq ▸ hval_true
      have hval : ∀ s : Bool, maskedProd W mask s = q * M * P := by
        intro s; cases s <;> assumption
      have hq_ndvd : ¬ q ∣ M * P := fun hdvd ↦ by
        rcases (nthPrimeNat_prime I.numElts).dvd_mul.mp hdvd with hM | hP
        · exact not_dvd_x3cTripleWeights_prod hcan.1 hM
        · exact not_dvd_x3cTargetProd I.numElts hP
      have hb_ne : b₁ ≠ b₂ := by
        intro hbeq
        have hside := hval b₁
        rw [hmask_split, maskedProd_append ws [q * M, q * (P * P)] m [b₁, b₂] b₁ hm_len] at hside
        simp only [hbeq, maskedProd_cons, maskedProd_nil, ↓reduceIte, mul_one] at hside
        have hq2 : q * q ∣ q * M * P := by
          refine ⟨maskedProd ws m b₂ * M * (P * P), ?_⟩
          linarith
        have : q ∣ M * P := by
          rcases hq2 with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have : q * (M * P) = q * (q * c) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hq_pos this
        exact hq_ndvd this
      have hside_b1 := hval b₁
      rw [hmask_split, maskedProd_append ws [q * M, q * (P * P)] m [b₁, b₂] b₁ hm_len] at hside_b1
      have hb2_ne : (b₂ = b₁) = False := propext ⟨fun h ↦ hb_ne h.symm, False.elim⟩
      simp only [maskedProd_cons, maskedProd_nil, ↓reduceIte, hb2_ne, mul_one] at hside_b1
      have hmp_eq : maskedProd ws m b₁ = P := by
        have : (q * M) * maskedProd ws m b₁ = (q * M) * P := by linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq_pos hM_pos) this
      let F : Finset (Fin I.triples.length) :=
        Finset.univ.filter fun j ↦ m.getD j.1 false = b₁
      have hws_len : ws.length = I.triples.length := by simp [ws, x3cTripleWeights]
      have hprod_F : ∏ j ∈ F, x3cTripleWeight (I.triples[j]) = P := by
        rw [← hmp_eq, maskedProd_eq_prod_fin ws m b₁ hm_len, ← Finset.prod_filter]
        refine Finset.prod_equiv (finCongr hws_len).symm ?_ ?_
        · intro j; simp [F, finCongr]
        · intro j _
          change x3cTripleWeight I.triples[j.1] = (I.triples.map x3cTripleWeight)[j.1]
          rw [List.getElem_map]
      let C : Finset (Finset (Fin I.numElts)) :=
        F.image fun j ↦ (I.triples[j]).toFinset I.numElts
      refine ⟨C, ?_, fun x ↦ ?_⟩
      · intro S hS
        rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
        exact ExactThreeCoverInstance.mem_collection_iff.mpr
          ⟨I.triples[j], List.getElem_mem j.2, rfl⟩
      · have hcard : (F.filter fun j ↦ x ∈ (I.triples[j]).toFinset I.numElts).card = 1 := by
          have hfac := congrArg (fun k ↦ k.factorization (nthPrimeNat x.1)) hprod_F
          rw [factorization_x3cTargetProd x,
            Nat.factorization_prod (fun j _ ↦ (x3cTripleWeight_pos _).ne'),
            Finset.sum_apply'] at hfac
          have hsum :
              ∑ j ∈ F, (x3cTripleWeight (I.triples[j])).factorization (nthPrimeNat x.1) =
                (F.filter fun j ↦ x ∈ (I.triples[j]).toFinset I.numElts).card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact factorization_x3cTripleWeight (hcan.1.2 _ (List.getElem_mem j.2)) x
          omega
        rcases Finset.card_eq_one.mp hcard with ⟨j₀, hj₀⟩
        have hj₀_mem : j₀ ∈ F ∧ x ∈ (I.triples[j₀]).toFinset I.numElts :=
          Finset.mem_filter.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
        refine ⟨(I.triples[j₀]).toFinset I.numElts,
          ⟨Finset.mem_image_of_mem _ hj₀_mem.1, hj₀_mem.2⟩, ?_⟩
        rintro S ⟨hSC, hxS⟩
        rcases Finset.mem_image.mp hSC with ⟨j, hjF, rfl⟩
        have hj_in : j ∈ F.filter fun j ↦ x ∈ (I.triples[j]).toFinset I.numElts :=
          Finset.mem_filter.mpr ⟨hjF, hxS⟩
        rw [hj₀, Finset.mem_singleton] at hj_in
        rw [hj_in]
    · rintro ⟨C, hC⟩
      have hC_disj := (I.isExactCover_iff_pairwiseDisjoint_biUnion C).mp hC
      let m : List Bool := I.triples.map fun t ↦ decide (t.toFinset I.numElts ∈ C)
      have hm_len : m.length = ws.length := by simp [m, ws, x3cTripleWeights]
      have hws_len : ws.length = I.triples.length := by simp [ws, x3cTripleWeights]
      let F : Finset (Fin I.triples.length) :=
        Finset.univ.filter fun j ↦ (I.triples[j]).toFinset I.numElts ∈ C
      have himg : F.image (fun j ↦ (I.triples[j]).toFinset I.numElts) = C := by
        ext S
        simp only [Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjC, rfl⟩; exact hjC
        · intro hSC
          rcases ExactThreeCoverInstance.mem_collection_iff.mp (hC_disj.1 hSC) with ⟨t, ht, rfl⟩
          rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
          exact ⟨⟨idx, hidx⟩, hSC, rfl⟩
      have hmp_true : maskedProd ws m true = P := by
        rw [maskedProd_eq_prod_fin ws m true hm_len, ← Finset.prod_filter]
        have heqF : (∏ i ∈ Finset.univ.filter (fun i : Fin ws.length ↦ m.getD i.1 false = true),
            ws[i]) = ∏ j ∈ F, x3cTripleWeight (I.triples[j]) := by
          refine Finset.prod_equiv (finCongr hws_len) ?_ ?_
          · intro i
            have hi : i.1 < m.length := by omega
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, finCongr,
              Equiv.coe_fn_mk]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            simp [m]
          · intro i _
            change (I.triples.map x3cTripleWeight)[i.1] = x3cTripleWeight I.triples[i.1]
            rw [List.getElem_map]
        rw [heqF]
        calc ∏ j ∈ F, x3cTripleWeight (I.triples[j])
            = ∏ j ∈ F, ∏ x ∈ (I.triples[j]).toFinset I.numElts, nthPrimeNat x.1 :=
              Finset.prod_congr rfl fun j _ ↦
                x3cTripleWeight_eq_prod_toFinset (hcan.1.2 _ (List.getElem_mem j.2))
          _ = ∏ S ∈ C, ∏ x ∈ S, nthPrimeNat x.1 := by
              rw [← himg, Finset.prod_image fun j₁ _ j₂ _ h ↦ hinj h]
          _ = ∏ x ∈ C.biUnion id, nthPrimeNat x.1 := (Finset.prod_biUnion hC_disj.2.1).symm
          _ = ∏ x : Fin I.numElts, nthPrimeNat x.1 := by rw [hC_disj.2.2]
          _ = P := (x3cTargetProd_eq_prod_fin I.numElts).symm
      have hP_mul_false : P * maskedProd ws m false = M := by
        rw [← hmp_true]
        exact maskedProd_true_mul_false ws m hm_len
      refine (mem_productPartitionLanguage_iff W).mpr ⟨hW_len, hW_pos, m ++ [true, false], ?_, ?_⟩
      · simp [W, hm_len]
      · rw [maskedProd_append ws [q * M, q * (P * P)] m [true, false] true hm_len,
          maskedProd_append ws [q * M, q * (P * P)] m [true, false] false hm_len]
        simp only [maskedProd_cons, maskedProd_nil, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, mul_one, one_mul, hmp_true]
        calc P * (q * M)
            = q * P * M := by ring
          _ = q * P * (P * maskedProd ws m false) := by rw [hP_mul_false]
          _ = maskedProd ws m false * (q * (P * P)) := by ring
  · simp only [x3cToProductPartition, hcan, ↓reduceIte, false_and, iff_false]
    exact productPartitionLanguage_witness_not_mem.1

private lemma x3cTripleWeights_eq_map_range (I : ExactThreeCoverInstance) :
    x3cTripleWeights I =
      (List.range I.triples.length).map fun j ↦
        nthPrimeNat (tripleA1 I j) * nthPrimeNat (tripleA2 I j) * nthPrimeNat (tripleA3 I j) := by
  unfold x3cTripleWeights x3cTripleWeight
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp only [List.getElem_map, List.getElem_range]
    have hj : j < I.triples.length := by simpa using hj₁
    rw [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj]

private lemma x3cTargetProd_eq_list_prod (n : ℕ) :
    x3cTargetProd n = ((List.range n).map nthPrimeNat).prod := by
  unfold x3cTargetProd
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ih]

private lemma computableInPolyTime_x3cToProductPartition :
    ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList x3cToProductPartition := by
  have hnthBin : ComputableInPolyTime unaryUnit encodeBinaryNat nthPrimeNat :=
    computableInPolyTime_nthPrimeNat_unary.comp computableInPolyTime_unary_to_binary
  have hp1 : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) encodeBinaryNat
      (fun p ↦ nthPrimeNat (tripleA1 p.1 p.2)) :=
    computableInPolyTime_tripleA1.comp hnthBin
  have hp2 : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) encodeBinaryNat
      (fun p ↦ nthPrimeNat (tripleA2 p.1 p.2)) :=
    computableInPolyTime_tripleA2.comp hnthBin
  have hp3 : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) encodeBinaryNat
      (fun p ↦ nthPrimeNat (tripleA3 p.1 p.2)) :=
    computableInPolyTime_tripleA3.comp hnthBin
  have hwt : ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) encodeBinaryNat
      (fun p ↦ nthPrimeNat (tripleA1 p.1 p.2) * nthPrimeNat (tripleA2 p.1 p.2) *
        nthPrimeNat (tripleA3 p.1 p.2)) :=
    (((hp1.prodMk hp2).comp computableInPolyTime_mul_binary).prodMk hp3).comp
      computableInPolyTime_mul_binary
  have hws : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList x3cTripleWeights :=
    (computableInPolyTime_build_binNatList
      computableInPolyTime_numTriples_exactThreeCover hwt).of_eq fun I ↦
        (x3cTripleWeights_eq_map_range I).symm
  have hM : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ (x3cTripleWeights I).prod) :=
    hws.comp computableInPolyTime_prod_binNatList
  have hprimesList : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun I ↦ (List.range I.numElts).map nthPrimeNat) :=
    computableInPolyTime_build_binNatList computableInPolyTime_numElts_exactThreeCover
      (psnd.comp hnthBin)
  have hP : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ x3cTargetProd I.numElts) :=
    (hprimesList.comp computableInPolyTime_prod_binNatList).of_eq fun I ↦
      (x3cTargetProd_eq_list_prod I.numElts).symm
  have hq : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ nthPrimeNat I.numElts) :=
    computableInPolyTime_numElts_exactThreeCover.comp hnthBin
  have hqM : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ nthPrimeNat I.numElts * (x3cTripleWeights I).prod) :=
    (hq.prodMk hM).comp computableInPolyTime_mul_binary
  have hP2 : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ x3cTargetProd I.numElts * x3cTargetProd I.numElts) :=
    (hP.prodMk hP).comp computableInPolyTime_mul_binary
  have hqP2 : ComputableInPolyTime encodeExactThreeCover encodeBinaryNat
      (fun I ↦ nthPrimeNat I.numElts * (x3cTargetProd I.numElts * x3cTargetProd I.numElts)) :=
    (hq.prodMk hP2).comp computableInPolyTime_mul_binary
  have htail : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun I ↦ [nthPrimeNat I.numElts * (x3cTripleWeights I).prod,
        nthPrimeNat I.numElts * (x3cTargetProd I.numElts * x3cTargetProd I.numElts)]) :=
    (hqM.prodMk (hqP2.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
  have hmain : ComputableInPolyTime encodeExactThreeCover encodeBinaryNatList
      (fun I ↦ x3cTripleWeights I ++
        [nthPrimeNat I.numElts * (x3cTripleWeights I).prod,
         nthPrimeNat I.numElts * (x3cTargetProd I.numElts * x3cTargetProd I.numElts)]) :=
    (hws.prodMk htail).comp computableInPolyTime_append_binNatList
  exact (ComputableInPolyTime.ite computableInPolyTime_isCanonical_exactThreeCover hmain
    (pconst [2, 3])).of_eq fun I ↦ by simp [x3cToProductPartition]

private lemma polyTimeManyOneReducible_canonicalExactThreeCover_productPartition :
    PolyTimeManyOneReducible encodeExactThreeCover encodeBinaryNatList
      canonicalExactThreeCoverLanguage productPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToProductPartition, computableInPolyTime_x3cToProductPartition,
      fun I ↦ (x3cToProductPartition_mem_iff I).symm⟩

end NPHardnessReduction

/-- Ng--Barketau--Cheng--Kovalyov (2010), *European Journal of Operational Research*
207(2), 601--604, Theorem 1: Product Partition is $\mathrm{NP}$-hard under polynomial-time
many-one reductions relative to `Computability.encodeBinaryNatList`. -/
theorem productPartitionLanguage_isNPHard :
    IsNPHard encodeBinaryNatList productPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_productPartition)

/-- Binary **Product Partition** is $\mathrm{NP}$-complete relative to
`Computability.encodeBinaryNatList`. -/
theorem productPartitionLanguage_isNPComplete :
    IsNPComplete encodeBinaryNatList productPartitionLanguage :=
  isNPComplete_iff.mpr ⟨productPartitionLanguage_inNP, productPartitionLanguage_isNPHard⟩

/-- Cook--Karp collapse criterion for binary **Product Partition**:
`productPartitionLanguage ∈ P` if and only if `P = NP` relative to `encodeBinaryNatList`. -/
theorem productPartitionLanguage_inP_iff_eq :
    InP encodeBinaryNatList productPartitionLanguage ↔
      {S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S} :=
  productPartitionLanguage_isNPComplete.inP_iff_eq

end Computability
