module

public import PaperLib.Computability.Complexity.Knapsack
public import PaperLib.Computability.Complexity.SharpP
public import PaperLib.Meta.Megatheorem

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.OracleComposition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.Valiant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#Knapsack`: Unconditional `#P`-Membership, Permanent Reduction, and `#P`-Completeness

Formalizes counting variants of weight-only 0-1 Knapsack (`Computability.weightKnapsackCount`,
`Computability.encodeWeightKnapsack`) and general utility-weight 0-1 Binary Knapsack
(`Computability.knapsackSolutionCount`, `Computability.encodeKnapsack`), proves polynomial-time
image recognition for `encodeWeightKnapsack` and unconditional `#P`-membership, constructs
unconditional polynomial-time Turing reductions from the `(0, 1)`-matrix permanent
(`zeroOnePermCount`) to `weightKnapsackCount` and to `knapsackSolutionCount`, verifies concrete
base-case/separation witnesses under standard Lean axioms, and deduces `#P`-hardness and
`#P`-completeness (`@[megatheorem_corollary]`) from `Computability.valiant_permanent_isSharpPHard`.

## Main declarations

`weightKnapsackCount`, `weightKnapsackCount_def`, `encodeWeightKnapsack`,
`encodeWeightKnapsack_def`, `encodeWeightKnapsack_injective`, `inP_range_encodeWeightKnapsack`,
`knapsackSolutionCount`, `knapsackSolutionCount_def`, `pos_iff_mem_knapsackLanguage`,
`weightKnapsackCount_eq_countP`, `knapsackSolutionCount_eq_countP`, `weightKnapsackCount_inSharpP`,
`knapsackSolutionCount_inSharpP`, `permKnapsackTarget`, `permKnapsackTarget_def`,
`permKnapsackWeights`, `permKnapsackWeights_def`, `length_permKnapsackWeights`,
`zeroOnePermCount_eq_weightKnapsackCount_sub`,
`zeroOnePermCount_polyTimeTuringReducible_weightKnapsackCount`, `weightToKnapsack`,
`weightToKnapsack_def`, `weightToKnapsack_items`, `weightToKnapsack_targetUtility`,
`weightToKnapsack_capacity`, `knapsackSolutionCount_weightToKnapsack`,
`computableInPolyTime_weightToKnapsack`,
`weightKnapsackCount_polyTimeTuringReducible_knapsackSolutionCount`,
`weightKnapsackCount_witnesses`, `knapsackSolutionCount_witnesses`,
`weightKnapsackCount_replicate_one`, `computableInPolyTime_unitWeightKnapsackCount`,
`weightKnapsackCount_isSharpPHard`, `weightKnapsackCount_isSharpPComplete`,
`knapsackSolutionCount_isSharpPHard`, `knapsackSolutionCount_isSharpPComplete`.

## Source correspondence

- Standard literature: L. G. Valiant, "The complexity of computing the permanent," *Theor. Comput.
  Sci.* 8 (1979), no. 2, 189–201; L. G. Valiant, "The complexity of enumeration and reliability
  problems," *SIAM J. Comput.* 8 (1979), no. 3, 410–421; S. Arora and B. Barak, *Computational
  Complexity: A Modern Approach* (Cambridge University Press, 2009), Chapter 17.
-/

public section

namespace Computability

section PolyTimeShort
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

private lemma pble {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary

end PolyTimeShort

/-! ### Section 1: Weight-Only and 0-1 `#Knapsack` Carriers, Encodings, and Masks -/

/-- Weight-only `#Knapsack` counting function: number of subsets `S ⊆ Fin wc.1.length` whose
weights sum to at most `wc.2`. -/
noncomputable def weightKnapsackCount (wc : List ℕ × ℕ) : ℕ :=
  Nat.card {S : Finset (Fin wc.1.length) // (∑ j ∈ S, wc.1[j]) ≤ wc.2}

/-- Definitional unfolding of `Computability.weightKnapsackCount`. -/
lemma weightKnapsackCount_def (wc : List ℕ × ℕ) :
    weightKnapsackCount wc =
      Nat.card {S : Finset (Fin wc.1.length) // (∑ j ∈ S, wc.1[j]) ≤ wc.2} := by rfl

/-- Canonical prefix-free binary encoding of a weight-only `#Knapsack` instance
`(weights, capacity)` as `encodeBinaryNatList (capacity :: weights)`. -/
def encodeWeightKnapsack (wc : List ℕ × ℕ) : List Bool := encodeBinaryNatList (wc.2 :: wc.1)

/-- Definitional unfolding of `Computability.encodeWeightKnapsack`. -/
lemma encodeWeightKnapsack_def (wc : List ℕ × ℕ) :
    encodeWeightKnapsack wc = encodeBinaryNatList (wc.2 :: wc.1) := by rfl

/-- `encodeWeightKnapsack` is injective on `List ℕ × ℕ`. -/
theorem encodeWeightKnapsack_injective : Function.Injective encodeWeightKnapsack := fun _ _ h ↦
  let ⟨hc, hw⟩ := List.cons.inj (encodeBinaryNatList_injective h); Prod.ext hw hc

/-- Polynomial-time decidability of the image `Set.range encodeWeightKnapsack`. -/
theorem inP_range_encodeWeightKnapsack :
    InP (id : List Bool → List Bool) (Set.range encodeWeightKnapsack) := by
  rcases inP_iff.mp inP_range_encodeBinaryNatList with ⟨d₀, hd₀, hd₀P⟩
  let d₁ : List Bool → Bool := fun w ↦ decide (1 ≤ (decodeBinaryNatList w).length)
  have hd₁P : ComputableInPolyTime (id : List Bool → List Bool) encodeBool d₁ :=
    ((pconst 1).prodMk (computableInPolyTime_decodeBinaryNatList.comp
      computableInPolyTime_length_binNatList)).comp computableInPolyTime_le_unary
  refine inP_iff.mpr ⟨fun w ↦ d₀ w && d₁ w, fun w ↦ ?_, hd₀P.and hd₁P⟩
  simp only [Bool.and_eq_true, ← hd₀ w, d₁, decide_eq_true_eq]
  refine ⟨fun ⟨⟨ws, C⟩, h⟩ ↦ ⟨⟨C :: ws, h⟩, ?_⟩, fun ⟨⟨ds, hds⟩, hlen⟩ ↦ ?_⟩
  · rw [← h, encodeWeightKnapsack_def, decodeBinaryNatList_encodeBinaryNatList, List.length_cons]
    omega
  · rw [← hds, decodeBinaryNatList_encodeBinaryNatList] at hlen
    cases ds with | nil => simp at hlen | cons C ws => exact ⟨(ws, C), hds⟩

/-- 0-1 `#Knapsack` counting function: number of subsets `S ⊆ Fin I.items.length` achieving total
utility at least `I.targetUtility` and total weight at most `I.capacity`. -/
noncomputable def knapsackSolutionCount (I : KnapsackInstance) : ℕ :=
  Nat.card {S : Finset (Fin I.items.length) //
    I.targetUtility ≤ (∑ j ∈ S, (I.items[j]).1) ∧ (∑ j ∈ S, (I.items[j]).2) ≤ I.capacity}

/-- Definitional unfolding of `Computability.knapsackSolutionCount`. -/
lemma knapsackSolutionCount_def (I : KnapsackInstance) :
    knapsackSolutionCount I =
      Nat.card {S : Finset (Fin I.items.length) //
        I.targetUtility ≤ (∑ j ∈ S, (I.items[j]).1) ∧
        (∑ j ∈ S, (I.items[j]).2) ≤ I.capacity} := by rfl

/-- Positivity-decision bridge: `0 < knapsackSolutionCount I` holds if and only if
`I ∈ knapsackLanguage`. -/
theorem pos_iff_mem_knapsackLanguage (I : KnapsackInstance) :
    0 < knapsackSolutionCount I ↔ I ∈ knapsackLanguage := by
  rw [knapsackSolutionCount_def, Nat.card_pos_iff, mem_knapsackLanguage_iff_finset]
  exact ⟨fun ⟨⟨S, hS⟩, _⟩ ↦ ⟨S, hS⟩, fun ⟨S, hS⟩ ↦ ⟨⟨S, hS⟩, inferInstance⟩⟩

private def finsetEquivBoolMask (n : ℕ) : Finset (Fin n) ≃ {w : List Bool // w.length = n} where
  toFun S := ⟨(List.finRange n).map fun j ↦ decide (j ∈ S), by simp⟩
  invFun w := Finset.univ.filter fun j ↦ w.1.getD j.1 false = true
  left_inv S := by ext j; simp [List.getD_eq_getElem?_getD]
  right_inv w := Subtype.ext <| List.ext_getElem (by simp [w.2]) fun k hk _ ↦ by
    simp only [List.length_map, List.length_finRange] at hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (w.2 ▸ hk)]

private lemma maskedSum_map_eq_sum_filter {α : Type*} (xs : List α) (f : α → ℕ)
    (w : List Bool) (hw : w.length = xs.length) :
    maskedSum (xs.map f) w true =
      ∑ j ∈ Finset.univ.filter (fun j : Fin xs.length ↦ w.getD j.1 false = true), f xs[j] := by
  have hsum : ∀ (ys : List α) (m : List Bool), m.length = ys.length →
      maskedSum (ys.map f) m true =
        ∑ j : Fin ys.length, if m.getD j.1 false = true then f ys[j] else 0 := by
    intro ys; induction ys with
    | nil => intro m _; simp
    | cons y ys ih =>
      intro m hm; cases m with
      | nil => simp at hm
      | cons b bs =>
        rw [List.map_cons, maskedSum_cons, ih bs (by simpa using hm)]
        symm
        refine (Fin.sum_univ_succ (n := ys.length) fun j ↦
          if (b :: bs).getD j.1 false = true then f (y :: ys)[j] else 0).trans ?_
        simp
  rw [hsum xs w hw, Finset.sum_filter]

private lemma natCard_finset_eq_countP {n B : ℕ} (hnB : n ≤ B) (P : Finset (Fin n) → Prop)
    (Q : List Bool → Bool)
    (hPQ : ∀ w (hw : w.length = n), Q w = true ↔ P ((finsetEquivBoolMask n).symm ⟨w, hw⟩)) :
    Nat.card {S : Finset (Fin n) // P S} =
      (allBoolListsLe B).countP (fun w ↦ decide (w.length = n) && Q w) := by
  rw [countP_allBoolListsLe_eq_natCard]
  refine (Nat.card_congr (α := {w : List Bool // w.length ≤ B ∧ _ = true})
    { toFun := fun ⟨w, _, hwQ⟩ ↦
        let hw := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hwQ).1
        ⟨(finsetEquivBoolMask n).symm ⟨w, hw⟩, (hPQ w hw).mp (Bool.and_eq_true_iff.mp hwQ).2⟩
      invFun := fun ⟨S, hS⟩ ↦
        ⟨(finsetEquivBoolMask n S).1, (finsetEquivBoolMask n S).2.trans_le hnB,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true (finsetEquivBoolMask n S).2,
            (hPQ _ (finsetEquivBoolMask n S).2).mpr (by simpa using hS)⟩⟩
      left_inv := fun ⟨w, _, hwQ⟩ ↦ Subtype.ext <| by
        have hw := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hwQ).1
        exact congrArg (Subtype.val (p := fun l : List Bool ↦ l.length = n))
          ((finsetEquivBoolMask n).apply_symm_apply ⟨w, hw⟩)
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext ((finsetEquivBoolMask n).symm_apply_apply S) }).symm

/-- Equivalence between `weightKnapsackCount` and `allBoolListsLe` mask counting via `maskedSum`
for any witness length bound `B ≥ wc.1.length`. -/
theorem weightKnapsackCount_eq_countP (wc : List ℕ × ℕ) {B : ℕ} (hB : wc.1.length ≤ B) :
    weightKnapsackCount wc =
      (allBoolListsLe B).countP fun w ↦
        decide (w.length = wc.1.length) && decide (maskedSum wc.1 w true ≤ wc.2) := by
  rw [weightKnapsackCount_def]
  refine natCard_finset_eq_countP hB _ _ fun w hw ↦ ?_
  simp only [decide_eq_true_eq, finsetEquivBoolMask, Equiv.coe_fn_symm_mk]
  have hms := maskedSum_map_eq_sum_filter wc.1 id w hw
  simp only [List.map_id, id_eq] at hms; rw [hms]

/-- Equivalence between `knapsackSolutionCount` and `allBoolListsLe` mask counting via `maskedSum`
for any witness length bound `B ≥ I.items.length`. -/
theorem knapsackSolutionCount_eq_countP (I : KnapsackInstance) {B : ℕ} (hB : I.items.length ≤ B) :
    knapsackSolutionCount I =
      (allBoolListsLe B).countP fun w ↦
        decide (w.length = I.items.length) &&
          (decide (I.targetUtility ≤ maskedSum (I.items.map Prod.fst) w true) &&
            decide (maskedSum (I.items.map Prod.snd) w true ≤ I.capacity)) := by
  rw [knapsackSolutionCount_def]
  refine natCard_finset_eq_countP hB _ _ fun w hw ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, finsetEquivBoolMask, Equiv.coe_fn_symm_mk]
  rw [maskedSum_map_eq_sum_filter I.items Prod.fst w hw,
    maskedSum_map_eq_sum_filter I.items Prod.snd w hw]

/-! ### Section 2: Unconditional `#P`-Membership -/

private lemma computableInPolyTime_wcList :
    ComputableInPolyTime encodeWeightKnapsack encodeBinaryNatList (fun wc ↦ wc.2 :: wc.1) := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBinaryNatList) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun wc ↦ M.outputsFun (wc.2 :: wc.1) }⟩

private lemma computableInPolyTime_wcWeights :
    ComputableInPolyTime encodeWeightKnapsack encodeBinaryNatList Prod.fst :=
  (computableInPolyTime_wcList.comp computableInPolyTime_tail_binNatList).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_wcCapacity :
    ComputableInPolyTime encodeWeightKnapsack encodeBinaryNat Prod.snd :=
  (computableInPolyTime_wcList.comp computableInPolyTime_headD_binNatList).of_eq fun _ ↦ rfl

/-- Unconditional `#P`-membership of `weightKnapsackCount` relative to `encodeWeightKnapsack`. -/
theorem weightKnapsackCount_inSharpP : InSharpP encodeWeightKnapsack weightKnapsackCount := by
  have hLen := ((psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    (pfst.comp (computableInPolyTime_wcWeights.comp computableInPolyTime_length_binNatList))).comp
      computableInPolyTime_eq_unary
  refine inSharpP_iff.mpr ⟨Polynomial.X, _, hLen.and (pble
    (((pfst.comp computableInPolyTime_wcWeights).prodMk psnd).comp
      computableInPolyTime_maskedSum_binary)
    (pfst.comp computableInPolyTime_wcCapacity)), fun wc ↦ ?_⟩
  have h1 := length_le_length_encodeBinaryNatList (wc.2 :: wc.1)
  rw [List.length_cons, ← encodeWeightKnapsack_def] at h1
  simpa using weightKnapsackCount_eq_countP wc
    (B := Polynomial.X.eval _) (by simp only [Polynomial.eval_X]; omega)

/-- Unconditional `#P`-membership of `knapsackSolutionCount` relative to `encodeKnapsack`. -/
theorem knapsackSolutionCount_inSharpP : InSharpP encodeKnapsack knapsackSolutionCount := by
  have hLen := ((psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    (pfst.comp computableInPolyTime_numItems_knapsack)).comp computableInPolyTime_eq_unary
  refine inSharpP_iff.mpr ⟨Polynomial.X, _, hLen.and
    ((pble (pfst.comp computableInPolyTime_targetUtility_knapsack)
      (((pfst.comp computableInPolyTime_utilities_knapsack).prodMk psnd).comp
        computableInPolyTime_maskedSum_binary)).and
     (pble (((pfst.comp computableInPolyTime_weights_knapsack).prodMk psnd).comp
        computableInPolyTime_maskedSum_binary)
      (pfst.comp computableInPolyTime_capacity_knapsack))), fun I ↦ ?_⟩
  have h1 := length_le_length_encodeBinaryNatList (knapsackFlatList I)
  rw [length_knapsackFlatList, ← encodeKnapsack_def] at h1
  simpa using knapsackSolutionCount_eq_countP I
    (B := Polynomial.X.eval _) (by simp only [Polynomial.eval_X]; omega)

/-! ### Section 3: Reduction from `(0, 1)`-Permanent to Weight-Only `#Knapsack` -/

/-- Target weight `T(n) = ∑ r < 2n, 2 ^ ((n + 1) * r)` for encoding `n × n` `(0, 1)`-permanent into
weight-only `#Knapsack`. -/
def permKnapsackTarget (n : ℕ) : ℕ := ∑ r ∈ Finset.range (2 * n), 2 ^ ((n + 1) * r)

/-- Definitional unfolding of `Computability.permKnapsackTarget`. -/
lemma permKnapsackTarget_def (n : ℕ) :
    permKnapsackTarget n = ∑ r ∈ Finset.range (2 * n), 2 ^ ((n + 1) * r) := by rfl

/-- Item weights `w(k)` (`k < n^2`, `i = k / n`, `j = k % n`) encoding `M : ZeroOneMat` into
weight-only `#Knapsack`: `2^((n+1)i) + 2^((n+1)(n+j))` if `M.2 i j = true`, and `T(n) + 1`
otherwise. -/
def permKnapsackWeights (M : ZeroOneMat) : List ℕ :=
  (List.range (M.1 * M.1)).map fun k ↦ if h : k < M.1 * M.1 then
    have hn : 0 < M.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
    if M.2 ⟨k / M.1, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨k % M.1, Nat.mod_lt _ hn⟩ then
      2 ^ ((M.1 + 1) * (k / M.1)) + 2 ^ ((M.1 + 1) * (M.1 + k % M.1))
    else permKnapsackTarget M.1 + 1
  else 0

/-- Definitional unfolding of `Computability.permKnapsackWeights`. -/
lemma permKnapsackWeights_def (M : ZeroOneMat) :
    permKnapsackWeights M = (List.range (M.1 * M.1)).map fun k ↦ if h : k < M.1 * M.1 then
      have hn : 0 < M.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
      if M.2 ⟨k / M.1, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨k % M.1, Nat.mod_lt _ hn⟩ then
        2 ^ ((M.1 + 1) * (k / M.1)) + 2 ^ ((M.1 + 1) * (M.1 + k % M.1))
      else permKnapsackTarget M.1 + 1
    else 0 := by rfl

/-- Length of `permKnapsackWeights M` is `M.1 * M.1`. -/
@[simp] lemma length_permKnapsackWeights (M : ZeroOneMat) :
    (permKnapsackWeights M).length = M.1 * M.1 := by simp [permKnapsackWeights_def]

private lemma base_pow_digits_unique {B m : ℕ} (c₁ c₂ : ℕ → ℕ)
    (hc₁ : ∀ r < m, c₁ r < B) (hc₂ : ∀ r < m, c₂ r < B)
    (hsum : ∑ r ∈ Finset.range m, c₁ r * B ^ r = ∑ r ∈ Finset.range m, c₂ r * B ^ r) :
    ∀ r < m, c₁ r = c₂ r := by
  induction m generalizing c₁ c₂ with
  | zero => intro r hr; cases hr
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one, pow_succ'] at hsum
    have hmulB (c : ℕ → ℕ) : (∑ r ∈ Finset.range m, c (r + 1) * (B * B ^ r)) =
        B * ∑ r ∈ Finset.range m, c (r + 1) * B ^ r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmulB c₁, hmulB c₂] at hsum
    have h0_1 := hc₁ 0 (by omega); have h0_2 := hc₂ 0 (by omega)
    have hS : (∑ r ∈ Finset.range m, c₁ (r + 1) * B ^ r) =
        ∑ r ∈ Finset.range m, c₂ (r + 1) * B ^ r := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
    have htail := ih (fun r ↦ c₁ (r + 1)) (fun r ↦ c₂ (r + 1))
      (fun r hr ↦ hc₁ (r + 1) (by omega)) (fun r hr ↦ hc₂ (r + 1) (by omega)) hS
    intro r hr; cases r with | zero => rw [hS] at hsum; omega | succ r' => exact htail r' (by omega)

private def finMulEquiv {n : ℕ} (hn : 0 < n) : Fin (n * n) ≃ Fin n × Fin n where
  toFun k := (⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % n, Nat.mod_lt _ hn⟩)
  invFun p := ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  left_inv k := Fin.ext (Nat.div_add_mod' k.1 n)
  right_inv p := Prod.ext
    (Fin.ext <| by dsimp only; rw [Nat.mul_comm p.1.1 n, Nat.mul_add_div hn,
      Nat.div_eq_of_lt p.2.2, add_zero])
    (Fin.ext <| by dsimp only; rw [Nat.mul_comm p.1.1 n, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt p.2.2])

private lemma sum_pair_fiber {n : ℕ} (E : Finset (Fin n × Fin n))
    (proj : Fin n × Fin n → Fin n) (f : Fin n → ℕ) :
    ∑ p ∈ E, f (proj p) = ∑ i : Fin n, (E.filter fun p ↦ proj p = i).card * f i := by
  have h0 : ∀ p ∈ E, f (proj p) = ∑ i : Fin n, if proj p = i then f i else 0 := fun _ _ ↦ by simp
  rw [Finset.sum_congr rfl h0, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

private lemma card_filter_proj_lt_pow {n : ℕ} (E : Finset (Fin n × Fin n))
    (proj other : Fin n × Fin n → Fin n)
    (huniq : ∀ p q : Fin n × Fin n, proj p = proj q → other p = other q → p = q) (x : Fin n) :
    (E.filter fun p ↦ proj p = x).card < 2 ^ (n + 1) := by
  have hle : (E.filter fun p ↦ proj p = x).card ≤ n := by
    rw [← Finset.card_image_of_injOn (f := other) (fun p hp q hq ho ↦ huniq p q
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) ho)]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have h1 := @Nat.lt_two_pow_self n
  have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
  omega

private lemma existsUnique_fst_of_card_eq_one {α β : Type*} [DecidableEq β]
    (E : Finset (α × β)) (y : β) (h : (E.filter fun p ↦ p.2 = y).card = 1) :
    ∃! x : α, (x, y) ∈ E := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  obtain ⟨hpE, hpy⟩ := Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)
  refine ⟨p.1, by rw [← hpy]; dsimp only; rwa [Prod.mk.eta], fun x hx ↦ ?_⟩
  have hx1 : (x, y) ∈ E.filter fun q ↦ q.2 = y := Finset.mem_filter.mpr ⟨hx, rfl⟩
  rw [hp, Finset.mem_singleton] at hx1; exact congrArg Prod.fst hx1

private lemma existsUnique_snd_of_card_eq_one {α β : Type*} [DecidableEq α]
    (E : Finset (α × β)) (x : α) (h : (E.filter fun p ↦ p.1 = x).card = 1) :
    ∃! y : β, (x, y) ∈ E := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  obtain ⟨hpE, hpx⟩ := Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)
  refine ⟨p.2, by rw [← hpx]; dsimp only; rwa [Prod.mk.eta], fun y hy ↦ ?_⟩
  have hy1 : (x, y) ∈ E.filter fun q ↦ q.1 = x := Finset.mem_filter.mpr ⟨hy, rfl⟩
  rw [hp, Finset.mem_singleton] at hy1; exact congrArg Prod.snd hy1

private lemma natCard_filter_le_sub {α : Type*} [Finite α] (f : α → ℕ) (T : ℕ) (hT : 1 ≤ T) :
    Nat.card {x : α // f x ≤ T} - Nat.card {x : α // f x ≤ T - 1} =
      Nat.card {x : α // f x = T} := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.subtype_card (Finset.univ.filter fun x ↦ f x ≤ T) (by simp),
    Nat.subtype_card (Finset.univ.filter fun x ↦ f x ≤ T - 1) (by simp),
    Nat.subtype_card (Finset.univ.filter fun x ↦ f x = T) (by simp),
    show (Finset.univ.filter fun x : α ↦ f x ≤ T) = (Finset.univ.filter fun x ↦ f x ≤ T - 1) ∪
      (Finset.univ.filter fun x ↦ f x = T) by ext x; simp; omega,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; omega)]
  omega

/-- Exact subtraction identity for `1 ≤ M.1`: `zeroOnePermCount M` equals
`weightKnapsackCount (ws M, T M) - weightKnapsackCount (ws M, T M - 1)`. -/
theorem zeroOnePermCount_eq_weightKnapsackCount_sub {M : ZeroOneMat} (hn : 1 ≤ M.1) :
    zeroOnePermCount M =
      weightKnapsackCount (permKnapsackWeights M, permKnapsackTarget M.1) -
        weightKnapsackCount (permKnapsackWeights M, permKnapsackTarget M.1 - 1) := by
  classical
  set n := M.1; set ws := permKnapsackWeights M; set T := permKnapsackTarget n
  let B := 2 ^ (n + 1); have hB : 1 < B := one_lt_pow₀ (by decide) (by omega)
  have hT_pos : 1 ≤ T := by
    rw [show (1 : ℕ) = 2 ^ ((n + 1) * 0) by simp]
    exact Finset.single_le_sum (f := fun r ↦ 2 ^ ((n + 1) * r))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [weightKnapsackCount_def, weightKnapsackCount_def, natCard_filter_le_sub _ T hT_pos,
    zeroOnePermCount_eq_natCard]
  let eCast : Fin ws.length ≃ Fin (n * n) :=
    { toFun := Fin.cast (length_permKnapsackWeights M),
      invFun := Fin.cast (length_permKnapsackWeights M).symm,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e : Fin ws.length ≃ Fin n × Fin n := eCast.trans (finMulEquiv (by omega))
  let wPair : Fin n × Fin n → ℕ := fun p ↦
    if M.2 p.1 p.2 then B ^ p.1.1 + B ^ (n + p.2.1) else T + 1
  have hsum_e : ∀ S : Finset (Fin ws.length),
      (∑ k ∈ S, ws[k]) = ∑ p ∈ S.map e.toEmbedding, wPair p := fun S ↦ by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 < M.1 * M.1 := (length_permKnapsackWeights M) ▸ k.2
    by_cases hM : M.2 ⟨k.1 / M.1, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        ⟨k.1 % M.1, Nat.mod_lt _ (by omega)⟩ <;>
      simp [ws, permKnapsackWeights_def, e, eCast, finMulEquiv, wPair, B, T, n, hk, hM, pow_mul]
  let equivE : {S : Finset (Fin ws.length) // (∑ k ∈ S, ws[k]) = T} ≃
      {E : Finset (Fin n × Fin n) // (∑ p ∈ E, wPair p) = T} :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨S.map e.toEmbedding, by rwa [← hsum_e S]⟩
      invFun := fun ⟨E, hE⟩ ↦
        ⟨E.map e.symm.toEmbedding, by rw [hsum_e, Finset.map_map]; simpa using hE⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp) }
  have hE_props : ∀ (E : Finset (Fin n × Fin n)), (∑ p ∈ E, wPair p) = T →
      (∀ p ∈ E, M.2 p.1 p.2 = true) ∧
      (∀ i : Fin n, (E.filter fun p ↦ p.1 = i).card = 1) ∧
      (∀ j : Fin n, (E.filter fun p ↦ p.2 = j).card = 1) := by
    intro E hET
    have hsupp : ∀ p ∈ E, M.2 p.1 p.2 = true := fun p hp ↦ by
      by_contra hf; have hle := Finset.single_le_sum (f := wPair) (fun _ _ ↦ Nat.zero_le _) hp
      simp only [wPair, Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at hle
      rw [hET] at hle; omega
    have hsumE : ∑ p ∈ E, wPair p = (∑ i : Fin n, (E.filter fun p ↦ p.1 = i).card * B ^ i.1) +
        ∑ j : Fin n, (E.filter fun p ↦ p.2 = j).card * B ^ (n + j.1) := by
      rw [show ∑ p ∈ E, wPair p = (∑ p ∈ E, B ^ p.1.1) + ∑ p ∈ E, B ^ (n + p.2.1) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by simp [wPair, hsupp p hp],
        sum_pair_fiber E Prod.fst (fun i : Fin n ↦ B ^ i.1),
        sum_pair_fiber E Prod.snd (fun j : Fin n ↦ B ^ (n + j.1))]
    let c : ℕ → ℕ := fun r ↦ if hr1 : r < n then (E.filter fun p ↦ p.1 = ⟨r, hr1⟩).card
      else if hr2 : r < 2 * n then (E.filter fun p ↦ p.2 = ⟨r - n, by omega⟩).card else 0
    have hc_bd : ∀ r < 2 * n, c r < B := fun r hr ↦ by
      dsimp only [c]; split_ifs with h1
      · exact card_filter_proj_lt_pow E Prod.fst Prod.snd (fun _ _ h1 h2 ↦ Prod.ext h1 h2) ⟨r, h1⟩
      · exact card_filter_proj_lt_pow E Prod.snd Prod.fst (fun _ _ h1 h2 ↦ Prod.ext h2 h1)
          ⟨r - n, by omega⟩
    have h1 : (∑ i : Fin n, c i.1 * B ^ i.1) =
        ∑ i : Fin n, (E.filter fun p ↦ p.1 = i).card * B ^ i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [c, i.2]
    have h2 : (∑ j : Fin n, c (n + j.1) * B ^ (n + j.1)) =
        ∑ j : Fin n, (E.filter fun p ↦ p.2 = j).card * B ^ (n + j.1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [c, show ¬ n + j.1 < n by omega, show n + j.1 < 2 * n by omega]
    have hsum_c : ∑ r ∈ Finset.range (2 * n), c r * B ^ r =
        ∑ r ∈ Finset.range (2 * n), 1 * B ^ r := by
      rw [two_mul, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun r ↦ c r * B ^ r) n,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ c (n + r) * B ^ (n + r)) n, h1, h2, ← hsumE, hET]
      simp [T, permKnapsackTarget_def, B, pow_mul, two_mul]
    have hdig := base_pow_digits_unique c (fun _ ↦ 1) hc_bd (fun _ _ ↦ hB) hsum_c
    refine ⟨hsupp, fun i ↦ by simpa [c, i.2] using hdig i.1 (by omega), fun j ↦ ?_⟩
    simpa [c, show ¬ n + j.1 < n by omega, show n + j.1 < 2 * n by omega] using
      hdig (n + j.1) (by omega)
  let colU (E : {E : Finset (Fin n × Fin n) // (∑ p ∈ E, wPair p) = T}) (j : Fin n) :=
    existsUnique_fst_of_card_eq_one E.1 j ((hE_props E.1 E.2).2.2 j)
  let rowU (E : {E : Finset (Fin n × Fin n) // (∑ p ∈ E, wPair p) = T}) (i : Fin n) :=
    existsUnique_snd_of_card_eq_one E.1 i ((hE_props E.1 E.2).2.1 i)
  let f (E) (j : Fin n) := (colU E j).exists.choose
  let g (E) (i : Fin n) := (rowU E i).exists.choose
  have hf (E) (j : Fin n) : (f E j, j) ∈ E.1 := (colU E j).exists.choose_spec
  have hg (E) (i : Fin n) : (i, g E i) ∈ E.1 := (rowU E i).exists.choose_spec
  let toPerm (E) : {σ : Equiv.Perm (Fin n) // ∀ j, M.2 (σ j) j = true} :=
    ⟨⟨f E, g E, fun j ↦ (rowU E (f E j)).unique (hg E (f E j)) (hf E j),
      fun i ↦ (colU E (g E i)).unique (hf E (g E i)) (hg E i)⟩,
      fun j ↦ (hE_props E.1 E.2).1 (f E j, j) (hf E j)⟩
  let ofPerm (σ : {σ : Equiv.Perm (Fin n) // ∀ j, M.2 (σ j) j = true}) :
      {E : Finset (Fin n × Fin n) // (∑ p ∈ E, wPair p) = T} :=
    ⟨Finset.univ.image fun j : Fin n ↦ (σ.1 j, j), by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2),
        show (∑ j : Fin n, wPair (σ.1 j, j)) =
          (∑ j : Fin n, B ^ (σ.1 j).1) + ∑ j : Fin n, B ^ (n + j.1) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [wPair, σ.2 j],
        Equiv.sum_comp σ.1 (fun i : Fin n ↦ B ^ i.1),
        Fin.sum_univ_eq_sum_range (fun i ↦ B ^ i) n,
        Fin.sum_univ_eq_sum_range (fun j ↦ B ^ (n + j)) n, ← Finset.sum_range_add]
      simp [T, permKnapsackTarget_def, B, pow_mul, two_mul]⟩
  exact (Nat.card_congr <| equivE.trans
    { toFun := toPerm, invFun := ofPerm
      left_inv := fun E ↦ Subtype.ext <| Finset.ext fun ⟨i, j⟩ ↦ by
        simp only [ofPerm, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
          toPerm, Equiv.coe_fn_mk]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2 ▸ hf E j,
          fun hij ↦ ⟨j, (colU E j).unique (hf E j) hij, rfl⟩⟩
      right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun j ↦ by
        have hmem := hf (ofPerm σ) j
        simp only [ofPerm, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, h1, rfl⟩; exact h1.symm }).symm

private def matRowMajorBits (M : ZeroOneMat) : List Bool :=
  (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j

private lemma matRowMajorBits_getD (M : ZeroOneMat) (i j : Fin M.1) :
    (matRowMajorBits M).getD (i.1 * M.1 + j.1) false = M.2 i j := by
  have hlenL : ∀ L : List (Fin M.1),
      (L.flatMap fun a ↦ (List.finRange M.1).map fun b ↦ M.2 a b).length = L.length * M.1 :=
    fun L ↦ by induction L <;> simp [*, Nat.succ_mul, Nat.add_comm]
  have haux : ∀ (L : List (Fin M.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap fun a ↦ (List.finRange M.1).map fun b ↦ M.2 a b)[k * M.1 + j.1]'(by
          rw [hlenL]; nlinarith [j.2]) = M.2 (L[k]'hk) j := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih => intro k hk; cases k with
      | zero => simp [List.getElem_append_left, j.2]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; nlinarith)]
        simpa [Nat.add_one_mul, show k * M.1 + M.1 + j.1 - M.1 = k * M.1 + j.1 by omega] using
          ih k (Nat.lt_of_succ_lt_succ hk)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    dsimp only [matRowMajorBits]; rw [hlenL, List.length_finRange]; nlinarith [i.2, j.2])]
  simpa [matRowMajorBits] using haux (List.finRange M.1) i.1 (by simp)

private lemma computableInPolyTime_matDim :
    ComputableInPolyTime encodeZeroOneMatrix unaryUnit (fun M ↦ M.1) := by
  rcases computableInPolyTime_iff.mp (ComputableInPolyTime.comp
    (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit))
    (computableInPolyTime_length (id : List Unit → List Unit))) with ⟨Md⟩
  refine computableInPolyTime_iff.mpr ⟨{ Md with outputsFun := fun M ↦ ?_ }⟩
  have heq : (List.filterMap Sum.getRight? (encodeZeroOneMatrix M)).length = M.1 := by
    simp [encodeZeroOneMatrix_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
  simpa only [Function.comp_apply, id_eq, heq] using Md.outputsFun (encodeZeroOneMatrix M)

private lemma computableInPolyTime_matBits :
    ComputableInPolyTime encodeZeroOneMatrix (id : List Bool → List Bool) matRowMajorBits :=
  (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode fun M ↦ by
    simp [encodeZeroOneMatrix_def, matRowMajorBits, List.filterMap_append, List.filterMap_map,
      Function.comp_def]

private lemma computableInPolyTime_permKnapsackTarget :
    ComputableInPolyTime encodeZeroOneMatrix encodeBinaryNat (fun M ↦ permKnapsackTarget M.1) := by
  have hterm : ComputableInPolyTime (encodeProdList encodeZeroOneMatrix unaryUnit) encodeBinaryNat
      (fun q : ZeroOneMat × ℕ ↦ 2 ^ ((q.1.1 + 1) * q.2)) :=
    (((pconst 1).prodMk (pmul (padd (pfst.comp computableInPolyTime_matDim) (pconst 1))
      psnd)).comp computableInPolyTime_shiftLeft_binary).of_eq fun _ ↦ by simp
  exact (computableInPolyTime_sum_range_binNat (pmul (pconst 2) computableInPolyTime_matDim)
    hterm).of_eq fun _ ↦ by simp [permKnapsackTarget_def]

private lemma computableInPolyTime_permKnapsackWeights :
    ComputableInPolyTime encodeZeroOneMatrix encodeBinaryNatList permKnapsackWeights := by
  let enc := encodeProdList encodeZeroOneMatrix unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun q : ZeroOneMat × ℕ ↦ q.1.1) :=
    pfst.comp computableInPolyTime_matDim
  have hp1 : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ZeroOneMat × ℕ ↦ 2 ^ ((q.1.1 + 1) * (q.2 / q.1.1))) :=
    (((pconst 1).prodMk (pmul (padd hn (pconst 1))
      ((psnd.prodMk hn).comp computableInPolyTime_div_unary))).comp
        computableInPolyTime_shiftLeft_binary).of_eq fun _ ↦ by simp
  have hp2 : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ZeroOneMat × ℕ ↦ 2 ^ ((q.1.1 + 1) * (q.1.1 + q.2 % q.1.1))) :=
    (((pconst 1).prodMk (pmul (padd hn (pconst 1))
      (padd hn ((psnd.prodMk hn).comp computableInPolyTime_mod_unary)))).comp
        computableInPolyTime_shiftLeft_binary).of_eq fun _ ↦ by simp
  refine (computableInPolyTime_build_binNatList
    (pmul computableInPolyTime_matDim computableInPolyTime_matDim) (ComputableInPolyTime.ite
      (((pfst.comp computableInPolyTime_matBits).prodMk psnd).comp computableInPolyTime_list_getD)
      ((hp1.prodMk hp2).comp computableInPolyTime_add_binary)
      (((pfst (eb := unaryUnit) |>.comp computableInPolyTime_permKnapsackTarget).prodMk
        (pconst 1)).comp computableInPolyTime_add_binary))).of_eq fun M ↦ ?_
  rw [permKnapsackWeights_def]; refine List.map_congr_left fun k hk ↦ ?_
  have hkm : k < M.1 * M.1 := List.mem_range.mp hk
  have hn0 : 0 < M.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hkm
  let i : Fin M.1 := ⟨k / M.1, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let j : Fin M.1 := ⟨k % M.1, Nat.mod_lt _ hn0⟩
  have hget : (matRowMajorBits M).getD k false = M.2 i j := by
    rw [show k = i.1 * M.1 + j.1 by dsimp [i, j]; rw [mul_comm, Nat.div_add_mod],
      matRowMajorBits_getD]
  dsimp only [i, j] at hget; split_ifs <;> simp_all

private lemma length_encodeBinaryNat_weightKnapsackCount_le {wc : List ℕ × ℕ} {L : ℕ}
    (hL : wc.1.length ≤ L) :
    (encodeBinaryNat (weightKnapsackCount wc)).length ≤ (Polynomial.X + Polynomial.C 1).eval L := by
  classical
  have hcnt : weightKnapsackCount wc ≤ 2 ^ wc.1.length := by
    rw [weightKnapsackCount_def, Nat.subtype_card
      (Finset.univ.filter fun S : Finset (Fin wc.1.length) ↦ (∑ j ∈ S, wc.1[j]) ≤ wc.2)
      (by simp)]
    exact (Finset.card_filter_le _ _).trans (by simp)
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
    length_encodeBinaryNat_le_of_lt_two_pow _ _ (lt_of_le_of_lt
      (hcnt.trans (Nat.pow_le_pow_right (by decide) hL))
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)))

/-- Unconditional polynomial-time Turing reduction from `zeroOnePermCount` (`encodeZeroOneMatrix`)
to `weightKnapsackCount` (`encodeWeightKnapsack`). -/
theorem zeroOnePermCount_polyTimeTuringReducible_weightKnapsackCount :
    PolyTimeTuringReducibleFun encodeZeroOneMatrix encodeWeightKnapsack
      zeroOnePermCount weightKnapsackCount := by
  let o := oracleOf encodeWeightKnapsack weightKnapsackCount
  have wrapQ : ∀ cap : ZeroOneMat → ℕ,
      ComputableInPolyTime encodeZeroOneMatrix encodeBinaryNat cap →
      ComputableInPolyTimeWithOracle encodeZeroOneMatrix encodeBinaryNat o
        (fun M ↦ weightKnapsackCount (permKnapsackWeights M, cap M)) := fun cap hcap ↦ by
    rcases computableInPolyTime_iff.mp
      ((hcap.prodMk computableInPolyTime_permKnapsackWeights).comp
        computableInPolyTime_cons_binNatList) with ⟨M⟩
    refine ComputableInPolyTimeWithOracle.oracleOf_of_poly_bound encodeWeightKnapsack_injective
      weightKnapsackCount _ (computableInPolyTime_iff.mpr ⟨{ M with
        outputsFun := fun x ↦ by
          simpa only [encodeWeightKnapsack_def, Function.comp_apply] using M.outputsFun x }⟩)
      ⟨Polynomial.X + Polynomial.C 1, fun M ↦ length_encodeBinaryNat_weightKnapsackCount_le
        (by rw [length_permKnapsackWeights, length_encodeZeroOneMatrix]; omega)⟩
  have hQ1 := wrapQ _ computableInPolyTime_permKnapsackTarget
  have hQ2 := wrapQ _ ((computableInPolyTime_permKnapsackTarget.prodMk (pconst 1)).comp
    computableInPolyTime_sub_binary)
  have hCond := ((pconst 1).prodMk computableInPolyTime_matDim |>.comp
    computableInPolyTime_le_unary).computableInPolyTimeWithOracle o
  have hOne := (pconst (ea := encodeZeroOneMatrix) (eb := encodeBinaryNat)
    (1 : ℕ)).computableInPolyTimeWithOracle o
  refine polyTimeTuringReducibleFun_iff.mpr ((ComputableInPolyTimeWithOracle.ite hCond
    ((hQ1.prodMk hQ2).comp_poly_right computableInPolyTime_sub_binary) hOne).of_eq fun M ↦ ?_)
  dsimp only [Function.comp_apply]; by_cases hn : 1 ≤ M.1
  · simp only [hn, decide_true, ↓reduceIte]
    exact (zeroOnePermCount_eq_weightKnapsackCount_sub hn).symm
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [zeroOnePermCount_eq_natCard]
    have _ : Unique {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} :=
      { default := ⟨1, fun j ↦ by have hj := j.2; omega⟩
        uniq := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by have hj := j.2; omega) }
    exact Nat.card_unique.symm

/-! ### Section 4: Reduction from Weight-Only to 0-1 `#Knapsack` -/

/-- Canonical embedding of a weight-only `#Knapsack` instance `(ws, C)` into a 0-1 Binary
Knapsack instance with zero utilities (`targetUtility = 0`). -/
def weightToKnapsack (wc : List ℕ × ℕ) : KnapsackInstance :=
  { items := wc.1.map (0, ·), targetUtility := 0, capacity := wc.2 }

/-- Definitional unfolding of `Computability.weightToKnapsack`. -/
lemma weightToKnapsack_def (wc : List ℕ × ℕ) :
    weightToKnapsack wc = { items := wc.1.map (0, ·), targetUtility := 0, capacity := wc.2 } :=
  by rfl

/-- Items list of `weightToKnapsack wc`. -/
@[simp] lemma weightToKnapsack_items (wc : List ℕ × ℕ) :
    (weightToKnapsack wc).items = wc.1.map (0, ·) := by rfl

/-- Target utility of `weightToKnapsack wc`. -/
@[simp] lemma weightToKnapsack_targetUtility (wc : List ℕ × ℕ) :
    (weightToKnapsack wc).targetUtility = 0 := by rfl

/-- Capacity of `weightToKnapsack wc`. -/
@[simp] lemma weightToKnapsack_capacity (wc : List ℕ × ℕ) :
    (weightToKnapsack wc).capacity = wc.2 := by rfl

/-- Exact solution-count preservation under `weightToKnapsack`. -/
@[simp] theorem knapsackSolutionCount_weightToKnapsack (wc : List ℕ × ℕ) :
    knapsackSolutionCount (weightToKnapsack wc) = weightKnapsackCount wc := by
  rw [knapsackSolutionCount_def, weightKnapsackCount_def]
  let e : Fin (weightToKnapsack wc).items.length ≃ Fin wc.1.length :=
    { toFun := Fin.cast (by simp), invFun := Fin.cast (by simp),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Nat.card_congr
    { toFun := fun ⟨S, _, hW⟩ ↦ ⟨S.map e.toEmbedding, by simpa [e] using hW⟩
      invFun := fun ⟨S, hW⟩ ↦ ⟨S.map e.symm.toEmbedding, Nat.zero_le _, by simpa [e] using hW⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp)
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp) }

/-- `weightToKnapsack` is computable in polynomial time from `encodeWeightKnapsack` to
`encodeKnapsack`. -/
theorem computableInPolyTime_weightToKnapsack :
    ComputableInPolyTime encodeWeightKnapsack encodeKnapsack weightToKnapsack := by
  have hPair : ComputableInPolyTime (encodeProdList encodeWeightKnapsack unaryUnit)
      encodeBinaryNatList (fun q : (List ℕ × ℕ) × ℕ ↦ [0, q.1.1.getD q.2 0]) :=
    ((pconst 0).prodMk ((((pfst.comp computableInPolyTime_wcWeights).prodMk psnd).comp
      computableInPolyTime_getD_binNatList).comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
  have hFlat : ComputableInPolyTime encodeWeightKnapsack encodeBinaryNatList
      (fun wc ↦ knapsackFlatList (weightToKnapsack wc)) := by
    refine (((pconst 0).prodMk ((computableInPolyTime_wcCapacity.prodMk
      (computableInPolyTime_build_flatMap_binNatList
        (computableInPolyTime_wcWeights.comp computableInPolyTime_length_binNatList) hPair)).comp
      computableInPolyTime_cons_binNatList)).comp computableInPolyTime_cons_binNatList).of_eq
      fun wc ↦ ?_
    have hmap : (List.range wc.1.length).map (fun i ↦ wc.1.getD i 0) = wc.1 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    dsimp only [Function.comp_apply]; rw [knapsackFlatList_def, weightToKnapsack_def]; dsimp only
    rw [List.cons_append, List.cons_append, List.nil_append,
      show (List.range wc.1.length).flatMap (fun i ↦ [0, wc.1.getD i 0]) =
          (wc.1.map (0, ·)).flatMap (fun p ↦ [p.1, p.2]) by
        rw [List.flatMap_map]; conv_rhs => rw [← hmap, List.flatMap_map]; rfl]
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun wc ↦ by simpa only [encodeKnapsack_def] using M.outputsFun wc }⟩

/-- Unconditional polynomial-time Turing reduction from `weightKnapsackCount`
(`encodeWeightKnapsack`) to `knapsackSolutionCount` (`encodeKnapsack`). -/
theorem weightKnapsackCount_polyTimeTuringReducible_knapsackSolutionCount :
    PolyTimeTuringReducibleFun encodeWeightKnapsack encodeKnapsack
      weightKnapsackCount knapsackSolutionCount := by
  have hbd : ∀ wc : List ℕ × ℕ,
      (encodeBinaryNat (knapsackSolutionCount (weightToKnapsack wc))).length ≤
        (Polynomial.X + Polynomial.C 1).eval (encodeWeightKnapsack wc).length := fun wc ↦ by
    rw [knapsackSolutionCount_weightToKnapsack]
    exact length_encodeBinaryNat_weightKnapsackCount_le (by
      have := length_le_length_encodeBinaryNatList (wc.2 :: wc.1)
      rw [List.length_cons, ← encodeWeightKnapsack_def] at this; omega)
  exact polyTimeTuringReducibleFun_iff.mpr
    ((ComputableInPolyTimeWithOracle.oracleOf_of_poly_bound encodeKnapsack_injective
      knapsackSolutionCount weightToKnapsack computableInPolyTime_weightToKnapsack
      ⟨Polynomial.X + Polynomial.C 1, hbd⟩).of_eq knapsackSolutionCount_weightToKnapsack)

/-! ### Section 5: Unmarked Base Cases, Exact-vs-At-Most Separation, and Witnesses -/

/-- Concrete witnesses for `weightKnapsackCount`: `count ([1, 2, 3], 3) = 5`,
`count ([4, 4], 3) = 1`, and exact-vs-at-most separation `count ([1, 2], 3) ≠ count ([1, 2], 2)`.
-/
theorem weightKnapsackCount_witnesses :
    weightKnapsackCount ([1, 2, 3], 3) = 5 ∧
      weightKnapsackCount ([4, 4], 3) = 1 ∧
      weightKnapsackCount ([1, 2], 3) ≠ weightKnapsackCount ([1, 2], 2) := by
  refine ⟨by simp +decide [weightKnapsackCount_eq_countP _ le_rfl],
    by simp +decide [weightKnapsackCount_eq_countP _ le_rfl], ne_of_eq_of_ne
      (by simp +decide [weightKnapsackCount_eq_countP _ le_rfl] : _ = 4) (by
        rw [show weightKnapsackCount ([1, 2], 2) = 3 by
          simp +decide [weightKnapsackCount_eq_countP _ le_rfl]]; decide)⟩

/-- Concrete witnesses for `knapsackSolutionCount`: `yesWitnessKnapsack` has count `1`
(positive), whereas `noWitnessKnapsack` has count `0`. -/
theorem knapsackSolutionCount_witnesses :
    knapsackSolutionCount yesWitnessKnapsack = 1 ∧
      0 < knapsackSolutionCount yesWitnessKnapsack ∧
      knapsackSolutionCount noWitnessKnapsack = 0 := by
  have h1 : knapsackSolutionCount yesWitnessKnapsack = 1 := by
    rw [knapsackSolutionCount_eq_countP _ le_rfl]
    change (allBoolListsLe 3).countP (fun w ↦ decide (w.length = 3) &&
      (decide (7 ≤ maskedSum [4, 5, 3] w true) &&
        decide (maskedSum [3, 4, 2] w true ≤ 5))) = 1
    simp +decide
  refine ⟨h1, by omega, by
    by_contra hne; exact noWitnessKnapsack_not_mem
      ((pos_iff_mem_knapsackLanguage noWitnessKnapsack).mp (Nat.pos_of_ne_zero hne))⟩

/-- Closed form on unit weights with capacity `k`: every subset is feasible, so
`weightKnapsackCount (List.replicate k 1, k) = 2 ^ k`. -/
theorem weightKnapsackCount_replicate_one (k : ℕ) :
    weightKnapsackCount (List.replicate k 1, k) = 2 ^ k := by
  classical
  rw [weightKnapsackCount_def]; dsimp only
  let e : Fin (List.replicate k 1).length ≃ Fin k :=
    { toFun := Fin.cast (by simp), invFun := Fin.cast (by simp),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eqv : {S : Finset (Fin (List.replicate k 1).length) //
        (∑ j ∈ S, (List.replicate k 1)[j]) ≤ k} ≃ Finset (Fin k) :=
    { toFun := fun ⟨S, _⟩ ↦ S.map e.toEmbedding
      invFun := fun S ↦ ⟨S.map e.symm.toEmbedding, by
        simpa [List.getElem_replicate] using
          (Finset.card_le_univ (S.map e.symm.toEmbedding)).trans (by simp)⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (Finset.ext fun _ ↦ by simp)
      right_inv := fun S ↦ Finset.ext fun _ ↦ by simp }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]

/-- Polynomial-time special case: evaluating `weightKnapsackCount (List.replicate k 1, k)` from
unary `k` is computable in deterministic polynomial time into binary output. -/
theorem computableInPolyTime_unitWeightKnapsackCount :
    ComputableInPolyTime unaryUnit encodeBinaryNat
      (fun k ↦ weightKnapsackCount (List.replicate k 1, k)) :=
  (((pconst 1).prodMk (computableInPolyTime_id unaryUnit)).comp
    computableInPolyTime_shiftLeft_binary).of_eq fun _ ↦ by simp [weightKnapsackCount_replicate_one]

/-! ### Section 6: `#P`-Hardness and `#P`-Completeness (`@[megatheorem_corollary]`) -/

/-- Weight-only `#Knapsack` is `#P`-hard relative to `encodeWeightKnapsack`. -/
@[megatheorem_corollary]
theorem weightKnapsackCount_isSharpPHard : IsSharpPHard encodeWeightKnapsack weightKnapsackCount :=
  IsSharpPHard.of_polyTimeTuringReducible valiant_permanent_isSharpPHard
    zeroOnePermCount_polyTimeTuringReducible_weightKnapsackCount inP_range_encodeZeroOneMatrix

/-- Weight-only `#Knapsack` is `#P`-complete relative to `encodeWeightKnapsack`. -/
@[megatheorem_corollary]
theorem weightKnapsackCount_isSharpPComplete :
    IsSharpPComplete encodeWeightKnapsack weightKnapsackCount :=
  ⟨weightKnapsackCount_inSharpP, weightKnapsackCount_isSharpPHard⟩

/-- General 0-1 `#Knapsack` is `#P`-hard relative to `encodeKnapsack`. -/
@[megatheorem_corollary]
theorem knapsackSolutionCount_isSharpPHard : IsSharpPHard encodeKnapsack knapsackSolutionCount :=
  IsSharpPHard.of_polyTimeTuringReducible weightKnapsackCount_isSharpPHard
    weightKnapsackCount_polyTimeTuringReducible_knapsackSolutionCount inP_range_encodeWeightKnapsack

/-- General 0-1 `#Knapsack` is `#P`-complete relative to `encodeKnapsack`. -/
@[megatheorem_corollary]
theorem knapsackSolutionCount_isSharpPComplete :
    IsSharpPComplete encodeKnapsack knapsackSolutionCount :=
  ⟨knapsackSolutionCount_inSharpP, knapsackSolutionCount_isSharpPHard⟩

end Computability
