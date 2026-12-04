module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.Partition

import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.Scheduling.StepEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# One-Dimensional Bin Packing and Unconditional $\mathrm{NP}$-Completeness

Formalizes one-dimensional bin packing feasibility (`PaperLib.Optimization.IsBinPacking`),
minimum bin count (`PaperLib.Optimization.binPackingMinBins`), canonical prefix-free binary
decision encoding (`PaperLib.Optimization.BinPackingDecision`,
`PaperLib.Optimization.encodeBinPackingDecision`, `PaperLib.Optimization.binPackingLanguage`),
unconditional membership in $\mathrm{NP}$ via binary assignment-matrix certificates
(`PaperLib.Optimization.binPackingLanguage_inNP`), and a deterministic polynomial-time Karp
reduction from positive binary `Partition` (`PaperLib.Optimization.partitionToBinPacking`,
`PaperLib.Optimization.binPackingLanguage_isNPComplete`).

## Main definitions

- `PaperLib.Optimization.BinPackingDecision`, `PaperLib.Optimization.IsBinPacking`,
  `PaperLib.Optimization.binPackingMinBins`: canonical 1D bin packing carrier, feasibility
  predicate, and minimum bin count.
- `PaperLib.Optimization.encodeBinPackingDecision`, `PaperLib.Optimization.binPackingLanguage`:
  prefix-free binary decision encoding and language.
- `PaperLib.Optimization.partitionToBinPacking`: deterministic polynomial-time Karp reduction
  from positive binary `Partition` to `PaperLib.Optimization.BinPackingDecision`.

## Main results

- `PaperLib.Optimization.sum_le_mul_of_isBinPacking`,
  `PaperLib.Optimization.isBinPacking_min_length`,
  `PaperLib.Optimization.binPackingMinBins_le_iff`: volume lower bound, bin-count truncation,
  and minimum bin count characterization.
- `PaperLib.Optimization.binPackingLanguage_inNP`,
  `PaperLib.Optimization.computableInPolyTime_partitionToBinPacking`,
  `PaperLib.Optimization.polyTimeManyOneReducible_posPartition_binPacking`,
  `PaperLib.Optimization.binPackingLanguage_isNPHard`,
  `PaperLib.Optimization.binPackingLanguage_isNPComplete`,
  `PaperLib.Optimization.inP_binPackingLanguage_iff_eq`: unconditional $\mathrm{NP}$-completeness
  and Cook--Karp collapse equivalence.

## References

- R. M. Karp, *Reducibility Among Combinatorial Problems*, Complexity of Computer Computations
  (1972); reprinted in *50 Years of Integer Programming 1958--2008*, Springer (2009),
  `doi:10.1007/978-3-540-68279-0_8`.
- M. R. Garey, R. L. Graham, and D. S. Johnson, *Resource constrained scheduling as generalized
  bin packing*, J. Combin. Theory Ser. A (1976), `doi:10.1016/0097-3165(76)90001-7`.
- W. Fernandez de la Vega and G. S. Lueker, *Bin packing can be solved within $1 + \varepsilon$
  in linear time*, Combinatorica (1981), `doi:10.1007/bf02579456`.
-/

public section

open Computability Scheduling Turing

namespace PaperLib.Optimization

/-! ### Bin Packing Feasibility and Minimum Bin Count -/

/-- Canonical decision instance for one-dimensional bin packing: a list of item sizes `items`,
bin capacity `cap`, and bin bound `maxBins`. -/
@[ext] structure BinPackingDecision where
  /-- Item sizes `a₀, ..., a_{m-1}`. -/
  items : List ℕ
  /-- Common bin capacity `C`. -/
  cap : ℕ
  /-- Upper bound `K` on the number of bins used. -/
  maxBins : ℕ
  deriving DecidableEq

/-- Feasibility of packing `items` into `k` bins of capacity `cap`. -/
@[expose] def IsBinPacking (items : List ℕ) (cap k : ℕ) : Prop :=
  ∃ assign : Fin items.length → Fin k,
    ∀ b : Fin k, (∑ i : Fin items.length, if assign i = b then items[i] else 0) ≤ cap

/-- Definitional unfolding of `PaperLib.Optimization.IsBinPacking`. -/
lemma isBinPacking_def (items : List ℕ) (cap k : ℕ) :
    IsBinPacking items cap k =
      (∃ assign : Fin items.length → Fin k,
        ∀ b : Fin k, (∑ i : Fin items.length, if assign i = b then items[i] else 0) ≤ cap) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.IsBinPacking`. -/
@[grind =]
lemma isBinPacking_iff {items : List ℕ} {cap k : ℕ} :
    IsBinPacking items cap k ↔
      ∃ assign : Fin items.length → Fin k,
        ∀ b : Fin k, (∑ i : Fin items.length, if assign i = b then items[i] else 0) ≤ cap :=
  Iff.rfl

/-- Total item volume cannot exceed `k * cap` for any feasible `k`-bin packing. -/
theorem sum_le_mul_of_isBinPacking {items : List ℕ} {cap k : ℕ}
    (h : IsBinPacking items cap k) :
    (∑ i : Fin items.length, items[i]) ≤ k * cap := by
  obtain ⟨assign, hbin⟩ := h
  have hpart : (∑ i : Fin items.length, items[i]) =
      ∑ b : Fin k, ∑ i : Fin items.length, if assign i = b then items[i] else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hpart]
  calc
    (∑ b : Fin k, ∑ i : Fin items.length, if assign i = b then items[i] else 0)
        ≤ ∑ _b : Fin k, cap := Finset.sum_le_sum fun b _ ↦ hbin b
    _ = k * cap := by simp

/-- Monotonicity of bin packing feasibility with respect to bin count `k`. -/
theorem IsBinPacking.mono_bins {items : List ℕ} {cap k₁ k₂ : ℕ}
    (h : IsBinPacking items cap k₁) (hk : k₁ ≤ k₂) : IsBinPacking items cap k₂ := by
  obtain ⟨assign, hbin⟩ := h
  refine ⟨fun i ↦ Fin.castLE hk (assign i), fun b ↦ ?_⟩
  by_cases hb : b.1 < k₁
  · have hiff : ∀ i : Fin items.length,
        Fin.castLE hk (assign i) = b ↔ assign i = ⟨b.1, hb⟩ := fun i ↦ by
      simp [Fin.ext_iff]
    simp_rw [hiff]
    exact hbin ⟨b.1, hb⟩
  · have hzero : ∀ i : Fin items.length, Fin.castLE hk (assign i) ≠ b := fun i heq ↦ by
      have h1 : (assign i).1 = b.1 := congrArg Fin.val heq
      omega
    simp [hzero]

/-- Monotonicity of bin packing feasibility with respect to capacity `cap`. -/
theorem IsBinPacking.mono_cap {items : List ℕ} {cap₁ cap₂ k : ℕ}
    (h : IsBinPacking items cap₁ k) (hcap : cap₁ ≤ cap₂) : IsBinPacking items cap₂ k := by
  obtain ⟨assign, hbin⟩ := h
  exact ⟨assign, fun b ↦ (hbin b).trans hcap⟩

/-- Placing each item in its own singleton bin is feasible whenever every item fits in `cap`. -/
theorem isBinPacking_length {items : List ℕ} {cap : ℕ} (hfit : ∀ d ∈ items, d ≤ cap) :
    IsBinPacking items cap items.length := by
  refine ⟨fun i ↦ i, fun b ↦ ?_⟩
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hfit items[b] (List.getElem_mem b.2)

/-- Feasibility of `k`-bin packing implies feasibility of `(min k items.length)`-bin packing. -/
theorem isBinPacking_min_length {items : List ℕ} {cap k : ℕ}
    (h : IsBinPacking items cap k) :
    IsBinPacking items cap (min k items.length) := by
  by_cases hk : k ≤ items.length
  · simpa [Nat.min_eq_left hk] using h
  · have hfit : ∀ d ∈ items, d ≤ cap := fun d hd ↦ by
      obtain ⟨assign, hbin⟩ := h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      let idx : Fin items.length := ⟨i, hi⟩
      have hle : items[idx] ≤ ∑ j : Fin items.length,
          if assign j = assign idx then items[j] else 0 := by
        simpa using Finset.single_le_sum
          (f := fun j : Fin items.length ↦ if assign j = assign idx then items[j] else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
      exact hle.trans (hbin (assign idx))
    rw [Nat.min_eq_right (le_of_not_ge hk)]
    exact isBinPacking_length hfit

/-- A feasible bin packing exists if and only if every item has size at most `cap`. -/
theorem exists_isBinPacking_iff {items : List ℕ} {cap : ℕ} :
    (∃ k, IsBinPacking items cap k) ↔ ∀ d ∈ items, d ≤ cap := by
  refine ⟨fun ⟨k, h⟩ d hd ↦ ?_, fun hfit ↦ ⟨items.length, isBinPacking_length hfit⟩⟩
  obtain ⟨assign, hbin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  let idx : Fin items.length := ⟨i, hi⟩
  have hle : items[idx] ≤ ∑ j : Fin items.length,
      if assign j = assign idx then items[j] else 0 := by
    simpa using Finset.single_le_sum
      (f := fun j : Fin items.length ↦ if assign j = assign idx then items[j] else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
  exact hle.trans (hbin (assign idx))

/-- Minimum number of bins of capacity `cap` required to pack `items` (returns `0` when some
item exceeds `cap`). -/
@[expose] noncomputable def binPackingMinBins (items : List ℕ) (cap : ℕ) : ℕ := by
  classical exact if h : ∃ k, IsBinPacking items cap k then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.Optimization.binPackingMinBins`. -/
lemma binPackingMinBins_def (items : List ℕ) (cap : ℕ) :
    binPackingMinBins items cap =
      (by classical exact if h : ∃ k, IsBinPacking items cap k then Nat.find h else 0) :=
  rfl

/-- `binPackingMinBins items cap` attains a feasible bin packing whenever all items fit. -/
theorem isBinPacking_binPackingMinBins {items : List ℕ} {cap : ℕ}
    (hfit : ∀ d ∈ items, d ≤ cap) :
    IsBinPacking items cap (binPackingMinBins items cap) := by
  classical
  have hex : ∃ k, IsBinPacking items cap k := exists_isBinPacking_iff.mpr hfit
  rw [binPackingMinBins_def]
  split_ifs
  exact Nat.find_spec ‹_›

/-- Minimality of `binPackingMinBins`: any feasible `k`-bin packing has `binPackingMinBins ≤ k`. -/
theorem binPackingMinBins_le_of_isBinPacking {items : List ℕ} {cap k : ℕ}
    (h : IsBinPacking items cap k) :
    binPackingMinBins items cap ≤ k := by
  classical
  have hex : ∃ n, IsBinPacking items cap n := ⟨k, h⟩
  rw [binPackingMinBins_def]
  split_ifs
  exact Nat.find_min' ‹_› h

/-- Characterization `binPackingMinBins items cap ≤ k ↔ IsBinPacking items cap k` when all items
fit in `cap`. -/
theorem binPackingMinBins_le_iff {items : List ℕ} {cap k : ℕ}
    (hfit : ∀ d ∈ items, d ≤ cap) :
    binPackingMinBins items cap ≤ k ↔ IsBinPacking items cap k :=
  ⟨fun hle ↦ (isBinPacking_binPackingMinBins hfit).mono_bins hle,
   binPackingMinBins_le_of_isBinPacking⟩

/-- Upper bound `binPackingMinBins items cap ≤ items.length` when all items fit in `cap`. -/
theorem binPackingMinBins_le_length {items : List ℕ} {cap : ℕ}
    (hfit : ∀ d ∈ items, d ≤ cap) :
    binPackingMinBins items cap ≤ items.length :=
  binPackingMinBins_le_of_isBinPacking (isBinPacking_length hfit)

/-! ### Binary Encoding, `InNP`, and Reduction from Positive Partition -/

/-- Canonical prefix-free binary encoding of `BinPackingDecision`. -/
@[expose] def encodeBinPackingDecision (x : BinPackingDecision) : List Bool :=
  encodeBinaryNatList (x.cap :: x.maxBins :: x.items)

/-- Definitional unfolding of `PaperLib.Optimization.encodeBinPackingDecision`. -/
lemma encodeBinPackingDecision_def (x : BinPackingDecision) :
    encodeBinPackingDecision x = encodeBinaryNatList (x.cap :: x.maxBins :: x.items) :=
  rfl

/-- Evaluation equation for `PaperLib.Optimization.encodeBinPackingDecision`. -/
@[grind =]
lemma encodeBinPackingDecision_eq (x : BinPackingDecision) :
    encodeBinPackingDecision x = encodeBinaryNatList (x.cap :: x.maxBins :: x.items) :=
  rfl

/-- Injectivity of `PaperLib.Optimization.encodeBinPackingDecision`. -/
theorem encodeBinPackingDecision_injective : Function.Injective encodeBinPackingDecision := by
  intro x y h
  have hinj := encodeBinaryNatList_injective h
  cases x; cases y
  simp only [List.cons.injEq] at hinj
  obtain ⟨rfl, rfl, rfl⟩ := hinj
  rfl

/-- Decision language for one-dimensional bin packing. -/
@[expose] def binPackingLanguage : Set BinPackingDecision :=
  {x : BinPackingDecision | IsBinPacking x.items x.cap x.maxBins}

/-- Definitional unfolding of `PaperLib.Optimization.binPackingLanguage`. -/
lemma binPackingLanguage_def :
    binPackingLanguage = {x : BinPackingDecision | IsBinPacking x.items x.cap x.maxBins} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.binPackingLanguage`. -/
@[simp, grind =]
lemma mem_binPackingLanguage_iff {x : BinPackingDecision} :
    x ∈ binPackingLanguage ↔ IsBinPacking x.items x.cap x.maxBins :=
  Iff.rfl

section PolyTimeHelpers

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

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

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinOfU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ binOfUnary (f x)) :=
  hf.comp computableInPolyTime_binOfUnary

private lemma plen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idB)

private def binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) : List Bool :=
  iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x (bound x)

@[simp]
private lemma binVal_binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) :
    binVal (binSumLt bound f x) =
      ((List.range (bound x)).map fun i ↦ binVal (f (x, i))).sum := by
  dsimp only [binSumLt]
  have haux : ∀ k, binVal (iterUnary (fun p : (α × ℕ) × List Bool ↦ binAdd p.2 (f p.1))
      (fun _ ↦ []) x k) = ((List.range k).map fun i ↦ binVal (f (x, i))).sum := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih]
  exact haux (bound x)

private lemma pbinSumLt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) idB f) :
    ComputableInPolyTime ea idB (binSumLt bound f) := by
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) idB) idB
      (fun p ↦ binAdd p.2 (f p.1)) :=
    pbinAdd psnd (pfst.comp hf)
  have hlen : ∀ x j, j ≤ bound x →
      (iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x j).length ≤
        C.eval (ea x).length + j := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [iterUnary_succ]; dsimp only; rw [length_binAdd]
      have h1 := ih (by omega)
      have hbf := hBf (x, j)
      simp only [idB, id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbj : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      omega
  exact (hbound.iterate_unary (pconst []) hstep (C + Bb) fun x j hj ↦ by
    rw [Polynomial.eval_add]
    have h1 := hlen x j hj
    have h2 : j ≤ Bb.eval (ea x).length := hj.trans (by simpa [length_unaryUnit] using hBb x)
    omega).of_eq fun _ ↦ rfl

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma encodeBinaryNat_eq_cons' (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma binVal_encodeBinaryNat' (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons' n hn, binVal_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

private lemma digits_two_eq_encodeBinaryNat (n : ℕ) :
    (Nat.digits 2 n).map (fun d ↦ decide (d = 1)) = encodeBinaryNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.map_cons,
        encodeBinaryNat_eq_cons' n hn, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn)
          (by decide))]

private lemma binTrim_eq_encodeBinaryNat (bs : List Bool) :
    binTrim bs = encodeBinaryNat (binVal bs) := by
  rw [binTrim_eq_digits, digits_two_eq_encodeBinaryNat]

private def halfLenBin (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun k ↦ decide (2 * k + 1 < L.length)).length

private lemma halfLenBin_eq (L : List Bool) : halfLenBin L = L.length / 2 := by
  dsimp only [halfLenBin]
  have haux : ∀ n m, 2 * m ≤ n →
      ((List.range m).filter fun k ↦ decide (2 * k + 1 < n)).length =
        min m (n / 2) := fun n m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
        List.filter_singleton]
      by_cases hlt : 2 * m + 1 < n <;> simp [hlt] <;> omega
  by_cases h0 : L.length = 0
  · simp [h0]
  · have hsplit : List.range L.length =
        List.range (L.length / 2) ++ (List.range (L.length - L.length / 2)).map
          (L.length / 2 + ·) := by
      simpa [show L.length / 2 + (L.length - L.length / 2) = L.length by omega] using
        list_range_add (L.length / 2) (L.length - L.length / 2)
    rw [hsplit, List.filter_append, List.length_append, haux L.length (L.length / 2) (by omega),
      min_self]
    have hrem : (((List.range (L.length - L.length / 2)).map (L.length / 2 + ·)).filter
        fun k ↦ decide (2 * k + 1 < L.length)) = [] :=
      List.filter_eq_nil_iff.mpr fun k hk ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
        simp; omega
    simp [hrem]

private def delimBeforeBin (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def numItemsBin (L : List Bool) : ℕ := delimBeforeBin L (halfLenBin L)

private def itemBitsBin (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (halfLenBin L)).flatMap fun p ↦
    if decide (delimBeforeBin L p = i) && L.getD (2 * p) false then
      [L.getD (2 * p + 1) false]
    else []

private lemma enc_pair_props (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    L.length / 2 = u + 1 + L'.length / 2 ∧
    (∀ p < u, L.getD (2 * p) false = true ∧
      L.getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    L.getD (2 * u) false = false ∧
    (∀ q, L.getD (2 * (u + 1 + q)) false = L'.getD (2 * q) false ∧
      L.getD (2 * (u + 1 + q) + 1) false = L'.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ _ => simp; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  dsimp only
  refine ⟨?_, fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    have h2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 3)).2
    exact ⟨by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
      2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using h1,
      by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) by omega] using h2⟩

private lemma delimBeforeBin_cons (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    (∀ p ≤ u, delimBeforeBin L p = 0) ∧
    (∀ q, delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q) := by
  obtain ⟨_, hbit, hsep, hrest⟩ := enc_pair_props d ds
  let u := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  let L' := encodeBinaryNatList ds
  have h0 : ∀ p ≤ u, delimBeforeBin L p = 0 := fun p hp ↦ by
    dsimp only [delimBeforeBin]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr
    have hru : r < u := lt_of_lt_of_le (List.mem_range.mp hr) hp
    rw [(hbit r hru).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  change delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q
  dsimp only [delimBeforeBin]
  rw [list_range_add (u + 1) q, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append]
  have hpre : ((List.range u).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 := h0 u le_rfl
  have hmid : (([u]).filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
    rw [List.filter_singleton, hsep]; rfl
  have hpost : (((List.range q).map (u + 1 + ·)).filter
      fun r ↦ !(L.getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦ !(L'.getD (2 * r) false)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_apply]
      rw [(hrest r).1]
  rw [hpre, hmid, hpost]

private lemma numItemsBin_encodeBinaryNatList (ds : List ℕ) :
    numItemsBin (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numItemsBin, halfLenBin, delimBeforeBin]
  | cons d ds ih =>
    dsimp only [numItemsBin] at ih ⊢
    rw [halfLenBin_eq, (enc_pair_props d ds).1, (delimBeforeBin_cons d ds).2, ← halfLenBin_eq, ih]
    simp; omega

private lemma itemBitsBin_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    binVal (itemBitsBin (encodeBinaryNatList ds) i) = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [itemBitsBin, halfLenBin]
  | cons d ds ih =>
    obtain ⟨hlen, hbit, hsep, hrest⟩ := enc_pair_props d ds
    obtain ⟨hdb0, hdbs⟩ := delimBeforeBin_cons d ds
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    change binVal (itemBitsBin L i) = (d :: ds).getD i 0
    dsimp only [itemBitsBin]
    rw [halfLenBin_eq, hlen, list_range_add (u + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
    have hmid : (if decide (delimBeforeBin L u = i) && L.getD (2 * u) false then
        [L.getD (2 * u + 1) false] else []) = [] := by rw [hsep]; simp
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        rw [hdbs q]; simp
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNat d := by
        have hcongr : ((List.range u).flatMap fun p ↦
            if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
              [L.getD (2 * p + 1) false] else []) =
            (List.range u).map fun p ↦ (encodeBinaryNat d).getD p false := by
          rw [← List.flatMap_pure_eq_map]
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpu := List.mem_range.mp hp
          rw [hdb0 p (by omega), (hbit p hpu).1, (hbit p hpu).2]; rfl
        rw [hcongr]
        refine List.ext_getElem (by simp [u]) fun p hp1 hp2 ↦ ?_
        simp only [List.length_map, List.length_range] at hp1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, hpost, List.append_nil, List.getD_cons_zero, binVal_encodeBinaryNat']
    | succ i' =>
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdb0 p (by have := List.mem_range.mp hp; omega)]; simp
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = itemBitsBin L' i' := by
        rw [List.flatMap_map, itemBitsBin, halfLenBin_eq]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdbs q, (hrest q).1, (hrest q).2]
        have hdec : decide (1 + delimBeforeBin L' q = i' + 1) =
            decide (delimBeforeBin L' q = i') :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hdec]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, List.nil_append, hpost, List.getD_cons_succ, ih i']

private lemma pnumItemsBin :
    ComputableInPolyTime idB unaryUnit numItemsBin := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlenB : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhalf : ComputableInPolyTime idB unaryUnit halfLenBin := by
    have hk : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2k1 := padd (padd hk hk) (pconst 1)
    exact (hlenB.count_lt (plt h2k1 (pfst.comp hlenB))).of_eq fun L ↦ by
      simp [halfLenBin, two_mul]
  have hdelim1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ delimBeforeBin q.1 q.2) := by
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) :=
      (pfst (eb := unaryUnit)).comp pfst
    have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
      simp [delimBeforeBin, two_mul]
  exact ((computableInPolyTime_id idB).prodMk hhalf).comp hdelim1

private lemma pitemBitsBin :
    ComputableInPolyTime (encodeProdList idB unaryUnit) idB (fun q ↦ itemBitsBin q.1 q.2) := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlenB : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhalf : ComputableInPolyTime idB unaryUnit halfLenBin := by
    have hk : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2k1 := padd (padd hk hk) (pconst 1)
    exact (hlenB.count_lt (plt h2k1 (pfst.comp hlenB))).of_eq fun L ↦ by
      simp [halfLenBin, two_mul]
  have hdelim1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ delimBeforeBin q.1 q.2) := by
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) :=
      (pfst (eb := unaryUnit)).comp pfst
    have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
      simp [delimBeforeBin, two_mul]
  have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
  have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := hp1.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hdb := (hL2.prodMk hp2).comp hdelim1
  have hcond := (peq hdb hi2).and (pgetD hL2 (padd hp2 hp2))
  have hbit := (pgetD hL2 (padd (padd hp2 hp2) (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact ((pfst.comp hhalf).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun q ↦ by
      simp [itemBitsBin, two_mul]

private def minClamped (kBits : List Bool) (m : ℕ) : ℕ :=
  ((List.range m).filter fun j ↦ !binLe kBits (binOfUnary j)).length

private lemma minClamped_eq (kBits : List Bool) (m : ℕ) :
    minClamped kBits m = min (binVal kBits) m := by
  dsimp only [minClamped]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton,
      binLe_eq_decide, binVal_binOfUnary]
    by_cases hm : m < binVal kBits
    · have hnot : ¬ (binVal kBits ≤ m) := by omega
      simp [hnot]; omega
    · have hle : binVal kBits ≤ m := by omega
      simp [hle]; omega

private def verifyBP (L w : List Bool) : Bool :=
  let m := numItemsBin L - 2
  let capBits := itemBitsBin L 0
  let k := minClamped (itemBitsBin L 1) m
  decide (2 ≤ numItemsBin L) &&
    ((List.range m).all fun i ↦
      (List.range k).any fun b ↦ w.getD (i * k + b) false) &&
    ((List.range k).all fun b ↦
      binLe (binSumLt (fun _ : List Bool × ℕ ↦ m)
        (fun q ↦ if w.getD (q.2 * k + b) false then itemBitsBin L (q.2 + 2) else [])
        (L, b)) capBits)

private lemma computableInPolyTime_verifyBP :
    ComputableInPolyTime (encodeProdList idB idB) encodeBool (fun p ↦ verifyBP p.1 p.2) := by
  let encP := encodeProdList idB idB
  let encP1 := encodeProdList encP unaryUnit
  let encP2 := encodeProdList encP1 unaryUnit
  have hL : ComputableInPolyTime encP idB Prod.fst := pfst
  have hw : ComputableInPolyTime encP idB Prod.snd := psnd
  have hnum : ComputableInPolyTime encP unaryUnit (fun p ↦ numItemsBin p.1) :=
    hL.comp pnumItemsBin
  have hm : ComputableInPolyTime encP unaryUnit (fun p ↦ numItemsBin p.1 - 2) :=
    psub hnum (pconst 2)
  have hcap : ComputableInPolyTime encP idB (fun p ↦ itemBitsBin p.1 0) :=
    (hL.prodMk (pconst 0)).comp pitemBitsBin
  have hkBits : ComputableInPolyTime encP idB (fun p ↦ itemBitsBin p.1 1) :=
    (hL.prodMk (pconst 1)).comp pitemBitsBin
  have hk : ComputableInPolyTime encP unaryUnit (fun p ↦ minClamped (itemBitsBin p.1 1)
      (numItemsBin p.1 - 2)) :=
    (hm.count_lt (pbinLe (pfst.comp hkBits) (pbinOfU psnd)).not).of_eq fun _ ↦ rfl
  have hp1 : ComputableInPolyTime encP2 encP1 Prod.fst := pfst
  have hP2 : ComputableInPolyTime encP2 encP (fun r ↦ r.1.1) := hp1.comp pfst
  have hi2 : ComputableInPolyTime encP2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
  have hb2 : ComputableInPolyTime encP2 unaryUnit Prod.snd := psnd
  have hcell1 : ComputableInPolyTime encP2 encodeBool (fun r ↦
      r.1.1.2.getD (r.1.2 * minClamped (itemBitsBin r.1.1.1 1)
        (numItemsBin r.1.1.1 - 2) + r.2) false) :=
    pgetD (hP2.comp hw) (padd (pmul hi2 (hP2.comp hk)) hb2)
  have hrow : ComputableInPolyTime encP1 encodeBool (fun q ↦
      (List.range (minClamped (itemBitsBin q.1.1 1) (numItemsBin q.1.1 - 2))).any
        fun b ↦ q.1.2.getD (q.2 * minClamped (itemBitsBin q.1.1 1)
          (numItemsBin q.1.1 - 2) + b) false) :=
    (pfst.comp hk).exists_lt hcell1
  have hallRows : ComputableInPolyTime encP encodeBool (fun p ↦
      (List.range (numItemsBin p.1 - 2)).all fun i ↦
        (List.range (minClamped (itemBitsBin p.1 1) (numItemsBin p.1 - 2))).any
          fun b ↦ p.2.getD (i * minClamped (itemBitsBin p.1 1)
            (numItemsBin p.1 - 2) + b) false) :=
    hm.forall_lt hrow
  have hb1 : ComputableInPolyTime encP2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
  have hi2' : ComputableInPolyTime encP2 unaryUnit Prod.snd := psnd
  have hcell2 : ComputableInPolyTime encP2 encodeBool (fun r ↦
      r.1.1.2.getD (r.2 * minClamped (itemBitsBin r.1.1.1 1)
        (numItemsBin r.1.1.1 - 2) + r.1.2) false) :=
    pgetD (hP2.comp hw) (padd (pmul hi2' (hP2.comp hk)) hb1)
  have hitem : ComputableInPolyTime encP2 idB (fun r ↦ itemBitsBin r.1.1.1 (r.2 + 2)) :=
    ((hP2.comp hL).prodMk (padd hi2' (pconst 2))).comp pitemBitsBin
  have hterm : ComputableInPolyTime encP2 idB (fun r ↦
      if r.1.1.2.getD (r.2 * minClamped (itemBitsBin r.1.1.1 1)
          (numItemsBin r.1.1.1 - 2) + r.1.2) false
      then itemBitsBin r.1.1.1 (r.2 + 2) else []) :=
    ComputableInPolyTime.ite hcell2 hitem (pconst [])
  have hbinSum : ComputableInPolyTime encP1 idB (fun q ↦
      binSumLt (fun _ : (List Bool × List Bool) × ℕ ↦ numItemsBin q.1.1 - 2)
        (fun r ↦ if r.1.1.2.getD (r.2 * minClamped (itemBitsBin r.1.1.1 1)
            (numItemsBin r.1.1.1 - 2) + r.1.2) false
          then itemBitsBin r.1.1.1 (r.2 + 2) else []) q) :=
    pbinSumLt (pfst.comp hm) hterm
  have hbinCheck : ComputableInPolyTime encP1 encodeBool (fun q ↦
      binLe (binSumLt (fun _ : (List Bool × List Bool) × ℕ ↦ numItemsBin q.1.1 - 2)
        (fun r ↦ if r.1.1.2.getD (r.2 * minClamped (itemBitsBin r.1.1.1 1)
            (numItemsBin r.1.1.1 - 2) + r.1.2) false
          then itemBitsBin r.1.1.1 (r.2 + 2) else []) q) (itemBitsBin q.1.1 0)) :=
    pbinLe hbinSum (pfst.comp hcap)
  have hiter_aux : ∀ (n : ℕ) (L w : List Bool) (b : ℕ),
      iterUnary (fun p : (((List Bool × List Bool) × ℕ) × ℕ) × List Bool ↦
          binAdd p.2 (if p.1.1.1.2.getD (p.1.2 * minClamped (itemBitsBin p.1.1.1.1 1)
              (numItemsBin p.1.1.1.1 - 2) + p.1.1.2) false
            then itemBitsBin p.1.1.1.1 (p.1.2 + 2) else []))
        (fun _ ↦ []) ((L, w), b) n =
      iterUnary (fun p : ((List Bool × ℕ) × ℕ) × List Bool ↦
          binAdd p.2 (if w.getD (p.1.2 * minClamped (itemBitsBin L 1)
              (numItemsBin L - 2) + b) false
            then itemBitsBin L (p.1.2 + 2) else []))
        (fun _ ↦ []) (L, b) n := by
    intro n L w b
    induction n with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ n ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hiter_eq : ∀ (L w : List Bool) (b : ℕ),
      binSumLt (fun q : (List Bool × List Bool) × ℕ ↦ numItemsBin q.1.1 - 2)
        (fun r ↦ if r.1.1.2.getD (r.2 * minClamped (itemBitsBin r.1.1.1 1)
            (numItemsBin r.1.1.1 - 2) + r.1.2) false
          then itemBitsBin r.1.1.1 (r.2 + 2) else []) ((L, w), b) =
      binSumLt (fun _ : List Bool × ℕ ↦ numItemsBin L - 2)
        (fun q ↦ if w.getD (q.2 * minClamped (itemBitsBin L 1) (numItemsBin L - 2) + b) false
          then itemBitsBin L (q.2 + 2) else []) (L, b) :=
    fun L w b ↦ hiter_aux (numItemsBin L - 2) L w b
  have hallBins := hk.forall_lt hbinCheck
  refine (((ple (pconst 2) hnum).and hallRows).and hallBins).of_eq fun p ↦ ?_
  rcases p with ⟨L, w⟩
  dsimp only [verifyBP]
  congr 2
  funext b
  exact congrArg (fun s ↦ binLe s (itemBitsBin L 0)) (hiter_eq L w b)

end PolyTimeHelpers

private lemma sum_fin_eq_sum_range_map {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ)
    (hfg : ∀ i : Fin n, f i = g i.1) :
    (∑ i : Fin n, f i) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    congr 1
    · exact ih (fun i ↦ f i.castSucc) (fun i ↦ hfg i.castSucc)
    · exact hfg (Fin.last n)

/-- Unconditional membership of `binPackingLanguage` in `InNP encodeBinPackingDecision`. -/
theorem binPackingLanguage_inNP :
    InNP encodeBinPackingDecision binPackingLanguage := by
  let V : BinPackingDecision × List Bool → Bool :=
    fun p ↦ verifyBP (encodeBinPackingDecision p.1) p.2
  have hEnc : ComputableInPolyTime encodeBinPackingDecision idB encodeBinPackingDecision :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hV : ComputableInPolyTime (encodeProdList encodeBinPackingDecision idB) encodeBool V :=
    (((pfst (eb := idB)).comp hEnc).prodMk (psnd (ea := encodeBinPackingDecision))).comp
      computableInPolyTime_verifyBP
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, V, hV, fun x ↦ ?_⟩
  have hnum : numItemsBin (encodeBinPackingDecision x) = 2 + x.items.length := by
    have h1 := numItemsBin_encodeBinaryNatList (x.cap :: x.maxBins :: x.items)
    simp only [List.length_cons] at h1
    change numItemsBin (encodeBinPackingDecision x) = x.items.length + 1 + 1 at h1
    omega
  have hm : numItemsBin (encodeBinPackingDecision x) - 2 = x.items.length := by omega
  have hcap : binVal (itemBitsBin (encodeBinPackingDecision x) 0) = x.cap := by
    simpa [encodeBinPackingDecision_eq] using
      itemBitsBin_encodeBinaryNatList (x.cap :: x.maxBins :: x.items) 0
  have hmax : binVal (itemBitsBin (encodeBinPackingDecision x) 1) = x.maxBins := by
    simpa [encodeBinPackingDecision_eq] using
      itemBitsBin_encodeBinaryNatList (x.cap :: x.maxBins :: x.items) 1
  have hitem : ∀ (i : ℕ) (hi : i < x.items.length),
      binVal (itemBitsBin (encodeBinPackingDecision x) (i + 2)) = x.items[i] := fun i hi ↦ by
    have hget : binVal (itemBitsBin (encodeBinPackingDecision x) (i + 2)) =
        (x.cap :: x.maxBins :: x.items).getD (i + 2) 0 := by
      simpa [encodeBinPackingDecision_eq] using
        itemBitsBin_encodeBinaryNatList (x.cap :: x.maxBins :: x.items) (i + 2)
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD] at hget
    simpa [hi] using hget
  have hk : minClamped (itemBitsBin (encodeBinPackingDecision x) 1) x.items.length =
      min x.maxBins x.items.length := by
    rw [minClamped_eq, hmax]
  set k := min x.maxBins x.items.length
  refine ⟨fun hx ↦ ?_, fun ⟨w, _, hVw⟩ ↦ ?_⟩
  · obtain ⟨assign, hbin⟩ := isBinPacking_min_length (mem_binPackingLanguage_iff.mp hx)
    change ∀ b : Fin k, (∑ i : Fin x.items.length, if assign i = b then x.items[i] else 0) ≤
      x.cap at hbin
    let w' : List Bool := (List.finRange (x.items.length * k)).map fun idx ↦
      if h : 0 < k then
        decide ((assign ⟨idx.1 / k, (Nat.div_lt_iff_lt_mul h).mpr idx.2⟩).1 = idx.1 % k)
      else false
    have hw_len : w'.length ≤ (encodeBinPackingDecision x).length ^ 2 := by
      have hlen_items : x.items.length ≤ (encodeBinPackingDecision x).length := by
        have h1 := length_le_length_encodeBinaryNatList (x.cap :: x.maxBins :: x.items)
        simp only [List.length_cons] at h1
        change x.items.length + 1 + 1 ≤ (encodeBinPackingDecision x).length at h1
        omega
      have hk_le : k ≤ x.items.length := Nat.min_le_right _ _
      simp only [w', List.length_map, List.length_finRange]
      nlinarith
    have hw_get : ∀ (i : Fin x.items.length) (b : Fin k),
        w'.getD (i.1 * k + b.1) false = decide ((assign i).1 = b.1) := by
      intro i b
      have hkpos : 0 < k := Fin.pos b
      have hlt : i.1 * k + b.1 < x.items.length * k := by
        calc i.1 * k + b.1 < i.1 * k + k := by omega
          _ = (i.1 + 1) * k := by ring
          _ ≤ x.items.length * k := Nat.mul_le_mul_right k i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hlt), List.getElem_finRange]
      simp only [Option.map_some, Option.getD_some]
      split_ifs
      have hdiv : (i.1 * k + b.1) / k = i.1 := by
        rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt b.2, add_zero]
      have hmod : (i.1 * k + b.1) % k = b.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
      simp [hdiv, hmod]
    refine ⟨w', by simp only [Polynomial.eval_pow, Polynomial.eval_X]; exact hw_len, ?_⟩
    have hnum2 : 2 ≤ numItemsBin (encodeBinPackingDecision x) := by omega
    simp only [V, verifyBP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.any_eq_true]
    rw [hm, hk]
    refine ⟨⟨hnum2, fun i hi ↦ ?_⟩, fun b hb ↦ ?_⟩
    · refine ⟨(assign ⟨i, hi⟩).1, (assign ⟨i, hi⟩).2, ?_⟩
      rw [hw_get ⟨i, hi⟩ (assign ⟨i, hi⟩)]
      simp
    · rw [binLe_eq_decide, decide_eq_true_eq, hcap, binVal_binSumLt]
      have hsum : (∑ i : Fin x.items.length, if assign i = ⟨b, hb⟩ then x.items[i] else 0) =
          ((List.range x.items.length).map fun i ↦ binVal
            (if w'.getD (((encodeBinPackingDecision x, b), i).2 * k + b) false then
              itemBitsBin (encodeBinPackingDecision x)
                (((encodeBinPackingDecision x, b), i).2 + 2) else [])).sum := by
        refine sum_fin_eq_sum_range_map _ _ fun i ↦ ?_
        dsimp only
        rw [hw_get i ⟨b, hb⟩]
        by_cases heq : assign i = ⟨b, hb⟩
        · simp only [heq, decide_true, ↓reduceIte, hitem i.1 i.2]
          rfl
        · have heqv : (assign i).1 ≠ b := fun h ↦ heq (Fin.ext h)
          simp only [heq, heqv, decide_false, Bool.false_eq_true, ↓reduceIte, binVal_nil]
      rw [← hsum]
      exact hbin ⟨b, hb⟩
  · change verifyBP (encodeBinPackingDecision x) w = true at hVw
    simp only [verifyBP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.any_eq_true] at hVw
    rw [hm, hk] at hVw
    obtain ⟨⟨_, hrow⟩, hcol⟩ := hVw
    have hassign_ex : ∀ i : Fin x.items.length, ∃ b : Fin k, w.getD (i.1 * k + b.1) false = true :=
      fun i ↦ let ⟨b, hb, hwb⟩ := hrow i.1 i.2; ⟨⟨b, hb⟩, hwb⟩
    choose assign hassign using hassign_ex
    have hk_pack : IsBinPacking x.items x.cap k := by
      refine ⟨assign, fun b ↦ ?_⟩
      have hcb := hcol b.1 b.2
      rw [binLe_eq_decide, decide_eq_true_eq, hcap, binVal_binSumLt] at hcb
      have hsum_rhs : (∑ i : Fin x.items.length, binVal
            (if w.getD (i.1 * k + b.1) false then
              itemBitsBin (encodeBinPackingDecision x) (i.1 + 2) else [])) =
          ((List.range x.items.length).map fun i ↦ binVal
            (if w.getD (((encodeBinPackingDecision x, b.1), i).2 * k + b.1) false then
              itemBitsBin (encodeBinPackingDecision x)
                (((encodeBinPackingDecision x, b.1), i).2 + 2) else [])).sum :=
        sum_fin_eq_sum_range_map _ _ fun _ ↦ rfl
      have hle : (∑ i : Fin x.items.length, if assign i = b then x.items[i] else 0) ≤
          ((List.range x.items.length).map fun i ↦ binVal
            (if w.getD (((encodeBinPackingDecision x, b.1), i).2 * k + b.1) false then
              itemBitsBin (encodeBinPackingDecision x)
                (((encodeBinPackingDecision x, b.1), i).2 + 2) else [])).sum := by
        rw [← hsum_rhs]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases heq : assign i = b
        · have hwb : w.getD (i.1 * k + b.1) false = true := heq ▸ hassign i
          simp only [heq, hwb, ↓reduceIte, hitem i.1 i.2]
          rfl
        · simp only [heq, ↓reduceIte, Nat.zero_le]
      exact hle.trans hcb
    exact mem_binPackingLanguage_iff.mpr (hk_pack.mono_bins (Nat.min_le_left _ _))

/-- Deterministic Karp reduction from positive binary `Partition` (`List ℕ`) to
`BinPackingDecision`. -/
@[expose] def partitionToBinPacking (ds : List ℕ) : BinPackingDecision :=
  let m := ds.length
  let S := ((List.range m).map fun i ↦ ds.getD i 0).sum
  let valid := decide (2 ≤ m) && (List.range m).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
    decide (S % 2 = 0)
  if valid then ⟨ds, S / 2, 2⟩ else ⟨[1], 0, 0⟩

/-- Definitional unfolding of `PaperLib.Optimization.partitionToBinPacking`. -/
lemma partitionToBinPacking_def (ds : List ℕ) :
    partitionToBinPacking ds =
      let m := ds.length
      let S := ((List.range m).map fun i ↦ ds.getD i 0).sum
      let valid := decide (2 ≤ m) && (List.range m).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
        decide (S % 2 = 0)
      if valid then ⟨ds, S / 2, 2⟩ else ⟨[1], 0, 0⟩ :=
  rfl

private lemma sum_range_getD_eq_sum (ds : List ℕ) :
    ((List.range ds.length).map fun i ↦ ds.getD i 0).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih]

private lemma forall_range_getD_iff {P : ℕ → Prop} [DecidablePred P] (ds : List ℕ) :
    ((List.range ds.length).all fun i ↦ decide (P (ds.getD i 0))) = true ↔
      ∀ d ∈ ds, P d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, Function.comp_def,
      List.getD_cons_succ, ih, List.mem_cons, forall_eq_or_imp]

private lemma sum_fin_eq_sum (ds : List ℕ) : (∑ i : Fin ds.length, ds[i]) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    change (∑ i : Fin (ds.length + 1), (d :: ds)[i]) = (d :: ds).sum
    rw [Fin.sum_univ_succ, List.sum_cons]
    exact congrArg (d + ·) ih

/-- Soundness and completeness of `PaperLib.Optimization.partitionToBinPacking`. -/
theorem partitionToBinPacking_mem_iff (ds : List ℕ) :
    partitionToBinPacking ds ∈ binPackingLanguage ↔ ds ∈ posPartitionLanguage := by
  dsimp only [partitionToBinPacking]
  rw [sum_range_getD_eq_sum, mem_binPackingLanguage_iff,
    mem_posPartitionLanguage_iff, mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero,
    Finset.twoWayPartitionImb_eq_zero_iff]
  set S := ds.sum
  have hsum_fin : (∑ i : Fin ds.length, ds[i]) = S := sum_fin_eq_sum ds
  by_cases hvalid : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ S % 2 = 0
  · obtain ⟨hm, hpos, hev⟩ := hvalid
    have hval_true : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
        decide (S % 2 = 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, forall_range_getD_iff]
      exact ⟨⟨hm, hpos⟩, hev⟩
    simp only [hval_true, ↓reduceIte]
    refine ⟨fun ⟨assign, hbin⟩ ↦ ?_, fun ⟨_, _, ⟨E, hE⟩⟩ ↦ ?_⟩
    · let E : Finset (Fin ds.length) := Finset.univ.filter fun i ↦ assign i = 0
      have h0 : (∑ i ∈ E, ds[i]) ≤ S / 2 := by
        simpa [E, Finset.sum_filter] using hbin 0
      have h1 : (∑ i ∈ Eᶜ, ds[i]) ≤ S / 2 := by
        have hcomp : Eᶜ = Finset.univ.filter fun i ↦ assign i = 1 := by
          ext i
          rcases h : assign i with ⟨v, hv⟩
          rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
          · simp [E, h]
          · simp [E, h]
        simpa [hcomp, Finset.sum_filter] using hbin 1
      have hadd : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = S := by
        rw [Finset.sum_add_sum_compl, hsum_fin]
      have hE_nat : (∑ i ∈ E, ds[i]) = (∑ i ∈ Eᶜ, ds[i]) := by omega
      exact ⟨hm, hpos, ⟨E, by exact_mod_cast hE_nat⟩⟩
    · have hE_nat : (∑ i ∈ E, ds[i]) = (∑ i ∈ Eᶜ, ds[i]) := by exact_mod_cast hE
      have hadd : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = S := by
        rw [Finset.sum_add_sum_compl, hsum_fin]
      refine ⟨fun i ↦ if i ∈ E then 0 else 1, fun b ↦ ?_⟩
      fin_cases b
      · have hs : (∑ i : Fin ds.length,
            if (if i ∈ E then (0 : Fin 2) else 1) = (0 : Fin 2) then ds[i] else 0) =
            ∑ i ∈ E, ds[i] := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          by_cases hi : i ∈ E <;> simp [hi]
        change (∑ i : Fin ds.length,
            if (if i ∈ E then (0 : Fin 2) else 1) = (0 : Fin 2) then ds[i] else 0) ≤ S / 2
        rw [hs]; omega
      · have hs : (∑ i : Fin ds.length,
            if (if i ∈ E then (0 : Fin 2) else 1) = (1 : Fin 2) then ds[i] else 0) =
            ∑ i ∈ Eᶜ, ds[i] := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          by_cases hi : i ∈ E <;> simp [hi]
        change (∑ i : Fin ds.length,
            if (if i ∈ E then (0 : Fin 2) else 1) = (1 : Fin 2) then ds[i] else 0) ≤ S / 2
        rw [hs]; omega
  · have hval_false : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
        decide (S % 2 = 0)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq, forall_range_getD_iff] at h
      exact hvalid ⟨h.1.1, h.1.2, h.2⟩
    simp only [hval_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨assign, _⟩ ↦ Fin.elim0 (assign ⟨0, by decide⟩),
      fun ⟨hm, hpos, ⟨E, hE⟩⟩ ↦ ?_⟩
    have hE_nat : (∑ i ∈ E, ds[i]) = (∑ i ∈ Eᶜ, ds[i]) := by exact_mod_cast hE
    have hadd : (∑ i ∈ E, ds[i]) + (∑ i ∈ Eᶜ, ds[i]) = S := by
      rw [Finset.sum_add_sum_compl, hsum_fin]
    exact (hvalid ⟨hm, hpos, by omega⟩).elim

private def encodeNatToken (bs : List Bool) : List Bool :=
  (binTrim bs).flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma encodeNatToken_eq (bs : List Bool) :
    encodeNatToken bs = encodeBinaryNatList [binVal bs] := by
  simp [encodeNatToken, binTrim_eq_encodeBinaryNat]

private lemma pencodeNatToken {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ encodeNatToken (f x)) := by
  have htrim : ComputableInPolyTime ea idB (fun x ↦ binTrim (f x)) :=
    hf.comp computableInPolyTime_binTrim
  have hpair : ComputableInPolyTime (encodeProdList ea unaryUnit) idB
      (fun q : α × ℕ ↦ [true, (binTrim (f q.1)).getD q.2 false]) :=
    ((pconst true).prodMk (((pgetD (pfst.comp htrim) psnd).prodMk (pconst [])).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hfm : ComputableInPolyTime ea idB
      (fun x ↦ (binTrim (f x)).flatMap fun b ↦ [true, b]) := by
    refine ((plen htrim).build_flatMap_bool hpair).of_eq fun x ↦ ?_
    have hrb : binTrim (f x) =
        (List.range (binTrim (f x)).length).map fun p ↦ (binTrim (f x)).getD p false :=
      List.ext_getElem (by simp) fun p hp _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    conv_rhs => rw [hrb, List.flatMap_map]
  exact pappend hfm (pconst [false, false])

/-- Deterministic polynomial-time computability of
`PaperLib.Optimization.partitionToBinPacking`. -/
theorem computableInPolyTime_partitionToBinPacking :
    ComputableInPolyTime encodeBinaryNatList encodeBinPackingDecision
      partitionToBinPacking := by
  let enc1 := encodeProdList idB unaryUnit
  have hL : ComputableInPolyTime idB idB id := computableInPolyTime_id idB
  have hnum : ComputableInPolyTime idB unaryUnit numItemsBin := pnumItemsBin
  have hdBits : ComputableInPolyTime enc1 idB (fun q ↦ itemBitsBin q.1 q.2) := pitemBitsBin
  let sumBits : List Bool → List Bool := binSumLt numItemsBin (fun q ↦ itemBitsBin q.1 q.2)
  have hsBits : ComputableInPolyTime idB idB sumBits := pbinSumLt hnum hdBits
  have hvalid : ComputableInPolyTime idB encodeBool (fun L ↦
      decide (2 ≤ numItemsBin L) &&
      (List.range (numItemsBin L)).all (fun i ↦ binLe [true] (itemBitsBin L i)) &&
      !(sumBits L).headD false) := by
    have h2le := ple (pconst 2) hnum
    have hall := hnum.forall_lt (pbinLe (pconst [true]) hdBits)
    have hev := (hsBits.comp computableInPolyTime_list_headD).not
    exact (h2le.and hall).and hev
  have hbBits : ComputableInPolyTime idB idB (fun L ↦ (sumBits L).tail) :=
    hsBits.comp computableInPolyTime_list_tail
  have htokB := pencodeNatToken hbBits
  have htwo : ComputableInPolyTime idB idB (fun _ ↦ encodeBinaryNatList [2]) :=
    pconst (encodeBinaryNatList [2])
  have hyes : ComputableInPolyTime idB idB
      (fun L ↦ encodeNatToken (sumBits L).tail ++ encodeBinaryNatList [2] ++ L) :=
    pappend (pappend htokB htwo) hL
  have hno : ComputableInPolyTime idB idB
      (fun _ ↦ encodeBinPackingDecision ⟨[1], 0, 0⟩) :=
    pconst (encodeBinPackingDecision ⟨[1], 0, 0⟩)
  have hfull : ComputableInPolyTime idB idB (fun L ↦
      if (decide (2 ≤ numItemsBin L) &&
          (List.range (numItemsBin L)).all (fun i ↦ binLe [true] (itemBitsBin L i)) &&
          !(sumBits L).headD false)
      then encodeNatToken (sumBits L).tail ++ encodeBinaryNatList [2] ++ L
      else encodeBinPackingDecision ⟨[1], 0, 0⟩) :=
    ComputableInPolyTime.ite hvalid hyes hno
  refine hfull.reencode (eb := encodeBinPackingDecision) fun ds ↦ ?_
  have hm : numItemsBin (encodeBinaryNatList ds) = ds.length :=
    numItemsBin_encodeBinaryNatList ds
  have hd : ∀ i, binVal (itemBitsBin (encodeBinaryNatList ds) i) = ds.getD i 0 :=
    itemBitsBin_encodeBinaryNatList ds
  have hs : binVal (sumBits (encodeBinaryNatList ds)) = ds.sum := by
    dsimp only [sumBits]
    rw [binVal_binSumLt, hm, ← sum_range_getD_eq_sum ds]
    congr 1; exact List.map_congr_left fun i _ ↦ hd i
  have hall : ((List.range (numItemsBin (encodeBinaryNatList ds))).all fun i ↦
      binLe [true] (itemBitsBin (encodeBinaryNatList ds) i)) =
      ((List.range ds.length).all fun i ↦ decide (1 ≤ ds.getD i 0)) := by
    rw [hm]
    congr 1; funext i
    rw [binLe_eq_decide, hd i]
    simp [binVal_cons]
  have hev : (!(sumBits (encodeBinaryNatList ds)).headD false) = decide (ds.sum % 2 = 0) := by
    rw [headD_eq_decide_mod_two, hs]
    by_cases h0 : ds.sum % 2 = 0
    · simp [h0]
    · have h1 : ds.sum % 2 = 1 := by omega
      simp [h1]
  have hb : binVal (sumBits (encodeBinaryNatList ds)).tail = ds.sum / 2 := by
    rw [binVal_tail, hs]
  dsimp only [partitionToBinPacking]
  rw [sum_range_getD_eq_sum]
  change encodeBinPackingDecision (if _ then _ else _) = (if _ then _ else _)
  rw [hall, hev, hm]
  cases hcond : (decide (2 ≤ ds.length) &&
      (List.range ds.length).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
      decide (ds.sum % 2 = 0))
  · rfl
  · simp only [↓reduceIte, encodeNatToken_eq, hb, encodeBinPackingDecision_eq]
    simp only [encodeBinaryNatList_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]

/-- Polynomial-time many-one (Karp) reduction from `posPartitionLanguage` to
`binPackingLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_binPacking :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinPackingDecision
      posPartitionLanguage binPackingLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToBinPacking, computableInPolyTime_partitionToBinPacking,
      fun ds ↦ (partitionToBinPacking_mem_iff ds).symm⟩

/-- Composed polynomial-time many-one (Karp) reduction from canonical `threeSATLanguage` to
`binPackingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_binPacking :
    PolyTimeManyOneReducible encodeThreeSAT encodeBinPackingDecision
      threeSATLanguage binPackingLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_binPacking

/-- One-dimensional bin packing (`binPackingLanguage`) is unconditionally $\mathrm{NP}$-hard. -/
theorem binPackingLanguage_isNPHard :
    IsNPHard encodeBinPackingDecision binPackingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_binPacking

/-- One-dimensional bin packing (`binPackingLanguage`) is unconditionally $\mathrm{NP}$-complete. -/
theorem binPackingLanguage_isNPComplete :
    IsNPComplete encodeBinPackingDecision binPackingLanguage :=
  IsNPComplete.of_threeSAT_reducible binPackingLanguage_inNP
    polyTimeManyOneReducible_threeSAT_binPacking

/-- Cook--Karp $\mathrm{P} = \mathrm{NP}$ collapse equivalence for one-dimensional bin packing. -/
theorem inP_binPackingLanguage_iff_eq :
    InP encodeBinPackingDecision binPackingLanguage ↔
      {S : Set BinPackingDecision | InP encodeBinPackingDecision S} =
        {S : Set BinPackingDecision | InNP encodeBinPackingDecision S} :=
  binPackingLanguage_isNPComplete.inP_iff_eq

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Positive bin packing witness: `[5, 5, 2, 2]` packs into `2` bins of capacity `7`. -/
theorem binPacking_witness_yes :
    (⟨[5, 5, 2, 2], 7, 2⟩ : BinPackingDecision) ∈ binPackingLanguage ∧
    binPackingMinBins [5, 5, 2, 2] 7 = 2 := by
  have h2 : IsBinPacking [5, 5, 2, 2] 7 2 := by
    refine ⟨![0, 1, 0, 1], fun b ↦ ?_⟩
    fin_cases b <;> decide
  have hnot1 : ¬ IsBinPacking [5, 5, 2, 2] 7 1 := fun h ↦ by
    have hsum := sum_le_mul_of_isBinPacking h
    simp [Fin.sum_univ_four] at hsum
  refine ⟨mem_binPackingLanguage_iff.mpr h2,
    le_antisymm (binPackingMinBins_le_of_isBinPacking h2) ?_⟩
  by_contra hlt; push Not at hlt
  have h1 : binPackingMinBins [5, 5, 2, 2] 7 ≤ 1 := by omega
  exact hnot1 ((binPackingMinBins_le_iff (by decide)).mp h1)

/-- Negative bin packing witness: `[4, 3, 3]` cannot pack into `2` bins of capacity `5`. -/
theorem binPacking_witness_no :
    (⟨[4, 3, 3], 5, 2⟩ : BinPackingDecision) ∉ binPackingLanguage ∧
    binPackingMinBins [4, 3, 3] 5 = 3 := by
  have hnot2 : ¬ IsBinPacking [4, 3, 3] 5 2 := by
    rw [isBinPacking_iff]
    decide
  have h3 : IsBinPacking [4, 3, 3] 5 3 :=
    isBinPacking_length (by decide)
  refine ⟨fun h ↦ hnot2 (mem_binPackingLanguage_iff.mp h),
    le_antisymm (binPackingMinBins_le_of_isBinPacking h3) ?_⟩
  by_contra hlt; push Not at hlt
  have h2 : binPackingMinBins [4, 3, 3] 5 ≤ 2 := by omega
  exact hnot2 ((binPackingMinBins_le_iff (by decide)).mp h2)

end PaperLib.Optimization
