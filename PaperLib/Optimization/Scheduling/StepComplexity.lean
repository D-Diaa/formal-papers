module

public import PaperLib.Computability.Complexity.PartitionReduction
public import PaperLib.Optimization.Scheduling.StepReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.Scheduling.StepEncoding
import PaperLib.Optimization.Scheduling.StepVerification

/-!
# Polynomial-Time Reduction and $\mathrm{NP}$-Completeness of Step-Deteriorating $\sum C_j$

Polynomial-time `ArrayMachine` realization of the paired-job Karp reduction
`Scheduling.partitionToStepDetCompletion` from `Computability.posPartitionLanguage`
(`Computability.encodeBinaryNatList`) to `Scheduling.stepDetCompletionLanguage`
(`Scheduling.encodeStepDetCompletion`). Combining this Karp reduction with the polynomial-time
certificate verifier `Scheduling.inNP_stepDetCompletionLanguage` and the 3-SAT-to-Partition
reduction `Computability.polyTimeManyOneReducible_threeSAT_posPartition` establishes unconditional
standard Lean axioms $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the Cook–Karp
$\mathrm{P} = \mathrm{NP}$ collapse equivalence for $1 \mid \mathrm{step\text{-}det} \mid \sum C_j$.

## Main declarations

- `Scheduling.computableInPolyTime_partitionToStepDetCompletion`: deterministic polynomial-time
  computability of `partitionToStepDetCompletion` from `encodeBinaryNatList` to
  `encodeStepDetCompletion`.
- `Scheduling.polyTimeManyOneReducible_posPartition_stepDetCompletion` and
  `Scheduling.polyTimeManyOneReducible_threeSAT_stepDetCompletion`: polynomial-time many-one (Karp)
  reductions from `posPartitionLanguage` and `threeSATLanguage` to `stepDetCompletionLanguage`.
- `Scheduling.isNPHard_stepDetCompletionLanguage`,
  `Scheduling.isNPComplete_stepDetCompletionLanguage`, and
  `Scheduling.inP_stepDetCompletionLanguage_iff_eq`: unconditional $\mathrm{NP}$-hardness,
  $\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$ collapse equivalence.
-/

public section

namespace Scheduling

open Computability

section PolyTimeReduction

private abbrev idB : List Bool → List Bool := id

private abbrev idSym : List StepDetSymbol → List StepDetSymbol := id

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

private lemma pbinSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binSub (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binSub

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binMul (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinOfU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ binOfUnary (f x)) :=
  hf.comp computableInPolyTime_binOfUnary

private def binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) : List Bool :=
  iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x (bound x)

@[simp] private lemma binVal_binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) :
    binVal (binSumLt bound f x) = ((List.range (bound x)).map fun i ↦ binVal (f (x, i))).sum := by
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
      have hbf := hBf (x, j); simp only [idB, id_eq, length_encodeProdList, length_unaryUnit] at hbf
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

private def binProdLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) : List Bool :=
  iterUnary (fun p ↦ binMul p.2 (f p.1)) (fun _ ↦ [true]) x (bound x)

@[simp] private lemma binVal_binProdLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) :
    binVal (binProdLt bound f x) = ((List.range (bound x)).map fun i ↦ binVal (f (x, i))).prod := by
  dsimp only [binProdLt]
  have haux : ∀ k, binVal (iterUnary (fun p : (α × ℕ) × List Bool ↦ binMul p.2 (f p.1))
      (fun _ ↦ [true]) x k) = ((List.range k).map fun i ↦ binVal (f (x, i))).prod := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih]
  exact haux (bound x)

private lemma pbinProdLt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) idB f) :
    ComputableInPolyTime ea idB (binProdLt bound f) := by
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) idB) idB
      (fun p ↦ binMul p.2 (f p.1)) :=
    pbinMul psnd (pfst.comp hf)
  have hlen : ∀ x j, j ≤ bound x →
      (iterUnary (fun p ↦ binMul p.2 (f p.1)) (fun _ ↦ [true]) x j).length ≤
        1 + 2 * j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [iterUnary_succ]; dsimp only
      have hmul := length_binMul_le
        (iterUnary (fun p ↦ binMul p.2 (f p.1)) (fun _ ↦ [true]) x j) (f (x, j))
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [idB, id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbj : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      rw [show 2 * (j + 1) * C.eval (ea x).length =
        2 * j * C.eval (ea x).length + 2 * C.eval (ea x).length by ring]
      omega
  exact (hbound.iterate_unary (pconst [true]) hstep
    (Polynomial.C 1 + Polynomial.C 2 * Bb * C) fun x j hj ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := hlen x j hj
      have h2 : j ≤ Bb.eval (ea x).length := hj.trans (by simpa [length_unaryUnit] using hBb x)
      have h3 : 2 * j * C.eval (ea x).length ≤
          2 * Bb.eval (ea x).length * C.eval (ea x).length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
      omega).of_eq fun _ ↦ rfl

/-! ### Input Word Parsing for `encodeBinaryNatList` -/

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma binVal_encodeBinaryNat (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, binVal_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

private lemma binVal_tail_and_even (bs : List Bool) :
    binVal bs.tail = binVal bs / 2 ∧
    Bool.not (bs.headD false) = decide (binVal bs % 2 = 0) := by
  cases bs with
  | nil => simp
  | cons b rest =>
    cases b
    · simp only [List.tail_cons, List.headD_cons, Bool.not_false, binVal_cons, Bool.toNat_false,
        zero_add]
      have hm : (2 * binVal rest) % 2 = 0 := by omega
      exact ⟨by omega, (decide_eq_true hm).symm⟩
    · simp only [List.tail_cons, List.headD_cons, Bool.not_true, binVal_cons, Bool.toNat_true]
      have hm : (1 + 2 * binVal rest) % 2 ≠ 0 := by omega
      exact ⟨by omega, (decide_eq_false hm).symm⟩

private def halfLen (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun k ↦ decide (2 * k + 1 < L.length)).length

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma halfLen_eq (L : List Bool) : halfLen L = L.length / 2 := by
  dsimp only [halfLen]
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

private def numItems (L : List Bool) : ℕ := delimBeforeBin L (halfLen L)

private def dBits (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (halfLen L)).flatMap fun p ↦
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
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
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

private lemma numItems_encodeBinaryNatList (ds : List ℕ) :
    numItems (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numItems, halfLen, delimBeforeBin]
  | cons d ds ih =>
    dsimp only [numItems] at ih ⊢
    rw [halfLen_eq, (enc_pair_props d ds).1, (delimBeforeBin_cons d ds).2, ← halfLen_eq, ih]
    simp; omega

private lemma dBits_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    binVal (dBits (encodeBinaryNatList ds) i) = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [dBits, halfLen]
  | cons d ds ih =>
    obtain ⟨hlen, hbit, hsep, hrest⟩ := enc_pair_props d ds
    obtain ⟨hdb0, hdbs⟩ := delimBeforeBin_cons d ds
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    change binVal (dBits L i) = (d :: ds).getD i 0
    dsimp only [dBits]
    rw [halfLen_eq, hlen, list_range_add (u + 1), List.range_succ, List.flatMap_append,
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
      rw [hpre, hpost, List.append_nil, List.getD_cons_zero, binVal_encodeBinaryNat]
    | succ i' =>
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdb0 p (by have := List.mem_range.mp hp; omega)]; simp
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = dBits L' i' := by
        rw [List.flatMap_map, dBits, halfLen_eq]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdbs q, (hrest q).1, (hrest q).2]
        have hdec : decide (1 + delimBeforeBin L' q = i' + 1) =
            decide (delimBeforeBin L' q = i') :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hdec]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, List.nil_append, hpost, List.getD_cons_succ, ih i']

/-! ### Word-Level Parameter and Triplet Builders -/

private def sBits (L : List Bool) : List Bool :=
  binSumLt numItems (fun q ↦ dBits q.1 q.2) L

private def validBits (L : List Bool) : Bool :=
  decide (2 ≤ numItems L) &&
    (List.range (numItems L)).all (fun i ↦ binLe [true] (dBits L i)) &&
    Bool.not ((sBits L).headD false)

private def bBits (L : List Bool) : List Bool := (sBits L).tail

private def zBits (L : List Bool) : List Bool :=
  binProdLt numItems (fun q ↦ binOfUnary (q.2 + 1)) L

private def rBits (L : List Bool) (i : ℕ) : List Bool :=
  binProdLt (fun x : List Bool × ℕ ↦ numItems x.1)
    (fun r ↦ if decide (r.2 + 1 = numItems r.1.1 - r.1.2) then [true] else binOfUnary (r.2 + 1))
    (L, i)

private def qBits (L : List Bool) (i : ℕ) : List Bool :=
  binMul (binOfUnary (numItems L + 2)) (rBits L i)

private def gBitsW (L : List Bool) : List Bool :=
  binAdd (binMul (binMul (binMul (binOfUnary (numItems L + 3)) (binOfUnary (numItems L + 3)))
    (zBits L)) (sBits L)) [true]

private def pow4Bits (k : ℕ) : List Bool :=
  binProdLt id (fun _ ↦ [false, false, true]) k

private def mBits (L : List Bool) (k : ℕ) : List Bool :=
  binMul (pow4Bits k) (gBitsW L)

private def hBits (L : List Bool) (i : ℕ) : List Bool :=
  binAdd (binSumLt Prod.snd (fun r ↦ mBits r.1.1 r.2) (L, i))
    (binMul (zBits L) (sBits L))

private def hEnfBits (L : List Bool) : List Bool :=
  binAdd (binSumLt numItems (fun q ↦ mBits q.1 q.2) L)
    (binMul (zBits L) (bBits L))

private def c0TermBits (L : List Bool) (i : ℕ) : List Bool :=
  let m := numItems L
  let mi := mBits L i
  let di := dBits L i
  binAdd
    (binAdd (binMul (binOfUnary (2 * m + 1 - i)) mi) (binMul (binOfUnary (m - i)) mi))
    (binMul (binMul (binOfUnary (m - i)) (binAdd (zBits L) (qBits L i))) di)

private def c0Bits (L : List Bool) : List Bool :=
  binAdd (binSumLt numItems (fun q ↦ c0TermBits q.1 q.2) L)
    (binMul (binOfUnary (numItems L + 1)) (mBits L (numItems L)))

private def wLateBits (L : List Bool) : List Bool :=
  binSumLt numItems (fun q ↦ binOfUnary (numItems q.1 - q.2)) L

private def pPairBits (L : List Bool) : List Bool := binAdd (c0Bits L) [true]

private def cAllBBits (L : List Bool) : List Bool :=
  binAdd (c0Bits L) (binMul (wLateBits L) (pPairBits L))

private def kBits (L : List Bool) : List Bool :=
  binSub (cAllBBits L) (binMul (zBits L) (bBits L))

private def pEnfBits (L : List Bool) : List Bool := binAdd (kBits L) [true]

private def jobRevTriplets (a b h : List Bool) : List Bool :=
  binEncodeNatRevTriplets a ++ symToRevTriplet .fieldSep ++
    binEncodeNatRevTriplets b ++ symToRevTriplet .fieldSep ++
    binEncodeNatRevTriplets h ++ symToRevTriplet .jobSep

private def activeRevTriplets (L : List Bool) : List Bool :=
  ((List.range (numItems L)).flatMap fun i ↦
      jobRevTriplets (binAdd (mBits L i) (binMul (zBits L) (dBits L i)))
        (binAdd (pPairBits L) (binMul (qBits L i) (dBits L i))) (hBits L i) ++
      jobRevTriplets (mBits L i) (pPairBits L) (hBits L i)) ++
    jobRevTriplets (mBits L (numItems L)) (pEnfBits L) (hEnfBits L) ++
    symToRevTriplet .threshSep ++ binEncodeNatRevTriplets (kBits L)

private lemma binVal_pow4Bits (k : ℕ) : binVal (pow4Bits k) = 4 ^ k := by
  dsimp only [pow4Bits]
  rw [binVal_binProdLt]
  have h4 : binVal [false, false, true] = 4 := by simp
  simp only [id_eq, h4]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, pow_succ]

private lemma jobRevTriplets_eq (a b h : List Bool) :
    jobRevTriplets a b h =
      (encodeNatBin (binVal a) ++ [StepDetSymbol.fieldSep] ++ encodeNatBin (binVal b) ++
        [StepDetSymbol.fieldSep] ++ encodeNatBin (binVal h) ++
        [StepDetSymbol.jobSep]).flatMap symToRevTriplet := by
  simp only [jobRevTriplets, binEncodeNatRevTriplets_eq, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private lemma eval_word_reduction (ds : List ℕ) :
    (if validBits (encodeBinaryNatList ds) then
      revDecode (activeRevTriplets (encodeBinaryNatList ds)).reverse
    else encodeStepDetCompletion ⟨[(1, 0, 0)], 0⟩) =
      encodeStepDetCompletion (partitionToStepDetCompletion ds) := by
  let L := encodeBinaryNatList ds
  let m := ds.length
  let S := ((List.range m).map fun i ↦ ds.getD i 0).sum
  let valid := decide (2 ≤ m) && (List.range m).all (fun i ↦ decide (1 ≤ ds.getD i 0)) &&
    decide (S % 2 = 0)
  let B := S / 2
  let Z := ((List.range m).map (· + 1)).prod
  let R (i : ℕ) := ((List.range m).map fun k ↦ if k + 1 = m - i then 1 else k + 1).prod
  let Q (i : ℕ) := (m + 2) * R i
  let G := (m + 3) * (m + 3) * Z * S + 1
  let M (k : ℕ) := 4 ^ k * G
  let H (i : ℕ) := ((List.range i).map M).sum + Z * S
  let hEnf := ((List.range m).map M).sum + Z * B
  let c0 := ((List.range m).map fun i ↦
    (2 * m + 1 - i) * M i + (m - i) * M i + (m - i) * (Z + Q i) * ds.getD i 0).sum +
    (m + 1) * M m
  let wLate := ((List.range m).map fun i ↦ m - i).sum
  let pPair := c0 + 1
  let cAllB := c0 + wLate * pPair
  let K := cAllB - Z * B
  let pEnf := K + 1
  let jobs := ((List.range m).flatMap fun i ↦
    [(M i + Z * ds.getD i 0, pPair + Q i * ds.getD i 0, H i),
     (M i, pPair, H i)]) ++ [(M m, pEnf, hEnf)]
  have hm : numItems L = m := numItems_encodeBinaryNatList ds
  have hd : ∀ i, binVal (dBits L i) = ds.getD i 0 := dBits_encodeBinaryNatList ds
  have hs : binVal (sBits L) = S := by simp [sBits, S, hm, hd]
  have hv : validBits L = valid := by
    dsimp only [validBits, valid]
    rw [hm, (binVal_tail_and_even (sBits L)).2, hs]
    have hall : ((List.range m).all fun i ↦ binLe [true] (dBits L i)) =
        ((List.range m).all fun i ↦ decide (1 ≤ ds.getD i 0)) :=
      Bool.eq_iff_iff.mpr (by simp [binLe_eq_decide, hd])
    rw [hall]
  have hb : binVal (bBits L) = B := by
    dsimp only [bBits, B]; rw [(binVal_tail_and_even (sBits L)).1, hs]
  have hz : binVal (zBits L) = Z := by simp [zBits, Z, hm]
  have hr : ∀ i, binVal (rBits L i) = R i := fun i ↦ by
    dsimp only [rBits, R]; rw [binVal_binProdLt, hm]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_
    dsimp only; simp only [hm, decide_eq_true_eq]
    split_ifs <;> simp
  have hq : ∀ i, binVal (qBits L i) = Q i := fun i ↦ by simp [qBits, Q, hm, hr i]
  have hg : binVal (gBitsW L) = G := by simp [gBitsW, G, hm, hz, hs]
  have hM : ∀ k, binVal (mBits L k) = M k := fun k ↦ by simp [mBits, M, binVal_pow4Bits, hg]
  have hH : ∀ i, binVal (hBits L i) = H i := fun i ↦ by simp [hBits, H, hM, hz, hs]
  have hhE : binVal (hEnfBits L) = hEnf := by simp [hEnfBits, hEnf, hm, hM, hz, hb]
  have hc0 : binVal (c0Bits L) = c0 := by simp [c0Bits, c0TermBits, c0, hm, hM, hz, hq, hd]
  have hwL : binVal (wLateBits L) = wLate := by simp [wLateBits, wLate, hm]
  have hpP : binVal (pPairBits L) = pPair := by simp [pPairBits, pPair, hc0]
  have hcA : binVal (cAllBBits L) = cAllB := by simp [cAllBBits, cAllB, hc0, hwL, hpP]
  have hk : binVal (kBits L) = K := by simp [kBits, K, hcA, hz, hb]
  have hpE : binVal (pEnfBits L) = pEnf := by simp [pEnfBits, pEnf, hk]
  rw [partitionToStepDetCompletion_def]
  change (if validBits L then revDecode (activeRevTriplets L).reverse
    else encodeStepDetCompletion ⟨[(1, 0, 0)], 0⟩) =
    encodeStepDetCompletion (if valid then ⟨jobs, K⟩ else ⟨[(1, 0, 0)], 0⟩)
  rw [hv]
  cases valid
  · rfl
  · simp only [↓reduceIte]
    have hact : activeRevTriplets L =
        (encodeStepDetCompletion ⟨jobs, K⟩).flatMap symToRevTriplet := by
      dsimp only [activeRevTriplets, jobs]
      rw [encodeStepDetCompletion_def, hm]
      simp only [jobRevTriplets_eq, binVal_binAdd, binVal_binMul, hM, hz, hd, hpP, hq, hH, hpE,
        hhE, hk, binEncodeNatRevTriplets_eq, List.flatMap_assoc, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hact, revDecode_flatMap_reverse]

/-- `partitionToStepDetCompletion` is computable in deterministic polynomial time from
`encodeBinaryNatList` to `encodeStepDetCompletion`. -/
theorem computableInPolyTime_partitionToStepDetCompletion :
    ComputableInPolyTime encodeBinaryNatList encodeStepDetCompletion
      partitionToStepDetCompletion := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlenB : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhalf : ComputableInPolyTime idB unaryUnit halfLen := by
    have hk : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2k1 := padd (padd hk hk) (pconst 1)
    exact (hlenB.count_lt (plt h2k1 (pfst.comp hlenB))).of_eq fun L ↦ by
      simp [halfLen, two_mul]
  have hdelim1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ delimBeforeBin q.1 q.2) := by
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := (pfst (eb := unaryUnit)).comp pfst
    have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
      simp [delimBeforeBin, two_mul]
  have hnum : ComputableInPolyTime idB unaryUnit numItems :=
    ((computableInPolyTime_id idB).prodMk hhalf).comp hdelim1
  have hdBits : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1 q.2) := by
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
        simp [dBits, two_mul]
  have hsB : ComputableInPolyTime idB idB sBits := pbinSumLt hnum hdBits
  have hvalid : ComputableInPolyTime idB encodeBool validBits := by
    have h2le := ple (pconst 2) hnum
    have hall := hnum.forall_lt (pbinLe (pconst [true]) hdBits)
    have hev := (hsB.comp computableInPolyTime_list_headD).not
    exact ((h2le.and hall).and hev).of_eq fun _ ↦ rfl
  have hbB : ComputableInPolyTime idB idB bBits := hsB.comp computableInPolyTime_list_tail
  have hzB : ComputableInPolyTime idB idB zBits :=
    pbinProdLt hnum (pbinOfU (padd psnd (pconst 1)))
  have hrB : ComputableInPolyTime enc1 idB (fun q ↦ rBits q.1 q.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hm2 := (hp1.comp pfst).comp hnum
    have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
    have hk1 := padd (psnd (ea := enc1)) (pconst 1)
    exact pbinProdLt (pfst.comp hnum)
      (ComputableInPolyTime.ite (peq hk1 (psub hm2 hi2)) (pconst [true]) (pbinOfU hk1))
  have hqB : ComputableInPolyTime enc1 idB (fun q ↦ qBits q.1 q.2) :=
    pbinMul (pbinOfU (padd (pfst.comp hnum) (pconst 2))) hrB
  have hm3 := pbinOfU (padd hnum (pconst 3))
  have hgB : ComputableInPolyTime idB idB gBitsW :=
    pbinAdd (pbinMul (pbinMul (pbinMul hm3 hm3) hzB) hsB) (pconst [true])
  have hpow4 : ComputableInPolyTime unaryUnit idB pow4Bits :=
    pbinProdLt (computableInPolyTime_id unaryUnit) (pconst [false, false, true])
  have hmB : ComputableInPolyTime enc1 idB (fun q ↦ mBits q.1 q.2) :=
    pbinMul (psnd.comp hpow4) (pfst.comp hgB)
  have hhB : ComputableInPolyTime enc1 idB (fun q ↦ hBits q.1 q.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hm_sub : ComputableInPolyTime enc2 idB (fun r ↦ mBits r.1.1 r.2) :=
      ((hp1.comp pfst).prodMk psnd).comp hmB
    exact pbinAdd (pbinSumLt psnd hm_sub) (pbinMul (pfst.comp hzB) (pfst.comp hsB))
  have hhEB : ComputableInPolyTime idB idB hEnfBits :=
    pbinAdd (pbinSumLt hnum hmB) (pbinMul hzB hbB)
  have hc0Term : ComputableInPolyTime enc1 idB (fun q ↦ c0TermBits q.1 q.2) := by
    have hm1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ numItems q.1) :=
      (pfst (ea := idB) (eb := unaryUnit)).comp hnum
    have hi1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2m1i := pbinOfU (psub (padd (padd hm1 hm1) (pconst 1)) hi1)
    have hmi := pbinOfU (psub hm1 hi1)
    exact (pbinAdd (pbinAdd (pbinMul h2m1i hmB) (pbinMul hmi hmB))
      (pbinMul (pbinMul hmi (pbinAdd (pfst.comp hzB) hqB)) hdBits)).of_eq fun q ↦ by
        simp [c0TermBits, two_mul]
  have hm_top : ComputableInPolyTime idB idB (fun L ↦ mBits L (numItems L)) :=
    ((computableInPolyTime_id idB).prodMk hnum).comp hmB
  have hc0B : ComputableInPolyTime idB idB c0Bits :=
    pbinAdd (pbinSumLt hnum hc0Term) (pbinMul (pbinOfU (padd hnum (pconst 1))) hm_top)
  have hwLB : ComputableInPolyTime idB idB wLateBits :=
    pbinSumLt hnum (pbinOfU (psub (pfst.comp hnum) psnd))
  have hpPB : ComputableInPolyTime idB idB pPairBits := pbinAdd hc0B (pconst [true])
  have hcAB : ComputableInPolyTime idB idB cAllBBits := pbinAdd hc0B (pbinMul hwLB hpPB)
  have hkB : ComputableInPolyTime idB idB kBits := pbinSub hcAB (pbinMul hzB hbB)
  have hpEB : ComputableInPolyTime idB idB pEnfBits := pbinAdd hkB (pconst [true])
  let pEncNat : ∀ {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool},
      ComputableInPolyTime ea idB f →
      ComputableInPolyTime ea idB (fun x ↦ binEncodeNatRevTriplets (f x)) :=
    fun hf ↦ hf.comp computableInPolyTime_binEncodeNatRevTriplets
  let pJob : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa fb fh : α → List Bool},
      ComputableInPolyTime ea idB fa → ComputableInPolyTime ea idB fb →
      ComputableInPolyTime ea idB fh →
      ComputableInPolyTime ea idB (fun x ↦ jobRevTriplets (fa x) (fb x) (fh x)) :=
    fun ha hb hh ↦ pappend (pappend (pappend (pappend (pappend
      (pEncNat ha) (pconst (symToRevTriplet .fieldSep)))
      (pEncNat hb)) (pconst (symToRevTriplet .fieldSep)))
      (pEncNat hh)) (pconst (symToRevTriplet .jobSep))
  have hpairChunk : ComputableInPolyTime enc1 idB
      (fun q ↦ jobRevTriplets (binAdd (mBits q.1 q.2) (binMul (zBits q.1) (dBits q.1 q.2)))
          (binAdd (pPairBits q.1) (binMul (qBits q.1 q.2) (dBits q.1 q.2))) (hBits q.1 q.2) ++
        jobRevTriplets (mBits q.1 q.2) (pPairBits q.1) (hBits q.1 q.2)) :=
    pappend
      (pJob (pbinAdd hmB (pbinMul (pfst.comp hzB) hdBits))
        (pbinAdd (pfst.comp hpPB) (pbinMul hqB hdBits)) hhB)
      (pJob hmB (pfst.comp hpPB) hhB)
  have hactRev : ComputableInPolyTime idB idB activeRevTriplets :=
    (pappend (pappend (pappend (hnum.build_flatMap_bool hpairChunk)
      (pJob hm_top hpEB hhEB)) (pconst (symToRevTriplet .threshSep))) (pEncNat hkB)).of_eq
      fun _ ↦ rfl
  have hactSym : ComputableInPolyTime idB idSym
      (fun L ↦ revDecode (activeRevTriplets L).reverse) :=
    (hactRev.comp computableInPolyTime_list_reverse).comp computableInPolyTime_revDecode
  have hfull : ComputableInPolyTime idB idSym
      (fun L ↦ if validBits L then revDecode (activeRevTriplets L).reverse
        else encodeStepDetCompletion ⟨[(1, 0, 0)], 0⟩) :=
    ComputableInPolyTime.ite hvalid hactSym (pconst (encodeStepDetCompletion ⟨[(1, 0, 0)], 0⟩))
  exact hfull.reencode fun ds ↦ (eval_word_reduction ds).symm

end PolyTimeReduction

/-! ### Unconditional $\mathrm{NP}$-Completeness and Cook–Karp Collapse -/

/-- Polynomial-time many-one (Karp) reduction from `posPartitionLanguage` (`encodeBinaryNatList`)
to `stepDetCompletionLanguage` (`encodeStepDetCompletion`). -/
theorem polyTimeManyOneReducible_posPartition_stepDetCompletion :
    PolyTimeManyOneReducible encodeBinaryNatList encodeStepDetCompletion
      posPartitionLanguage stepDetCompletionLanguage := by
  exact polyTimeManyOneReducible_iff.mpr
    ⟨partitionToStepDetCompletion, computableInPolyTime_partitionToStepDetCompletion,
      fun ds ↦ (partitionToStepDetCompletion_mem_iff ds).symm⟩

/-- Composed polynomial-time many-one (Karp) reduction from canonical `threeSATLanguage`
(`encodeThreeSAT`) to `stepDetCompletionLanguage` (`encodeStepDetCompletion`). -/
theorem polyTimeManyOneReducible_threeSAT_stepDetCompletion :
    PolyTimeManyOneReducible encodeThreeSAT encodeStepDetCompletion
      threeSATLanguage stepDetCompletionLanguage := by
  exact polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_stepDetCompletion

/-- Single-machine step-deteriorating total completion time (`stepDetCompletionLanguage`) is
unconditionally $\mathrm{NP}$-hard under `encodeStepDetCompletion`. -/
theorem isNPHard_stepDetCompletionLanguage :
    IsNPHard encodeStepDetCompletion stepDetCompletionLanguage := by
  exact IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_stepDetCompletion

/-- Single-machine step-deteriorating total completion time (`stepDetCompletionLanguage`) is
unconditionally $\mathrm{NP}$-complete under `encodeStepDetCompletion`. -/
theorem isNPComplete_stepDetCompletionLanguage :
    IsNPComplete encodeStepDetCompletion stepDetCompletionLanguage := by
  exact IsNPComplete.of_threeSAT_reducible inNP_stepDetCompletionLanguage
    polyTimeManyOneReducible_threeSAT_stepDetCompletion

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse equivalence for step-deteriorating total
completion time: `stepDetCompletionLanguage` belongs to `InP encodeStepDetCompletion` if and only
if `InP encodeStepDetCompletion` and `InNP encodeStepDetCompletion` coincide on all decision
languages over `StepDetCompletionDecision`. -/
theorem inP_stepDetCompletionLanguage_iff_eq :
    InP encodeStepDetCompletion stepDetCompletionLanguage ↔
      {S : Set StepDetCompletionDecision | InP encodeStepDetCompletion S} =
        {S : Set StepDetCompletionDecision | InNP encodeStepDetCompletion S} := by
  exact isNPComplete_stepDetCompletionLanguage.inP_iff_eq

end Scheduling
