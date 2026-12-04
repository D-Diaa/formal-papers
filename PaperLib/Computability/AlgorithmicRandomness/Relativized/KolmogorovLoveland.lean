module

public import PaperLib.Computability.AlgorithmicRandomness.Relativized.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.VanLambalgen
public import Mathlib.Data.Rat.Denumerable

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Kolmogorov–Loveland Randomness and Inclusion in Computable Randomness

This module develops nonmonotonic (Kolmogorov–Loveland) betting strategies, Kolmogorov–Loveland
randomness ($\mathrm{KLR}^O$) and computable randomness ($\mathrm{CR}^O$) relative to an oracle
`O : ℕ → Bool`, realized capital and prefix-free cut conservation, and the inclusions
$\mathrm{MLR}^O \subseteq \mathrm{KLR}^O \subseteq \mathrm{CR}^O$:

- **Valid scan histories and non-contiguous cylinders**: `PaperLib.Computability.IsScanHistory`,
  `PaperLib.Computability.primrecPred_isScanHistory`, `PaperLib.Computability.scanCylinder`,
  `PaperLib.Computability.isOpen_scanCylinder`, `PaperLib.Computability.measurableSet_scanCylinder`,
  and
  `PaperLib.Computability.fairCoinMeasure_scanCylinder`.
- **Nonmonotonic KL strategies, $\mathrm{KLR}^O$, and $\mathrm{CR}^O$**:
  `PaperLib.Computability.IsKLBetStrategyIn`, `PaperLib.Computability.klPlay`,
  `PaperLib.Computability.SucceedsKL`,
  `PaperLib.Computability.IsKLRandomIn`, `PaperLib.Computability.IsKLRandom`,
  `PaperLib.Computability.IsRationalMartingale`,
  `PaperLib.Computability.IsComputableRandomIn`, `PaperLib.Computability.IsComputableRandom`, and
  `PaperLib.Computability.IsKLRandomIn.isComputableRandomIn` ($\mathrm{KLR}^O \subseteq
  \mathrm{CR}^O$).
- **Realized capital, cut conservation, and $\mathrm{MLR}^O \subseteq \mathrm{KLR}^O$**:
  `PaperLib.Computability.realizedCapital`, `PaperLib.Computability.mem_klPlay_iff`,
  `PaperLib.Computability.sum_two_inv_pow_mul_le_of_isPrefixFree`,
  `PaperLib.Computability.IsMartinLofRandomIn.isKLRandomIn`,
  `PaperLib.Computability.IsMartinLofRandom.isKLRandom`,
  and `PaperLib.Computability.not_isKLRandomIn_of_computableIn`.
-/

public section

open _root_.Computability

namespace PaperLib.Computability

open scoped ENNReal

section ScanHistoriesAndCylinders

/-- A finite scan history `h : List (ℕ × Bool)` is valid if its scanned coordinates
`h.map Prod.fst` are pairwise distinct (`List.Nodup`). -/
@[expose] def IsScanHistory (h : List (ℕ × Bool)) : Prop :=
  (h.map Prod.fst).Nodup

/-- Definitional unfolding of `PaperLib.Computability.IsScanHistory`. -/
lemma isScanHistory_def (h : List (ℕ × Bool)) :
    IsScanHistory h = (h.map Prod.fst).Nodup := rfl

/-- Logical characterization of `PaperLib.Computability.IsScanHistory`. -/
@[simp, grind =] lemma isScanHistory_iff {h : List (ℕ × Bool)} :
    IsScanHistory h ↔ (h.map Prod.fst).Nodup := Iff.rfl

/-- The empty scan history is valid. -/
lemma isScanHistory_nil : IsScanHistory [] := by
  simp

/-- Appending `(n, b)` to a valid scan history `h` preserves validity whenever `n` has not yet
been scanned in `h`. -/
lemma isScanHistory_concat {h : List (ℕ × Bool)} {n : ℕ} {b : Bool}
    (hh : IsScanHistory h) (hn : n ∉ h.map Prod.fst) :
    IsScanHistory (h ++ [(n, b)]) := by
  rw [isScanHistory_iff, List.map_append, List.map_singleton]
  exact List.nodup_append.mpr ⟨hh, List.nodup_singleton n, fun x hx y hy ↦ by
    rw [List.mem_singleton] at hy; subst hy; exact fun hEq ↦ hn (hEq ▸ hx)⟩

/-- Every prefix of a valid scan history is valid. -/
lemma IsScanHistory.of_prefix {h₁ h₂ : List (ℕ × Bool)} (hpre : h₁ <+: h₂)
    (hh : IsScanHistory h₂) : IsScanHistory h₁ :=
  (hpre.map Prod.fst).sublist.nodup hh

/-- Every initial segment `h.take k` of a valid scan history `h` is valid. -/
lemma IsScanHistory.take {h : List (ℕ × Bool)} (hh : IsScanHistory h) (k : ℕ) :
    IsScanHistory (h.take k) :=
  hh.of_prefix (List.take_prefix k h)

private def nodupNatBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && nodupNatBool xs

private lemma nodupNatBool_eq_true_iff (l : List ℕ) : nodupNatBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNatBool]
  | cons x xs ih =>
    simp only [nodupNatBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.nodup_cons, ih]

private lemma primrec_nodupNatBool : Primrec nodupNatBool := by
  have hex : PrimrecRel (fun (a : ℕ) (l : List ℕ) ↦ ∃ x ∈ l, x = a) :=
    (PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.snd Primrec.fst
  have hcontains : Primrec (fun p : ℕ × List ℕ ↦ decide (p.1 ∈ p.2)) :=
    Primrec.of_eq hex.decide fun ⟨a, l⟩ ↦ by simp
  have hstep : Primrec₂ (fun (_ : List ℕ) (q : ℕ × List ℕ × Bool) ↦
      !(decide (q.1 ∈ q.2.1)) && q.2.2) :=
    Primrec₂.mk <| Primrec.and.comp
      (Primrec.not.comp (hcontains.comp
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const true) hstep).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [id] at ih
    exact congr_arg (!decide (x ∈ xs) && ·) ih

/-- Checking whether a scan history `h : List (ℕ × Bool)` has duplicate-free scanned coordinates is
primitive recursive (`PrimrecPred`). -/
theorem primrecPred_isScanHistory : PrimrecPred IsScanHistory := by
  have hmap : Primrec (fun h : List (ℕ × Bool) ↦ h.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  refine ⟨fun h ↦ decidable_of_iff (nodupNatBool (h.map Prod.fst) = true)
      (nodupNatBool_eq_true_iff (h.map Prod.fst)),
    (primrec_nodupNatBool.comp hmap).of_eq fun h ↦ ?_⟩
  exact Bool.decide_eq_true.symm

/-- Non-contiguous cylinder set `{X : ℕ → Bool | ∀ p ∈ h, X p.1 = p.2}` determined by a finite
scan history `h : List (ℕ × Bool)`. -/
@[expose] def scanCylinder (h : List (ℕ × Bool)) : Set (ℕ → Bool) :=
  {X : ℕ → Bool | ∀ p ∈ h, X p.1 = p.2}

/-- Definitional unfolding of `PaperLib.Computability.scanCylinder`. -/
lemma scanCylinder_def (h : List (ℕ × Bool)) :
    scanCylinder h = {X : ℕ → Bool | ∀ p ∈ h, X p.1 = p.2} := rfl

/-- Membership characterization for `PaperLib.Computability.scanCylinder`. -/
@[grind =] lemma mem_scanCylinder_iff {h : List (ℕ × Bool)} {X : ℕ → Bool} :
    X ∈ scanCylinder h ↔ ∀ p ∈ h, X p.1 = p.2 := Iff.rfl

/-- The cylinder of the empty scan history is `Set.univ`. -/
@[simp] lemma scanCylinder_nil : scanCylinder [] = Set.univ := by
  ext X; simp [mem_scanCylinder_iff]

/-- Appending `(n, b)` to `h` intersects `scanCylinder h` with `{X | X n = b}`. -/
lemma scanCylinder_append_singleton (h : List (ℕ × Bool)) (n : ℕ) (b : Bool) :
    scanCylinder (h ++ [(n, b)]) = scanCylinder h ∩ {X : ℕ → Bool | X n = b} := by
  ext X
  simp only [mem_scanCylinder_iff, List.mem_append, List.mem_singleton, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun H ↦ ⟨fun p hp ↦ H p (Or.inl hp), H (n, b) (Or.inr rfl)⟩,
    fun ⟨H1, H2⟩ p hp ↦ Or.elim hp (fun h1 ↦ H1 p h1) (fun h2 ↦ h2 ▸ H2)⟩

/-- Prefix monotonicity of `PaperLib.Computability.scanCylinder`: `h₁ <+: h₂` implies
`scanCylinder h₂ ⊆ scanCylinder h₁`. -/
lemma List.IsPrefix.scanCylinder_subset {h₁ h₂ : List (ℕ × Bool)} (hpre : h₁ <+: h₂) :
    scanCylinder h₂ ⊆ scanCylinder h₁ := fun _ hX p hp ↦ hX p (hpre.subset hp)

/-- Decomposition of `scanCylinder h` as a finite union of prefix word cylinders over
`constrainedWords h`. -/
theorem scanCylinder_eq_biUnion_constrainedWords (h : List (ℕ × Bool)) :
    scanCylinder h = ⋃ τ ∈ constrainedWords h, PiNat.wordCylinder τ :=
  (biUnion_constrainedWords_wordCylinder h).symm

/-- Every `scanCylinder h` is open in Cantor space `ℕ → Bool`. -/
theorem isOpen_scanCylinder (h : List (ℕ × Bool)) : IsOpen (scanCylinder h) :=
  (scanCylinder_eq_biUnion_constrainedWords h) ▸
    isOpen_iUnion fun τ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder τ

/-- Every `scanCylinder h` is Borel measurable in Cantor space `ℕ → Bool`. -/
theorem measurableSet_scanCylinder (h : List (ℕ × Bool)) : MeasurableSet (scanCylinder h) :=
  (isOpen_scanCylinder h).measurableSet

/-- For every valid scan history `h`, `scanCylinder h` has fair-coin measure `2⁻¹ ^ h.length`. -/
theorem fairCoinMeasure_scanCylinder {h : List (ℕ × Bool)} (hh : IsScanHistory h) :
    fairCoinMeasure (scanCylinder h) = (2 : ℝ≥0∞)⁻¹ ^ h.length := by
  rw [scanCylinder_eq_biUnion_constrainedWords]
  exact fairCoinMeasure_biUnion_constrainedWords (isScanHistory_iff.mp hh)

/-- Non-vacuity witness: there exists a valid scan history. -/
theorem exists_isScanHistory : ∃ h : List (ℕ × Bool), IsScanHistory h :=
  ⟨[], isScanHistory_nil⟩

/-- Separation witness: there exists an invalid scan history. -/
theorem exists_not_isScanHistory : ∃ h : List (ℕ × Bool), ¬ IsScanHistory h :=
  ⟨[(0, true), (0, false)], by simp⟩

end ScanHistoriesAndCylinders

section KLStrategiesAndRandomness

/-- A partial function `B : List (ℕ × Bool) →. (ℕ × ℚ)` is an `O`-Kolmogorov–Loveland betting
strategy if it is `RecursiveIn {seqOracle O}` and whenever `h` is a valid scan history and
`(n, q) ∈ B h`, `n` has not yet been scanned in `h` and `0 ≤ q ≤ 1`. -/
@[expose] def IsKLBetStrategyIn (O : ℕ → Bool) (B : List (ℕ × Bool) →. (ℕ × ℚ)) : Prop :=
  RecursiveIn {seqOracle O} B ∧
    ∀ h n q, IsScanHistory h → (n, q) ∈ B h → n ∉ h.map Prod.fst ∧ 0 ≤ q ∧ q ≤ 1

/-- Definitional unfolding of `PaperLib.Computability.IsKLBetStrategyIn`. -/
lemma isKLBetStrategyIn_def (O : ℕ → Bool) (B : List (ℕ × Bool) →. (ℕ × ℚ)) :
    IsKLBetStrategyIn O B = (RecursiveIn {seqOracle O} B ∧
      ∀ h n q, IsScanHistory h → (n, q) ∈ B h → n ∉ h.map Prod.fst ∧ 0 ≤ q ∧ q ≤ 1) := rfl

/-- Logical characterization of `PaperLib.Computability.IsKLBetStrategyIn`. -/
@[grind =] lemma isKLBetStrategyIn_iff {O : ℕ → Bool} {B : List (ℕ × Bool) →. (ℕ × ℚ)} :
    IsKLBetStrategyIn O B ↔ RecursiveIn {seqOracle O} B ∧
      ∀ h n q, IsScanHistory h → (n, q) ∈ B h → n ∉ h.map Prod.fst ∧ 0 ≤ q ∧ q ≤ 1 := Iff.rfl

/-- Underlying oracle-recursiveness of an `O`-KL betting strategy. -/
lemma IsKLBetStrategyIn.recursiveIn {O : ℕ → Bool} {B : List (ℕ × Bool) →. (ℕ × ℚ)}
    (hB : IsKLBetStrategyIn O B) : RecursiveIn {seqOracle O} B := hB.1

/-- Monotonicity of `IsKLBetStrategyIn` under Turing reducibility of oracles. -/
theorem IsKLBetStrategyIn.of_turingReducible {O₁ O₂ : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hred : seqOracle O₁ ≤ᵀ seqOracle O₂)
    (hB : IsKLBetStrategyIn O₁ B) : IsKLBetStrategyIn O₂ B :=
  ⟨hB.1.subst (by simpa using hred), hB.2⟩

private def klStepFactor (b : Bool) (q : ℚ) : ℚ :=
  if b then 2 * (1 - q) else 2 * q

private lemma klStepFactor_nonneg (b : Bool) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ klStepFactor b q := by
  cases b <;> simp only [klStepFactor, Bool.false_eq_true, ↓reduceIte] <;> linarith

private lemma klStepFactor_false_add_true (q : ℚ) :
    klStepFactor false q + klStepFactor true q = 2 := by
  simp only [klStepFactor, Bool.false_eq_true, ↓reduceIte]; ring

/-- Partial play of a nonmonotonic betting strategy `B` on `X : ℕ → Bool`, starting at `([], 1)`
and at step `k + 1` querying `B h` for `(n, q)` and updating to
`(h ++ [(n, X n)], c * (if X n then 2 * (1 - q) else 2 * q))`. -/
@[expose] def klPlay (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) (k : ℕ) :
    Part (List (ℕ × Bool) × ℚ) :=
  Nat.rec (Part.some ([], 1)) (fun _ ih ↦
    ih.bind fun hc ↦ (B hc.1).map fun nq ↦
      (hc.1 ++ [(nq.1, X nq.1)],
        hc.2 * (if X nq.1 then 2 * (1 - nq.2) else 2 * nq.2))) k

/-- Definitional unfolding of `PaperLib.Computability.klPlay`. -/
lemma klPlay_def (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) :
    klPlay B X = Nat.rec (Part.some ([], 1)) (fun _ ih ↦
      ih.bind fun hc ↦ (B hc.1).map fun nq ↦
        (hc.1 ++ [(nq.1, X nq.1)],
          hc.2 * (if X nq.1 then 2 * (1 - nq.2) else 2 * nq.2))) := rfl

/-- At step `0`, `klPlay B X 0` equals `Part.some ([], 1)`. -/
@[simp] lemma klPlay_zero (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) :
    klPlay B X 0 = Part.some ([], 1) := rfl

/-- Recursive step equation for `klPlay B X (k + 1)`. -/
lemma klPlay_succ (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) (k : ℕ) :
    klPlay B X (k + 1) = (klPlay B X k).bind fun hc ↦ (B hc.1).map fun nq ↦
      (hc.1 ++ [(nq.1, X nq.1)],
        hc.2 * (if X nq.1 then 2 * (1 - nq.2) else 2 * nq.2)) := rfl

private lemma mem_klPlay_succ_iff {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} {k : ℕ}
    {h' : List (ℕ × Bool)} {c' : ℚ} :
    (h', c') ∈ klPlay B X (k + 1) ↔
      ∃ h c n q, (h, c) ∈ klPlay B X k ∧ (n, q) ∈ B h ∧
        h' = h ++ [(n, X n)] ∧ c' = c * klStepFactor (X n) q := by
  rw [klPlay_succ, Part.mem_bind_iff]
  simp only [Part.mem_map_iff, Prod.exists, Prod.mk.injEq, klStepFactor]
  exact ⟨fun ⟨h, c, hhc, n, q, hnq, hh', hc'⟩ ↦ ⟨h, c, n, q, hhc, hnq, hh'.symm, hc'.symm⟩,
    fun ⟨h, c, n, q, hhc, hnq, hh', hc'⟩ ↦ ⟨h, c, hhc, n, q, hnq, hh'.symm, hc'.symm⟩⟩

/-- Every scan history reached during `klPlay B X k` for an `O`-KL strategy `B` is valid. -/
theorem isScanHistory_of_mem_klPlay {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    {X : ℕ → Bool} {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ}
    (hk : (h, c) ∈ klPlay B X k) : IsScanHistory h := by
  induction k generalizing h c with
  | zero =>
    rw [klPlay_zero, Part.mem_some_iff, Prod.mk.injEq] at hk
    exact hk.1 ▸ isScanHistory_nil
  | succ k ih =>
    obtain ⟨h₀, c₀, n, q, hk₀, hnq, rfl, _⟩ := mem_klPlay_succ_iff.mp hk
    have hh₀ := ih hk₀
    exact isScanHistory_concat hh₀ (hB.2 h₀ n q hh₀ hnq).1

/-- Every capital value reached during `klPlay B X k` for an `O`-KL strategy `B` is nonnegative. -/
theorem nonneg_of_mem_klPlay {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    {X : ℕ → Bool} {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ}
    (hk : (h, c) ∈ klPlay B X k) : 0 ≤ c := by
  induction k generalizing h c with
  | zero =>
    rw [klPlay_zero, Part.mem_some_iff, Prod.mk.injEq] at hk
    linarith [hk.2]
  | succ k ih =>
    obtain ⟨h₀, c₀, n, q, hk₀, hnq, _, rfl⟩ := mem_klPlay_succ_iff.mp hk
    have hq := (hB.2 h₀ n q (isScanHistory_of_mem_klPlay hB hk₀) hnq).2
    exact mul_nonneg (ih hk₀) (klStepFactor_nonneg (X n) hq.1 hq.2)

/-- A nonmonotonic strategy `B` succeeds on `X : ℕ → Bool` if for every rational threshold
`M : ℚ`, there exists a play step `k` reaching `(h, c) ∈ klPlay B X k` with `M < c`. -/
@[expose] def SucceedsKL (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) : Prop :=
  ∀ M : ℚ, ∃ (k : ℕ) (h : List (ℕ × Bool)) (c : ℚ), (h, c) ∈ klPlay B X k ∧ M < c

/-- Definitional unfolding of `PaperLib.Computability.SucceedsKL`. -/
lemma succeedsKL_def (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) :
    SucceedsKL B X = (∀ M : ℚ, ∃ (k : ℕ) (h : List (ℕ × Bool)) (c : ℚ),
      (h, c) ∈ klPlay B X k ∧ M < c) := rfl

/-- Logical characterization of `PaperLib.Computability.SucceedsKL`. -/
@[grind =] lemma succeedsKL_iff {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} :
    SucceedsKL B X ↔ ∀ M : ℚ, ∃ (k : ℕ) (h : List (ℕ × Bool)) (c : ℚ),
      (h, c) ∈ klPlay B X k ∧ M < c := Iff.rfl

private lemma dom_klPlay_of_le {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hdom : (klPlay B X k₂).Dom) : (klPlay B X k₁).Dom := by
  induction k₂ generalizing k₁ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    exact hdom
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hdom
    · obtain ⟨⟨h, c⟩, hm⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨h₀, c₀, _, _, hk₀, _, _, _⟩ := mem_klPlay_succ_iff.mp hm
      exact ih (Nat.le_of_lt_succ hlt) (Part.dom_iff_mem.mpr ⟨(h₀, c₀), hk₀⟩)

private lemma forall_dom_of_succeedsKL {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool}
    (hS : SucceedsKL B X) : ∀ k : ℕ, (klPlay B X k).Dom := by
  classical
  intro k
  by_contra hnot
  let bound : ℕ → ℚ := fun j ↦
    if hj : (klPlay B X j).Dom then max ((klPlay B X j).get hj).2 0 else 0
  let M : ℚ := (Finset.range k).sum bound
  obtain ⟨k', h, c, hk', hlt⟩ := hS M
  have hk'lt : k' < k := by
    by_contra! hge
    exact hnot (dom_klPlay_of_le hge (Part.dom_iff_mem.mpr ⟨(h, c), hk'⟩))
  have hdomk' : (klPlay B X k').Dom := Part.dom_iff_mem.mpr ⟨(h, c), hk'⟩
  have hget : ((klPlay B X k').get hdomk').2 = c :=
    congr_arg Prod.snd (Part.mem_unique (Part.get_mem hdomk') hk')
  have hboundk' : bound k' = max c 0 := by
    dsimp only [bound]
    split_ifs
    exact hget ▸ rfl
  have hcle : c ≤ M := by
    calc c ≤ bound k' := hboundk' ▸ le_max_left c 0
      _ ≤ M := Finset.single_le_sum (fun j _ ↦ by
          dsimp only [bound]
          split_ifs
          · exact le_max_right _ 0
          · exact le_rfl) (Finset.mem_range.mpr hk'lt)
  linarith

/-- Equivalence characterizing `SucceedsKL B X` via totality of `klPlay B X` across all steps
`k : ℕ` together with unboundedness of the capital coordinate `((klPlay B X k).get hk).2`. -/
theorem succeedsKL_iff_forall_dom {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} :
    SucceedsKL B X ↔
      (∀ k : ℕ, (klPlay B X k).Dom) ∧
        ∀ M : ℚ, ∃ k : ℕ, ∃ hk : (klPlay B X k).Dom, M < ((klPlay B X k).get hk).2 := by
  refine ⟨fun hS ↦ ⟨forall_dom_of_succeedsKL hS, fun M ↦ ?_⟩, fun ⟨_, hM⟩ M ↦ ?_⟩
  · obtain ⟨k, h, c, hk, hlt⟩ := hS M
    have hdom : (klPlay B X k).Dom := Part.dom_iff_mem.mpr ⟨(h, c), hk⟩
    have hget : ((klPlay B X k).get hdom).2 = c :=
      congr_arg Prod.snd (Part.mem_unique (Part.get_mem hdom) hk)
    exact ⟨k, hdom, hget ▸ hlt⟩
  · obtain ⟨k, hk, hlt⟩ := hM M
    exact ⟨k, ((klPlay B X k).get hk).1, ((klPlay B X k).get hk).2, Part.get_mem hk, hlt⟩

private lemma exists_two_pow_gt_rat (M : ℚ) : ∃ m : ℕ, M < (2 : ℚ) ^ m := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩

private lemma succeedsKL_iff_exists_two_pow {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} :
    SucceedsKL B X ↔
      ∀ m : ℕ, ∃ (k : ℕ) (h : List (ℕ × Bool)) (c : ℚ),
        (h, c) ∈ klPlay B X k ∧ (2 : ℚ) ^ m < c := by
  refine ⟨fun hS m ↦ hS ((2 : ℚ) ^ m), fun h2 M ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_two_pow_gt_rat M
  obtain ⟨k, h, c, hk, hlt⟩ := h2 m
  exact ⟨k, h, c, hk, hm.trans hlt⟩

/-- A sequence `X : ℕ → Bool` is Kolmogorov–Loveland random relative to `O : ℕ → Bool`
($X \in \mathrm{KLR}^O$) if no `O`-KL betting strategy succeeds on `X`. -/
@[expose] def IsKLRandomIn (O X : ℕ → Bool) : Prop :=
  ¬ ∃ B : List (ℕ × Bool) →. (ℕ × ℚ), IsKLBetStrategyIn O B ∧ SucceedsKL B X

/-- Definitional unfolding of `PaperLib.Computability.IsKLRandomIn`. -/
lemma isKLRandomIn_def (O X : ℕ → Bool) :
    IsKLRandomIn O X =
      (¬ ∃ B : List (ℕ × Bool) →. (ℕ × ℚ), IsKLBetStrategyIn O B ∧ SucceedsKL B X) := rfl

/-- Logical characterization of `PaperLib.Computability.IsKLRandomIn`. -/
@[grind =] lemma isKLRandomIn_iff {O X : ℕ → Bool} :
    IsKLRandomIn O X ↔
      ¬ ∃ B : List (ℕ × Bool) →. (ℕ × ℚ), IsKLBetStrategyIn O B ∧ SucceedsKL B X := Iff.rfl

/-- Antitonicity of `PaperLib.Computability.IsKLRandomIn` under Turing reducibility of oracles. -/
theorem IsKLRandomIn.of_turingReducible {O₁ O₂ X : ℕ → Bool}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hX : IsKLRandomIn O₂ X) :
    IsKLRandomIn O₁ X :=
  fun ⟨B, hB, hS⟩ ↦ hX ⟨B, hB.of_turingReducible hred, hS⟩

/-- Unrelativized Kolmogorov–Loveland randomness ($X \in \mathrm{KLR}$), defined as
`IsKLRandomIn (fun _ ↦ false) X`. -/
@[expose] def IsKLRandom (X : ℕ → Bool) : Prop := IsKLRandomIn (fun _ ↦ false) X

/-- Definitional unfolding of `PaperLib.Computability.IsKLRandom`. -/
lemma isKLRandom_def (X : ℕ → Bool) :
    IsKLRandom X = IsKLRandomIn (fun _ ↦ false) X := rfl

/-- Logical characterization of `PaperLib.Computability.IsKLRandom`. -/
@[simp, grind =] lemma isKLRandom_iff {X : ℕ → Bool} :
    IsKLRandom X ↔ IsKLRandomIn (fun _ ↦ false) X := Iff.rfl

/-- Equivalence between `IsKLRandomIn (fun _ ↦ false) X` and `IsKLRandom X`. -/
theorem isKLRandomIn_const_false_iff {X : ℕ → Bool} :
    IsKLRandomIn (fun _ ↦ false) X ↔ IsKLRandom X := Iff.rfl

/-- Relativized KL randomness implies unrelativized KL randomness. -/
theorem IsKLRandomIn.isKLRandom {O X : ℕ → Bool} (hX : IsKLRandomIn O X) : IsKLRandom X :=
  hX.of_turingReducible (by rw [seqOracle_const_false]; exact Set.empty_turingReducible _)

/-- A nonnegative rational-valued function `d : List Bool → ℚ` on binary strings is a *rational
tree martingale* if `d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ` for every `σ`. -/
@[expose] def IsRationalMartingale (d : List Bool → ℚ) : Prop :=
  (∀ σ : List Bool, 0 ≤ d σ) ∧ ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ

/-- Definitional unfolding of `PaperLib.Computability.IsRationalMartingale`. -/
lemma isRationalMartingale_def (d : List Bool → ℚ) :
    IsRationalMartingale d = ((∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ) := rfl

/-- Logical characterization of `PaperLib.Computability.IsRationalMartingale`. -/
@[grind =] lemma isRationalMartingale_iff {d : List Bool → ℚ} :
    IsRationalMartingale d ↔ (∀ σ : List Bool, 0 ≤ d σ) ∧
      ∀ σ : List Bool, d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ := Iff.rfl

/-- Nonnegativity of a rational tree martingale. -/
lemma IsRationalMartingale.nonneg {d : List Bool → ℚ} (hd : IsRationalMartingale d)
    (σ : List Bool) : 0 ≤ d σ := hd.1 σ

/-- Averaging identity of a rational tree martingale. -/
lemma IsRationalMartingale.step_eq {d : List Bool → ℚ} (hd : IsRationalMartingale d)
    (σ : List Bool) : d (σ ++ [false]) + d (σ ++ [true]) = 2 * d σ := hd.2 σ

/-- Scaling a rational tree martingale by a nonnegative rational preserves
`IsRationalMartingale`. -/
lemma IsRationalMartingale.smul_of_nonneg {d : List Bool → ℚ} (hd : IsRationalMartingale d)
    {c : ℚ} (hc : 0 ≤ c) : IsRationalMartingale (fun σ ↦ c * d σ) :=
  ⟨fun σ ↦ mul_nonneg hc (hd.nonneg σ), fun σ ↦ by
    have h := hd.step_eq σ; linear_combination c * h⟩

/-- If a rational tree martingale vanishes at `σ`, it vanishes at both children `σ ++ [b]`. -/
lemma IsRationalMartingale.zero_of_zero {d : List Bool → ℚ} (hd : IsRationalMartingale d)
    {σ : List Bool} (hσ : d σ = 0) (b : Bool) : d (σ ++ [b]) = 0 := by
  have hsum := hd.step_eq σ; rw [hσ, mul_zero] at hsum
  cases b <;> linarith [hd.nonneg (σ ++ [false]), hd.nonneg (σ ++ [true])]

/-- A sequence `X : ℕ → Bool` is computably random relative to `O : ℕ → Bool`
($X \in \mathrm{CR}^O$) if no total `O`-computable rational tree martingale succeeds on `X`. -/
@[expose] def IsComputableRandomIn (O X : ℕ → Bool) : Prop :=
  ¬ ∃ d : List Bool → ℚ, ComputableIn {seqOracle O} d ∧ IsRationalMartingale d ∧
    ∀ M : ℚ, ∃ n : ℕ, M < d (prefixWord X n)

/-- Definitional unfolding of `PaperLib.Computability.IsComputableRandomIn`. -/
lemma isComputableRandomIn_def (O X : ℕ → Bool) :
    IsComputableRandomIn O X =
      (¬ ∃ d : List Bool → ℚ, ComputableIn {seqOracle O} d ∧ IsRationalMartingale d ∧
        ∀ M : ℚ, ∃ n : ℕ, M < d (prefixWord X n)) := rfl

/-- Logical characterization of `PaperLib.Computability.IsComputableRandomIn`. -/
@[grind =] lemma isComputableRandomIn_iff {O X : ℕ → Bool} :
    IsComputableRandomIn O X ↔
      ¬ ∃ d : List Bool → ℚ, ComputableIn {seqOracle O} d ∧ IsRationalMartingale d ∧
        ∀ M : ℚ, ∃ n : ℕ, M < d (prefixWord X n) := Iff.rfl

/-- Antitonicity of `PaperLib.Computability.IsComputableRandomIn` under Turing reducibility of
oracles. -/
theorem IsComputableRandomIn.of_turingReducible {O₁ O₂ X : ℕ → Bool}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hX : IsComputableRandomIn O₂ X) :
    IsComputableRandomIn O₁ X :=
  fun ⟨d, hd, hmart, hS⟩ ↦ hX ⟨d, hd.subst (by simpa using hred), hmart, hS⟩

/-- Unrelativized computable randomness ($X \in \mathrm{CR}$), defined as
`IsComputableRandomIn (fun _ ↦ false) X`. -/
@[expose] def IsComputableRandom (X : ℕ → Bool) : Prop := IsComputableRandomIn (fun _ ↦ false) X

/-- Definitional unfolding of `PaperLib.Computability.IsComputableRandom`. -/
lemma isComputableRandom_def (X : ℕ → Bool) :
    IsComputableRandom X = IsComputableRandomIn (fun _ ↦ false) X := rfl

/-- Logical characterization of `PaperLib.Computability.IsComputableRandom`. -/
@[simp, grind =] lemma isComputableRandom_iff {X : ℕ → Bool} :
    IsComputableRandom X ↔ IsComputableRandomIn (fun _ ↦ false) X := Iff.rfl

/-- Equivalence between `IsComputableRandomIn (fun _ ↦ false) X` and `IsComputableRandom X`. -/
theorem isComputableRandomIn_const_false_iff {X : ℕ → Bool} :
    IsComputableRandomIn (fun _ ↦ false) X ↔ IsComputableRandom X := Iff.rfl

/-- Relativized computable randomness implies unrelativized computable randomness. -/
theorem IsComputableRandomIn.isComputableRandom {O X : ℕ → Bool}
    (hX : IsComputableRandomIn O X) : IsComputableRandom X :=
  hX.of_turingReducible (by rw [seqOracle_const_false]; exact Set.empty_turingReducible _)

private lemma computableIn_cond {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {c : α → Bool} {f g : α → β}
    (hc : ComputableIn O c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a ↦ if c a then f a else g a) :=
  ((Computable.cond Computable.snd (Computable.fst.comp Computable.fst)
    (Computable.snd.comp Computable.fst)).computableIn.comp ((hf.pair hg).pair hc)).of_eq
    fun a ↦ by dsimp only; cases c a <;> rfl

private lemma computable_klNextIndex :
    Computable (fun h : List (ℕ × Bool) ↦
      if h.map Prod.fst = List.range h.length then h.length else constraintBound h) := by
  have hmapFst : Computable (fun h : List (ℕ × Bool) ↦ h.map Prod.fst) :=
    (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp
  have hisRange : Computable (fun h : List (ℕ × Bool) ↦
      decide (h.map Prod.fst = List.range h.length)) :=
    ((PrimrecRel.decide Primrec.eq).to_comp.comp
      hmapFst (Primrec.list_range.comp Primrec.list_length).to_comp).of_eq fun _ ↦ rfl
  exact (Computable.cond hisRange Primrec.list_length.to_comp
    primrec_constraintBound.to_comp).of_eq fun h ↦ by
    by_cases hEq : h.map Prod.fst = List.range h.length <;> simp [hEq]

private lemma klNextIndex_not_mem (h : List (ℕ × Bool)) :
    (if h.map Prod.fst = List.range h.length then h.length else constraintBound h) ∉
      h.map Prod.fst := by
  split_ifs with hEq
  · rw [hEq, List.mem_range]; exact lt_irrefl _
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, hpEq⟩
    exact absurd (hpEq ▸ le_constraintBound_of_mem hp) (Nat.not_succ_le_self _)

/-- Every `O`-Kolmogorov–Loveland random sequence is `O`-computably random
($\mathrm{KLR}^O \subseteq \mathrm{CR}^O$). -/
theorem IsKLRandomIn.isComputableRandomIn {O X : ℕ → Bool} (hX : IsKLRandomIn O X) :
    IsComputableRandomIn O X := by
  rintro ⟨d, hd, hmart, hS⟩
  have hd0 : 0 < d [] := by
    by_contra! hle
    have hzero : ∀ σ : List Bool, d σ = 0 := fun σ ↦ by
      induction σ using List.reverseRecOn with
      | nil => exact le_antisymm hle (hmart.nonneg [])
      | append_singleton σ b ih => exact hmart.zero_of_zero ih b
    obtain ⟨n, hn⟩ := hS 0
    rw [hzero] at hn; exact lt_irrefl 0 hn
  let d₁ : List Bool → ℚ := fun σ ↦ (d [])⁻¹ * d σ
  have hd₁Comp : ComputableIn {seqOracle O} d₁ :=
    (computable_rat_mul.computableIn.comp ((ComputableIn.const (d [])⁻¹).pair hd)).of_eq fun _ ↦ rfl
  have hd₁Mart : IsRationalMartingale d₁ := hmart.smul_of_nonneg (inv_nonneg.mpr hd0.le)
  have hd₁Nil : d₁ [] = 1 := inv_mul_cancel₀ hd0.ne'
  let stratFun : List (ℕ × Bool) → ℕ × ℚ := fun h ↦
    let n := if h.map Prod.fst = List.range h.length then h.length else constraintBound h
    let σ := h.map Prod.snd
    let q := if d₁ σ = 0 then (1 / 2 : ℚ) else d₁ (σ ++ [false]) / (2 * d₁ σ)
    (n, q)
  have hstratComp : ComputableIn {seqOracle O} stratFun := by
    have hmapSnd : Computable (fun h : List (ℕ × Bool) ↦ h.map Prod.snd) :=
      (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp
    have hdσ : ComputableIn {seqOracle O} (fun h : List (ℕ × Bool) ↦ d₁ (h.map Prod.snd)) :=
      hd₁Comp.comp hmapSnd.computableIn
    have hdσf : ComputableIn {seqOracle O}
        (fun h : List (ℕ × Bool) ↦ d₁ (h.map Prod.snd ++ [false])) :=
      hd₁Comp.comp ((Primrec.list_concat.to_comp.comp hmapSnd
        (Computable.const false)).computableIn)
    have hisZero : ComputableIn {seqOracle O}
        (fun h : List (ℕ × Bool) ↦ decide (d₁ (h.map Prod.snd) = 0)) :=
      ((PrimrecRel.decide Primrec.eq).to_comp.computableIn.comp
        ((computable_rat_num.computableIn.comp hdσ).pair
          (ComputableIn.const (0 : ℤ)))).of_eq fun h ↦ by
        simp [Rat.num_eq_zero]
    have hratio : ComputableIn {seqOracle O} (fun h : List (ℕ × Bool) ↦
        d₁ (h.map Prod.snd ++ [false]) / (2 * d₁ (h.map Prod.snd))) :=
      (computable_rat_div.computableIn.comp
        (hdσf.pair (computable_rat_mul.computableIn.comp
          ((ComputableIn.const (2 : ℚ)).pair hdσ)))).of_eq fun _ ↦ rfl
    have hqComp : ComputableIn {seqOracle O} (fun h : List (ℕ × Bool) ↦
        if d₁ (h.map Prod.snd) = 0 then (1 / 2 : ℚ)
        else d₁ (h.map Prod.snd ++ [false]) / (2 * d₁ (h.map Prod.snd))) :=
      (computableIn_cond hisZero (ComputableIn.const (1 / 2 : ℚ)) hratio).of_eq fun _ ↦ by
        simp
    exact (computable_klNextIndex.computableIn.pair hqComp).of_eq fun _ ↦ rfl
  let B : List (ℕ × Bool) →. (ℕ × ℚ) := fun h ↦ Part.some (stratFun h)
  have hB : IsKLBetStrategyIn O B := by
    refine ⟨hstratComp.of_eq fun _ ↦ rfl, fun h n q _ hnq ↦ ?_⟩
    rw [Part.mem_some_iff] at hnq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnq.symm
    refine ⟨klNextIndex_not_mem h, ?_⟩
    split_ifs with hz
    · norm_num
    · have hpos : 0 < d₁ (h.map Prod.snd) :=
        lt_of_le_of_ne (hd₁Mart.nonneg _) (Ne.symm hz)
      have hfalse : 0 ≤ d₁ (h.map Prod.snd ++ [false]) := hd₁Mart.nonneg _
      have htrue : 0 ≤ d₁ (h.map Prod.snd ++ [true]) := hd₁Mart.nonneg _
      have hsum := hd₁Mart.step_eq (h.map Prod.snd)
      refine ⟨div_nonneg hfalse (by positivity), ?_⟩
      rw [div_le_one (by positivity)]
      linarith
  have hplay : ∀ k : ℕ,
      ((List.range k).map (fun i ↦ (i, X i)), d₁ (prefixWord X k)) ∈ klPlay B X k := by
    intro k
    induction k with
    | zero => simp [hd₁Nil]
    | succ k ih =>
      rw [mem_klPlay_succ_iff]
      let h := (List.range k).map (fun i ↦ (i, X i))
      have hfst : h.map Prod.fst = List.range k := by
        simp [h, List.map_map, Function.comp_def]
      have hsnd : h.map Prod.snd = prefixWord X k := by
        refine List.ext_getElem (by simp [h]) fun i hi₁ hi₂ ↦ ?_
        simp [h, getElem_prefixWord]
      have hlen : h.length = k := by simp [h]
      let qk := if d₁ (prefixWord X k) = 0 then (1 / 2 : ℚ)
        else d₁ (prefixWord X k ++ [false]) / (2 * d₁ (prefixWord X k))
      have hBmem : (k, qk) ∈ B h := by
        have hmem : stratFun h ∈ B h := Part.mem_some _
        have hstep : stratFun h = (k, qk) := by simp [stratFun, qk, hfst, hlen, hsnd]
        exact hstep ▸ hmem
      refine ⟨h, d₁ (prefixWord X k), k, qk, ih, hBmem, ?_, ?_⟩
      · simp [h, List.range_succ]
      · rw [prefixWord_succ]
        dsimp only [qk]
        split_ifs with hz
        · rw [hz, zero_mul, hd₁Mart.zero_of_zero hz (X k)]
        · have hsum := hd₁Mart.step_eq (prefixWord X k)
          cases hXk : X k <;> simp only [klStepFactor, Bool.false_eq_true, ↓reduceIte]
          · field_simp
          · field_simp; linarith
  refine hX ⟨B, hB, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := hS (d [] * M)
  refine ⟨k, (List.range k).map (fun i ↦ (i, X i)), d₁ (prefixWord X k), hplay k, ?_⟩
  have hmul : d [] * M < d [] * d₁ (prefixWord X k) := by
    simpa [d₁, mul_inv_cancel_left₀ hd0.ne'] using hk
  exact lt_of_mul_lt_mul_left hmul hd0.le

end KLStrategiesAndRandomness

section RealizedCapitalAndMLRInclusion

private def seqNatOracle (O : ℕ → Bool) : ℕ → ℕ := fun z ↦ bif O z then 1 else 0

private lemma coe_seqNatOracle (O : ℕ → Bool) : (seqNatOracle O : ℕ →. ℕ) = seqOracle O := by
  ext z y; simp [seqNatOracle]

private lemma computableIn_seqNatOracle (O : ℕ → Bool) :
    ComputableIn {seqOracle O} (seqNatOracle O) :=
  ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.computableIn.comp
    (computableIn_self O)).of_eq fun _ ↦ rfl

private def oraclePrefix (O : ℕ → Bool) (s : ℕ) : List ℕ := (List.range s).map (seqNatOracle O)

private lemma computableIn_oraclePrefix (O : ℕ → Bool) :
    ComputableIn {seqOracle O} (oraclePrefix O) := by
  have h2 : ComputableIn₂ {seqOracle O} (fun (_ : Unit) (s : ℕ) ↦ seqNatOracle O s) :=
    (computableIn_seqNatOracle O).comp ComputableIn.snd
  exact (ComputableIn₂.list_range_map h2).comp
    ((ComputableIn.const ()).pair ComputableIn.id)

private def evalCodeStage (c : TauCeti.Oracle.Single.Code) (pref : List ℕ) (s : ℕ)
    (h : List (ℕ × Bool)) : Option (ℕ × ℚ) :=
  (TauCeti.Oracle.Single.Code.evaln (fun z ↦ pref[z]?) s c
    (@Encodable.encode (List (ℕ × Bool)) Primcodable.toEncodable h)).bind
    fun d ↦ @Encodable.decode₂ (ℕ × ℚ) Primcodable.toEncodable d.output

private lemma primrec_evalCodeStage (c : TauCeti.Oracle.Single.Code) :
    Primrec (fun p : (List ℕ × ℕ) × List (ℕ × Bool) ↦ evalCodeStage c p.1.1 p.1.2 p.2) := by
  have hev : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × Bool) ↦
      TauCeti.Oracle.Single.Code.evaln (fun z ↦ p.1.1[z]?) p.1.2 c (Encodable.encode p.2)) :=
    TauCeti.Oracle.Single.Code.primrec_evaln_list.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair
        ((Primrec.const c).pair (Primrec.encode.comp Primrec.snd))))
  exact (Primrec.option_bind hev ((Primrec.decode₂ (α := ℕ × ℚ)).comp
    (TauCeti.Oracle.Single.Code.Halt.primrec_output.comp Primrec.snd)).to₂).of_eq fun _ ↦ rfl

private lemma evalCodeStage_mono (c : TauCeti.Oracle.Single.Code) (O : ℕ → Bool)
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) {h : List (ℕ × Bool)} {nq : ℕ × ℚ}
    (hs₁ : evalCodeStage c (oraclePrefix O s₁) s₁ h = some nq) :
    evalCodeStage c (oraclePrefix O s₂) s₂ h = some nq := by
  simp only [evalCodeStage, Option.bind_eq_some_iff] at hs₁ ⊢
  obtain ⟨d, hd, hdec⟩ := hs₁
  refine ⟨d, ?_, hdec⟩
  rw [oraclePrefix, TauCeti.Oracle.Single.Code.evaln_range_map] at hd ⊢
  exact TauCeti.Oracle.Single.Code.evaln_mono hle hd

private lemma exists_code_for_strategy {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : RecursiveIn {seqOracle O} B) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ h nq,
      nq ∈ B h ↔ ∃ s : ℕ, evalCodeStage c (oraclePrefix O s) s h = some nq := by
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_code.mp hB
  refine ⟨c, fun h nq ↦ ?_⟩
  have hev : @Encodable.encode (ℕ × ℚ) Primcodable.toEncodable nq ∈
      TauCeti.Oracle.Single.Code.eval (seqOracle O) c
        (@Encodable.encode (List (ℕ × Bool)) Primcodable.toEncodable h) ↔ nq ∈ B h := by
    rw [hc, Part.mem_bind_iff]
    simp only [@Encodable.encodek (List (ℕ × Bool)) Primcodable.toEncodable, Part.mem_coe,
      Option.mem_def, Option.some.injEq, exists_eq_left', Part.mem_map_iff]
    have hinj : Function.Injective (@Encodable.encode (ℕ × ℚ) Primcodable.toEncodable) :=
      @Encodable.encode_injective (ℕ × ℚ) Primcodable.toEncodable
    exact ⟨fun ⟨a, ha, hEq⟩ ↦ (hinj hEq) ▸ ha, fun hnq ↦ ⟨nq, hnq, rfl⟩⟩
  rw [← hev, ← coe_seqNatOracle O,
    TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map]
  simp only [evalCodeStage, oraclePrefix, Option.bind_eq_some_iff,
    @Encodable.decode₂_eq_some (ℕ × ℚ) Primcodable.toEncodable]
  exact ⟨fun ⟨s, d, hd, hout⟩ ↦ ⟨s, d, hd, hout.symm⟩,
    fun ⟨s, d, hd, hout⟩ ↦ ⟨s, d, hd, hout.symm⟩⟩

/-- Partial capital realized by a nonmonotonic betting strategy `B` along a finite scan history
`h : List (ℕ × Bool)`. -/
@[expose] def realizedCapital (B : List (ℕ × Bool) →. (ℕ × ℚ)) (h : List (ℕ × Bool)) : Part ℚ :=
  List.rec (Part.some 1) (fun nb rev ih ↦
    ih.bind fun c ↦ (B rev.reverse).bind fun nq ↦
      Part.assert (nq.1 = nb.1) fun _ ↦
        Part.some (c * (if nb.2 then 2 * (1 - nq.2) else 2 * nq.2))) h.reverse

/-- Definitional unfolding of `PaperLib.Computability.realizedCapital`. -/
lemma realizedCapital_def (B : List (ℕ × Bool) →. (ℕ × ℚ)) (h : List (ℕ × Bool)) :
    realizedCapital B h =
      List.rec (Part.some 1) (fun nb rev ih ↦
        ih.bind fun c ↦ (B rev.reverse).bind fun nq ↦
          Part.assert (nq.1 = nb.1) fun _ ↦
            Part.some (c * (if nb.2 then 2 * (1 - nq.2) else 2 * nq.2))) h.reverse := rfl

/-- On the empty scan history `[]`, `realizedCapital B []` equals `Part.some 1`. -/
@[simp] lemma realizedCapital_nil (B : List (ℕ × Bool) →. (ℕ × ℚ)) :
    realizedCapital B [] = Part.some 1 := rfl

/-- Appending `(n, b)` to `h` updates `realizedCapital B` by checking `B h` outputs `(n, q)` and
multiplying by `if b then 2 * (1 - q) else 2 * q`. -/
lemma realizedCapital_concat (B : List (ℕ × Bool) →. (ℕ × ℚ)) (h : List (ℕ × Bool))
    (n : ℕ) (b : Bool) :
    realizedCapital B (h ++ [(n, b)]) =
      (realizedCapital B h).bind fun c ↦
        (B h).bind fun nq ↦
          Part.assert (nq.1 = n) fun _ ↦
            Part.some (c * (if b then 2 * (1 - nq.2) else 2 * nq.2)) := by
  rw [realizedCapital, List.reverse_append, List.reverse_singleton, List.singleton_append]
  dsimp only
  rw [List.reverse_reverse]
  rfl

private lemma mem_realizedCapital_concat_iff {B : List (ℕ × Bool) →. (ℕ × ℚ)}
    {h : List (ℕ × Bool)} {n : ℕ} {b : Bool} {c' : ℚ} :
    c' ∈ realizedCapital B (h ++ [(n, b)]) ↔
      ∃ c q, c ∈ realizedCapital B h ∧ (n, q) ∈ B h ∧ c' = c * klStepFactor b q := by
  rw [realizedCapital_concat]
  simp only [Part.mem_bind_iff, Prod.exists, Part.mem_assert_iff, Part.mem_some_iff, klStepFactor]
  constructor
  · rintro ⟨c, hc, n', q, hnq, rfl, rfl⟩
    exact ⟨c, q, hc, hnq, rfl⟩
  · rintro ⟨c, q, hc, hnq, rfl⟩
    exact ⟨c, hc, n, q, hnq, rfl, rfl⟩

/-- Exact characterization of `klPlay B X k` in terms of `h.length`, `scanCylinder h`, and
`realizedCapital B h`. -/
theorem mem_klPlay_iff {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} {k : ℕ}
    {h : List (ℕ × Bool)} {c : ℚ} :
    (h, c) ∈ klPlay B X k ↔
      h.length = k ∧ X ∈ scanCylinder h ∧ c ∈ realizedCapital B h := by
  induction k generalizing h c with
  | zero =>
    rw [klPlay_zero, Part.mem_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨hlen, _, hc⟩
      obtain rfl : h = [] := List.eq_nil_of_length_eq_zero hlen
      rw [realizedCapital_nil, Part.mem_some_iff] at hc
      subst hc; exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · intro hk
      obtain ⟨h₀, c₀, n, q, hk₀, hnq, rfl, rfl⟩ := mem_klPlay_succ_iff.mp hk
      obtain ⟨hlen, hcyl, hc₀⟩ := ih.mp hk₀
      refine ⟨by simp [hlen], ?_, mem_realizedCapital_concat_iff.mpr ⟨c₀, q, hc₀, hnq, rfl⟩⟩
      rw [scanCylinder_append_singleton]
      exact ⟨hcyl, rfl⟩
    · rintro ⟨hlen, hcyl, hc⟩
      obtain ⟨h₀, ⟨n, b⟩, rfl⟩ := List.eq_nil_or_concat h |>.resolve_left
        (fun hnil ↦ by simp [hnil] at hlen)
      rw [List.concat_eq_append] at hlen hcyl hc ⊢
      rw [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      rw [scanCylinder_append_singleton] at hcyl
      rcases hcyl with ⟨hcyl₀, hXn⟩
      dsimp only [Set.mem_ofPred_eq] at hXn
      subst hXn
      obtain ⟨c₀, q, hc₀, hnq, rfl⟩ := mem_realizedCapital_concat_iff.mp hc
      exact mem_klPlay_succ_iff.mpr ⟨h₀, c₀, n, q, ih.mpr ⟨hlen, hcyl₀, hc₀⟩, hnq, rfl, rfl⟩

private lemma realizedCapital_of_prefix {B : List (ℕ × Bool) →. (ℕ × ℚ)}
    {h₁ h₂ : List (ℕ × Bool)} (hpre : h₁ <+: h₂) {c₂ : ℚ}
    (hc₂ : c₂ ∈ realizedCapital B h₂) : ∃ c₁ : ℚ, c₁ ∈ realizedCapital B h₁ := by
  obtain ⟨t, rfl⟩ := hpre
  induction t using List.reverseRecOn generalizing c₂ with
  | nil => exact ⟨c₂, by simpa using hc₂⟩
  | append_singleton t nb ih =>
    rw [← List.append_assoc] at hc₂
    obtain ⟨c₀, _, hc₀, _, _⟩ := mem_realizedCapital_concat_iff.mp hc₂
    exact ih hc₀

private lemma nonneg_of_mem_realizedCapital {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    {h : List (ℕ × Bool)} (hh : IsScanHistory h) {c : ℚ}
    (hc : c ∈ realizedCapital B h) : 0 ≤ c := by
  induction h using List.reverseRecOn generalizing c with
  | nil =>
    rw [realizedCapital_nil, Part.mem_some_iff] at hc
    linarith
  | append_singleton h p ih =>
    obtain ⟨n, b⟩ := p
    obtain ⟨c₀, q, hc₀, hnq, rfl⟩ := mem_realizedCapital_concat_iff.mp hc
    have hh₀ := hh.of_prefix (List.prefix_append h [(n, b)])
    have hq := (hB.2 h n q hh₀ hnq).2
    exact mul_nonneg (ih hh₀ hc₀) (klStepFactor_nonneg b hq.1 hq.2)

private noncomputable def capOf (B : List (ℕ × Bool) →. (ℕ × ℚ)) (h : List (ℕ × Bool)) : ℚ :=
  Classical.epsilon fun c : ℚ ↦ c ∈ realizedCapital B h

private lemma capOf_eq_of_mem {B : List (ℕ × Bool) →. (ℕ × ℚ)}
    {h : List (ℕ × Bool)} {c : ℚ} (hc : c ∈ realizedCapital B h) : capOf B h = c :=
  Part.mem_unique (Classical.epsilon_spec ⟨c, hc⟩) hc

private lemma mem_realizedCapital_capOf {B : List (ℕ × Bool) →. (ℕ × ℚ)}
    {h : List (ℕ × Bool)} (hex : ∃ c : ℚ, c ∈ realizedCapital B h) :
    capOf B h ∈ realizedCapital B h :=
  Classical.epsilon_spec hex

private lemma sum_two_inv_pow_mul_step {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    (N : ℕ) (F : Finset (List (ℕ × Bool))) (hlen : ∀ h ∈ F, h.length ≤ N + 1)
    (hpf : InformationTheory.IsPrefixFree (F : Set (List (ℕ × Bool))))
    (hcap : ∀ h ∈ F, IsScanHistory h ∧ ∃ c : ℚ, c ∈ realizedCapital B h) :
    ∃ F' : Finset (List (ℕ × Bool)),
      (∀ h ∈ F', h.length ≤ N) ∧
      InformationTheory.IsPrefixFree (F' : Set (List (ℕ × Bool))) ∧
      (∀ h ∈ F', IsScanHistory h ∧ ∃ c : ℚ, c ∈ realizedCapital B h) ∧
      ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * capOf B h ≤
        ∑ h ∈ F', (2 : ℚ)⁻¹ ^ h.length * capOf B h := by
  let Fshort := F.filter (fun h ↦ h.length ≤ N)
  let Flong := F.filter (fun h ↦ h.length = N + 1)
  have hpart : F = Fshort ∪ Flong := by
    ext h; simp only [Fshort, Flong, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hh ↦ (Nat.le_or_eq_of_le_succ (hlen h hh)).elim
      (fun h1 ↦ Or.inl ⟨hh, h1⟩) (fun h2 ↦ Or.inr ⟨hh, h2⟩),
      fun hh ↦ by rcases hh with h1 | h1 <;> exact h1.1⟩
  have hdisjSL : Disjoint Fshort Flong := Finset.disjoint_left.mpr fun h h1 h2 ↦ by
    simp only [Fshort, Flong, Finset.mem_filter] at h1 h2; omega
  let parents : Finset (List (ℕ × Bool)) := Flong.image List.dropLast
  have hdisjSP : Disjoint Fshort parents := Finset.disjoint_left.mpr fun p hpS hpP ↦ by
    rw [Finset.mem_filter] at hpS
    rcases Finset.mem_image.mp hpP with ⟨h, hhL, hpEq⟩
    rw [Finset.mem_filter] at hhL
    have hEq := hpf p (Finset.mem_coe.mpr hpS.1) h (Finset.mem_coe.mpr hhL.1)
      (hpEq ▸ List.dropLast_prefix h)
    have : p.length = N + 1 := hEq ▸ hhL.2
    omega
  have hlenP : ∀ p ∈ parents, p.length = N := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨h, hhL, rfl⟩
    simp [(Finset.mem_filter.mp hhL).2]
  have hcapP : ∀ p ∈ parents, IsScanHistory p ∧ ∃ c : ℚ, c ∈ realizedCapital B p :=
    fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨h, hhL, rfl⟩
      obtain ⟨hhval, _, hc⟩ := hcap h (Finset.mem_filter.mp hhL).1
      exact ⟨hhval.of_prefix (List.dropLast_prefix h),
        realizedCapital_of_prefix (List.dropLast_prefix h) hc⟩
  have hsumLong : ∑ h ∈ Flong, (2 : ℚ)⁻¹ ^ h.length * capOf B h ≤
      ∑ p ∈ parents, (2 : ℚ)⁻¹ ^ p.length * capOf B p := by
    rw [(Finset.sum_fiberwise_of_maps_to
      (fun h hh ↦ Finset.mem_image_of_mem List.dropLast hh) _).symm]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpLen : p.length = N := hlenP p hp
    have hpVal : IsScanHistory p := (hcapP p hp).1
    have hcp : capOf B p ∈ realizedCapital B p := mem_realizedCapital_capOf (hcapP p hp).2
    rcases Finset.mem_image.mp hp with ⟨h₀, hh₀L, hpEq⟩
    rw [Finset.mem_filter] at hh₀L
    have hh₀ne : h₀ ≠ [] := fun hnil ↦ by simp [hnil] at hh₀L
    have hh₀cat : p ++ [h₀.getLast hh₀ne] = h₀ := hpEq ▸ List.dropLast_append_getLast hh₀ne
    obtain ⟨_, c₀, hc₀⟩ := hcap h₀ hh₀L.1
    obtain ⟨_, q, _, hnq, _⟩ := mem_realizedCapital_concat_iff.mp (hh₀cat ▸ hc₀)
    let n := (h₀.getLast hh₀ne).1
    let pairChildren : Finset (List (ℕ × Bool)) := {p ++ [(n, false)], p ++ [(n, true)]}
    have hsubChild : Flong.filter (fun h ↦ h.dropLast = p) ⊆ pairChildren := by
      intro h hh
      rw [Finset.mem_filter, Finset.mem_filter] at hh
      have hhne : h ≠ [] := fun hnil ↦ by simp [hnil] at hh
      have hhcat : p ++ [h.getLast hhne] = h := hh.2 ▸ List.dropLast_append_getLast hhne
      obtain ⟨_, c, hc⟩ := hcap h hh.1.1
      obtain ⟨_, q', _, hnq', _⟩ := mem_realizedCapital_concat_iff.mp (hhcat ▸ hc)
      have hpairEq : (((h.getLast hhne).1, q') : ℕ × ℚ) = (n, q) := Part.mem_unique hnq' hnq
      have hnEq : (h.getLast hhne).1 = n := (Prod.mk.inj hpairEq).1
      have hpEq' : h.getLast hhne = (n, (h.getLast hhne).2) := Prod.ext hnEq rfl
      rw [← hhcat, hpEq']
      cases (h.getLast hhne).2 <;> simp [pairChildren]
    have hcpNonneg : 0 ≤ capOf B p := nonneg_of_mem_realizedCapital hB hpVal hcp
    have hqBounds : 0 ≤ q ∧ q ≤ 1 := (hB.2 p n q hpVal hnq).2
    have hchildLe : ∀ b : Bool,
        (if p ++ [(n, b)] ∈ Flong then capOf B (p ++ [(n, b)]) else 0) ≤
          capOf B p * klStepFactor b q := by
      intro b; split_ifs with hh
      · obtain ⟨_, c, hc⟩ := hcap _ (Finset.mem_filter.mp hh).1
        obtain ⟨c₁, q₁, hc₁, hnq₁, rfl⟩ := mem_realizedCapital_concat_iff.mp hc
        obtain rfl : c₁ = capOf B p := Part.mem_unique hc₁ hcp
        obtain rfl : q₁ = q :=
          congr_arg Prod.snd (Part.mem_unique (a := (n, q₁)) (b := (n, q)) hnq₁ hnq)
        rw [capOf_eq_of_mem hc]
      · exact mul_nonneg hcpNonneg (klStepFactor_nonneg b hqBounds.1 hqBounds.2)
    have hsumPair : ∑ h ∈ pairChildren, (2 : ℚ)⁻¹ ^ h.length *
        (if h ∈ Flong then capOf B h else 0) ≤ (2 : ℚ)⁻¹ ^ p.length * capOf B p := by
      rw [Finset.sum_pair (by simp)]
      have hlenF : (p ++ [(n, false)]).length = N + 1 := by simp [hpLen]
      have hlenT : (p ++ [(n, true)]).length = N + 1 := by simp [hpLen]
      have h2inv : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ (N + 1) := by positivity
      calc (2 : ℚ)⁻¹ ^ (p ++ [(n, false)]).length *
            (if p ++ [(n, false)] ∈ Flong then capOf B (p ++ [(n, false)]) else 0) +
            (2 : ℚ)⁻¹ ^ (p ++ [(n, true)]).length *
            (if p ++ [(n, true)] ∈ Flong then capOf B (p ++ [(n, true)]) else 0)
          ≤ (2 : ℚ)⁻¹ ^ (N + 1) * (capOf B p * klStepFactor false q) +
            (2 : ℚ)⁻¹ ^ (N + 1) * (capOf B p * klStepFactor true q) := by
            rw [hlenF, hlenT]
            exact add_le_add (mul_le_mul_of_nonneg_left (hchildLe false) h2inv)
              (mul_le_mul_of_nonneg_left (hchildLe true) h2inv)
        _ = (2 : ℚ)⁻¹ ^ N * capOf B p *
            ((2 : ℚ)⁻¹ * (klStepFactor false q + klStepFactor true q)) := by rw [pow_succ]; ring
        _ = (2 : ℚ)⁻¹ ^ p.length * capOf B p := by
            rw [hpLen, klStepFactor_false_add_true q]; ring
    have hnonnegPair : ∀ h ∈ pairChildren, h ∉ Flong.filter (fun h ↦ h.dropLast = p) →
        0 ≤ (2 : ℚ)⁻¹ ^ h.length * (if h ∈ Flong then capOf B h else 0) := by
      intro h _ _
      split_ifs with hh
      · obtain ⟨hhval, hex⟩ := hcap h (Finset.mem_filter.mp hh).1
        exact mul_nonneg (by positivity)
          (nonneg_of_mem_realizedCapital hB hhval (mem_realizedCapital_capOf hex))
      · simp
    have hleSub := Finset.sum_le_sum_of_subset_of_nonneg hsubChild hnonnegPair
    have hcongr : ∑ h ∈ Flong.filter (fun h ↦ h.dropLast = p),
        (2 : ℚ)⁻¹ ^ h.length * (if h ∈ Flong then capOf B h else 0) =
        ∑ h ∈ Flong.filter (fun h ↦ h.dropLast = p), (2 : ℚ)⁻¹ ^ h.length * capOf B h :=
      Finset.sum_congr rfl fun h hh ↦ by simp [(Finset.mem_filter.mp hh).1]
    exact (hcongr ▸ hleSub).trans hsumPair
  refine ⟨Fshort ∪ parents, fun h hh ↦ ?_, fun h₁ hh₁ h₂ hh₂ hpre ↦ ?_, fun h hh ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hh with hhS | hhP
    · exact (Finset.mem_filter.mp hhS).2
    · exact (hlenP h hhP).le
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hh₁) with h1S | h1P <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hh₂) with h2S | h2P
    · exact hpf h₁ (Finset.mem_coe.mpr (Finset.mem_filter.mp h1S).1)
        h₂ (Finset.mem_coe.mpr (Finset.mem_filter.mp h2S).1) hpre
    · rcases Finset.mem_image.mp h2P with ⟨h, hhL, rfl⟩
      have hEq := hpf h₁ (Finset.mem_coe.mpr (Finset.mem_filter.mp h1S).1)
        h (Finset.mem_coe.mpr (Finset.mem_filter.mp hhL).1) (hpre.trans (List.dropLast_prefix h))
      have : h.length ≤ N := hEq ▸ (Finset.mem_filter.mp h1S).2
      have : h.length = N + 1 := (Finset.mem_filter.mp hhL).2
      omega
    · rcases Finset.mem_image.mp h1P with ⟨h, hhL, rfl⟩
      have hl1 : h.dropLast.length = N := hlenP _ h1P
      have hl2 : h₂.length ≤ N := (Finset.mem_filter.mp h2S).2
      have hlenPre := hpre.length_le
      obtain ⟨t, ht⟩ := hpre
      have htnil : t = [] := List.eq_nil_of_length_eq_zero <| by
        have := congr_arg List.length ht; rw [List.length_append] at this; omega
      exact absurd ((by rw [← ht, htnil, List.append_nil] : h.dropLast = h₂) ▸ h1P)
        (Finset.disjoint_left.mp hdisjSP h2S)
    · have hl1 := hlenP h₁ h1P
      have hl2 := hlenP h₂ h2P
      obtain ⟨t, rfl⟩ := hpre
      have htnil : t = [] := List.eq_nil_of_length_eq_zero <| by
        rw [List.length_append] at hl2; omega
      simp [htnil]
  · rcases Finset.mem_union.mp hh with hhS | hhP
    · exact hcap h (Finset.mem_filter.mp hhS).1
    · exact hcapP h hhP
  · rw [hpart, Finset.sum_union hdisjSL, Finset.sum_union hdisjSP]
    exact add_le_add le_rfl hsumLong

private lemma sum_two_inv_pow_mul_le_of_isPrefixFree_aux {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B) :
    ∀ (N : ℕ) (F : Finset (List (ℕ × Bool))),
      (∀ h ∈ F, h.length ≤ N) →
      InformationTheory.IsPrefixFree (F : Set (List (ℕ × Bool))) →
      (∀ h ∈ F, IsScanHistory h ∧ ∃ c : ℚ, c ∈ realizedCapital B h) →
      ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * capOf B h ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro F hlen _ _
    have hsub : F ⊆ {[]} := fun h hh ↦
      Finset.mem_singleton.mpr (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen h hh)))
    by_cases hmem : ([] : List (ℕ × Bool)) ∈ F
    · rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton,
        capOf_eq_of_mem (by rw [realizedCapital_nil]; exact Part.mem_some 1)]
      norm_num
    · simp [Finset.eq_empty_of_forall_notMem fun h hh ↦
        hmem ((Finset.mem_singleton.mp (hsub hh)) ▸ hh)]
  | succ N ih =>
    intro F hlen hpf hcap
    obtain ⟨F', hlen', hpf', hcap', hstep⟩ := sum_two_inv_pow_mul_step hB N F hlen hpf hcap
    exact hstep.trans (ih F' hlen' hpf' hcap')

/-- **Prefix-free cut conservation**: for any `O`-KL betting strategy `B`, any prefix-free finite
set `F : Finset (List (ℕ × Bool))` of valid scan histories, and any realized capital assignment
`cap : List (ℕ × Bool) → ℚ` satisfying `cap h ∈ realizedCapital B h` for all `h ∈ F`,
`∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * cap h ≤ 1`. -/
theorem sum_two_inv_pow_mul_le_of_isPrefixFree {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    {F : Finset (List (ℕ × Bool))}
    (hpf : InformationTheory.IsPrefixFree (F : Set (List (ℕ × Bool))))
    {cap : List (ℕ × Bool) → ℚ}
    (hcap : ∀ h ∈ F, IsScanHistory h ∧ cap h ∈ realizedCapital B h) :
    ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * cap h ≤ 1 := by
  have haux := sum_two_inv_pow_mul_le_of_isPrefixFree_aux hB
    (F.sup List.length) F (fun _ hh ↦ Finset.le_sup hh) hpf
    (fun h hh ↦ ⟨(hcap h hh).1, ⟨cap h, (hcap h hh).2⟩⟩)
  have hcongr : ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * cap h =
      ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length * capOf B h :=
    Finset.sum_congr rfl fun h hh ↦ by rw [capOf_eq_of_mem (hcap h hh).2]
  exact hcongr ▸ haux

private lemma ofReal_two_inv_pow (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ≥0∞)⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num

private lemma tsum_ennreal_two_inv_pow_le_of_isPrefixFree {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B)
    {M : Set (List (ℕ × Bool))} (hpf : InformationTheory.IsPrefixFree M)
    {m : ℕ} (hm : ∀ h ∈ M, IsScanHistory h ∧ ∃ c ∈ realizedCapital B h, (2 : ℚ) ^ m < c) :
    (∑' h : M, (2 : ℝ≥0∞)⁻¹ ^ (h : List (ℕ × Bool)).length) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let F : Finset (List (ℕ × Bool)) := s.image Subtype.val
  have hFsub : (F : Set (List (ℕ × Bool))) ⊆ M := fun h hh ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hh) with ⟨⟨h', hh'⟩, _, rfl⟩; exact hh'
  have hFpf : InformationTheory.IsPrefixFree (F : Set (List (ℕ × Bool))) :=
    fun h₁ hh₁ h₂ hh₂ hpre ↦ hpf h₁ (hFsub hh₁) h₂ (hFsub hh₂) hpre
  have hFcap : ∀ h ∈ F, IsScanHistory h ∧ capOf B h ∈ realizedCapital B h :=
    fun h hh ↦ ⟨(hm h (hFsub hh)).1,
      mem_realizedCapital_capOf (let ⟨c, hc, _⟩ := (hm h (hFsub hh)).2; ⟨c, hc⟩)⟩
  have hcons := sum_two_inv_pow_mul_le_of_isPrefixFree hB hFpf hFcap
  have hratLe : (2 : ℚ) ^ m * ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length ≤ 1 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun h hh ↦ ?_).trans hcons
    obtain ⟨c, hc, hlt⟩ := (hm h (hFsub hh)).2
    rw [capOf_eq_of_mem hc, mul_comm ((2 : ℚ) ^ m)]
    exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have hratSum : ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length ≤ (2 : ℚ)⁻¹ ^ m := by
    calc ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length
        = (2 : ℚ)⁻¹ ^ m * ((2 : ℚ) ^ m * ∑ h ∈ F, (2 : ℚ)⁻¹ ^ h.length) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      _ ≤ (2 : ℚ)⁻¹ ^ m * 1 := mul_le_mul_of_nonneg_left hratLe (by positivity)
      _ = (2 : ℚ)⁻¹ ^ m := mul_one _
  have hreal : ∑ h ∈ F, (2 : ℝ)⁻¹ ^ h.length ≤ (2 : ℝ)⁻¹ ^ m := by
    have hq : ∑ h ∈ F, ((2 : ℚ)⁻¹ ^ h.length : ℝ) ≤ ((2 : ℚ)⁻¹ ^ m : ℝ) := by exact_mod_cast hratSum
    simpa only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] using hq
  have hennSum : ∑ h ∈ F, (2 : ℝ≥0∞)⁻¹ ^ h.length ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    calc ∑ h ∈ F, (2 : ℝ≥0∞)⁻¹ ^ h.length
        = ∑ h ∈ F, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ h.length) :=
          Finset.sum_congr rfl fun h _ ↦ (ofReal_two_inv_pow h.length).symm
      _ = ENNReal.ofReal (∑ h ∈ F, (2 : ℝ)⁻¹ ^ h.length) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := ENNReal.ofReal_le_ofReal hreal
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := ofReal_two_inv_pow m
  calc ∑ h ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (h : List (ℕ × Bool)).length
      = ∑ h ∈ F, (2 : ℝ≥0∞)⁻¹ ^ h.length :=
        (Finset.sum_image (f := fun h : List (ℕ × Bool) ↦ (2 : ℝ≥0∞)⁻¹ ^ h.length)
          (fun x _ y _ hxy ↦ Subtype.ext hxy)).symm
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hennSum

private def evalCapStepRaw (optNb : Option (ℕ × Bool)) (opt : Option (ℕ × ℚ))
    (acc : Bool × ℚ) : Bool × ℚ :=
  let nb := optNb.getD (0, false)
  let nq := opt.getD (0, 0)
  (acc.1 && optNb.isSome && opt.isSome && decide (nq.1 = nb.1),
    acc.2 * klStepFactor nb.2 nq.2)

private def evalCapOk (c : TauCeti.Oracle.Single.Code)
    (q : (List ℕ × ℕ) × List (ℕ × Bool)) (i : ℕ) : Bool :=
  Nat.rec true (fun k ok ↦
    let nb := (q.2[k]?).getD (0, false)
    let opt := evalCodeStage c q.1.1 q.1.2 (q.2.take k)
    let nq := opt.getD (0, 0)
    ok && q.2[k]?.isSome && opt.isSome && decide (nq.1 = nb.1)) i

private lemma primrec_evalCapStepOpt (c : TauCeti.Oracle.Single.Code) (β : Type*)
    [Primcodable β] :
    Primrec (fun r : ((List ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × β) ↦
      evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)) :=
  (primrec_evalCodeStage c).comp ((Primrec.fst.comp Primrec.fst).pair
    (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

private lemma primrec_evalCapStepNb (β : Type*) [Primcodable β] :
    Primrec (fun r : ((List ℕ × ℕ) × List (ℕ × Bool)) × (ℕ × β) ↦ r.1.2[r.2.1]?) :=
  Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)

private lemma primrec_evalCapOk (c : TauCeti.Oracle.Single.Code) : Primrec₂ (evalCapOk c) := by
  let Q := (List ℕ × ℕ) × List (ℕ × Bool)
  let R := Q × (ℕ × Bool)
  have hnb : Primrec (fun r : R ↦ (r.1.2[r.2.1]?).getD (0, false)) :=
    (Primrec.option_getD_default (α := ℕ × Bool)).comp (primrec_evalCapStepNb Bool)
  have hnq : Primrec (fun r : R ↦
      (evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)).getD (0, 0)) :=
    (Primrec.option_getD_default (α := ℕ × ℚ)).comp (primrec_evalCapStepOpt c Bool)
  have h1 : Primrec (fun r : R ↦ r.2.2 && r.1.2[r.2.1]?.isSome) :=
    Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      ((Primrec.option_isSome (α := ℕ × Bool)).comp (primrec_evalCapStepNb Bool))
  have h2 : Primrec (fun r : R ↦ (r.2.2 && r.1.2[r.2.1]?.isSome) &&
      (evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)).isSome) :=
    Primrec.and.comp h1 ((Primrec.option_isSome (α := ℕ × ℚ)).comp (primrec_evalCapStepOpt c Bool))
  have h3 : Primrec (fun r : R ↦
      decide (((evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)).getD (0, 0)).1 =
        ((r.1.2[r.2.1]?).getD (0, false)).1)) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ))).comp (Primrec.fst.comp hnq) (Primrec.fst.comp hnb)
  exact Primrec.nat_rec (Primrec.const true) (Primrec.and.comp h2 h3).to₂

private def evalCapStepVal (c : TauCeti.Oracle.Single.Code)
    (q : (List ℕ × ℕ) × List (ℕ × Bool)) (x : ℕ × ℚ) : ℚ :=
  x.2 * klStepFactor ((q.2[x.1]?).getD (0, false)).2
    ((evalCodeStage c q.1.1 q.1.2 (q.2.take x.1)).getD (0, 0)).2

private def evalCapVal (c : TauCeti.Oracle.Single.Code)
    (q : (List ℕ × ℕ) × List (ℕ × Bool)) (i : ℕ) : ℚ :=
  Nat.rec 1 (fun k cap ↦ evalCapStepVal c q (k, cap)) i

private lemma computable_evalCapVal (c : TauCeti.Oracle.Single.Code) :
    Computable₂ (evalCapVal c) := by
  let Q := (List ℕ × ℕ) × List (ℕ × Bool)
  let R := Q × (ℕ × ℚ)
  have hnb : Computable (fun r : R ↦ (r.1.2[r.2.1]?).getD (0, false)) :=
    ((Primrec.option_getD_default (α := ℕ × Bool)).comp (primrec_evalCapStepNb ℚ)).to_comp
  have hnq : Computable (fun r : R ↦
      (evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)).getD (0, 0)) :=
    ((Primrec.option_getD_default (α := ℕ × ℚ)).comp (primrec_evalCapStepOpt c ℚ)).to_comp
  have hfac : Computable (fun r : R ↦
      klStepFactor ((r.1.2[r.2.1]?).getD (0, false)).2
        ((evalCodeStage c r.1.1.1 r.1.1.2 (r.1.2.take r.2.1)).getD (0, 0)).2) :=
    Computable.of_eq (Computable.cond (Computable.snd.comp hnb)
      (computable_rat_mul.comp (Computable.const (2 : ℚ))
        (computable_rat_sub.comp (Computable.const (1 : ℚ)) (Computable.snd.comp hnq)))
      (computable_rat_mul.comp (Computable.const (2 : ℚ)) (Computable.snd.comp hnq)))
      fun r ↦ by cases ((r.1.2[r.2.1]?).getD (0, false)).2 <;> simp [klStepFactor]
  have hstep : Computable₂ (fun (a : Q × ℕ) (x : ℕ × ℚ) ↦ evalCapStepVal c a.1 x) :=
    Computable₂.mk (Computable.of_eq
      ((computable_rat_mul.comp (Computable.snd.comp Computable.snd) hfac).comp
        ((Computable.fst.comp (Computable.fst (α := Q × ℕ) (β := ℕ × ℚ))).pair
          (Computable.snd (α := Q × ℕ) (β := ℕ × ℚ)))) fun ⟨_, _⟩ ↦ rfl)
  refine Computable₂.mk ((Computable.nat_rec (α := Q × ℕ) (Computable.snd (α := Q) (β := ℕ))
    (Computable.const (α := Q × ℕ) (1 : ℚ)) hstep).of_eq fun ⟨q, i⟩ ↦ ?_)
  induction i with | zero => rfl | succ i ih => dsimp only; rw [ih]; rfl

private def evalCapPair (c : TauCeti.Oracle.Single.Code) (pref : List ℕ) (s : ℕ)
    (h : List (ℕ × Bool)) (i : ℕ) : Bool × ℚ :=
  (evalCapOk c ((pref, s), h) i, evalCapVal c ((pref, s), h) i)

private lemma evalCapPair_zero (c : TauCeti.Oracle.Single.Code) (pref : List ℕ) (s : ℕ)
    (h : List (ℕ × Bool)) : evalCapPair c pref s h 0 = (true, 1) := rfl

private lemma evalCapPair_succ (c : TauCeti.Oracle.Single.Code) (pref : List ℕ) (s : ℕ)
    (h : List (ℕ × Bool)) (i : ℕ) :
    evalCapPair c pref s h (i + 1) =
      evalCapStepRaw h[i]? (evalCodeStage c pref s (h.take i)) (evalCapPair c pref s h i) :=
  rfl

private lemma computable_evalCapPair (c : TauCeti.Oracle.Single.Code) :
    Computable (fun p : ((List ℕ × ℕ) × List (ℕ × Bool)) × ℕ ↦
      evalCapPair c p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  ((primrec_evalCapOk c).to_comp.pair (computable_evalCapVal c)).of_eq
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

private lemma evalCapPair_mono (c : TauCeti.Oracle.Single.Code) (O : ℕ → Bool)
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (h : List (ℕ × Bool)) (i : ℕ) {cap : ℚ}
    (hs₁ : evalCapPair c (oraclePrefix O s₁) s₁ h i = (true, cap)) :
    evalCapPair c (oraclePrefix O s₂) s₂ h i = (true, cap) := by
  induction i generalizing cap with
  | zero => simpa [evalCapPair_zero] using hs₁
  | succ i ih =>
    rw [evalCapPair_succ] at hs₁ ⊢
    simp only [evalCapStepRaw, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hs₁ ⊢
    rcases hs₁ with ⟨⟨⟨⟨hok, hs1⟩, hs2⟩, hidx⟩, rfl⟩
    obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.mp hs2
    rw [hnq, Option.getD_some] at hidx
    have hprev : evalCapPair c (oraclePrefix O s₁) s₁ h i =
        (true, (evalCapPair c (oraclePrefix O s₁) s₁ h i).2) := Prod.ext hok rfl
    rw [ih hprev, hnq, evalCodeStage_mono c O hle hnq]
    simp [hs1, hidx]

private lemma mem_realizedCapital_iff_exists_evalCapPair {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} {c : TauCeti.Oracle.Single.Code}
    (hc : ∀ h nq, nq ∈ B h ↔ ∃ s : ℕ, evalCodeStage c (oraclePrefix O s) s h = some nq)
    (h : List (ℕ × Bool)) (cap : ℚ) :
    cap ∈ realizedCapital B h ↔
      ∃ s : ℕ, evalCapPair c (oraclePrefix O s) s h h.length = (true, cap) := by
  have hi : ∀ i : ℕ, i ≤ h.length →
      (cap ∈ realizedCapital B (h.take i) ↔
        ∃ s : ℕ, evalCapPair c (oraclePrefix O s) s h i = (true, cap)) := by
    intro i
    induction i generalizing cap with
    | zero => simp [evalCapPair_zero, eq_comm]
    | succ i ih =>
      intro hle
      have hlt : i < h.length := hle
      rw [List.take_succ_eq_append_getElem hlt, mem_realizedCapital_concat_iff]
      simp_rw [evalCapPair_succ]
      simp only [evalCapStepRaw, List.getElem?_eq_getElem hlt, Option.getD_some,
        Option.isSome_some, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨cap₀, q, hcap₀, hnq, rfl⟩
        obtain ⟨s₁, hs₁⟩ := (ih cap₀ (Nat.le_of_lt hlt)).mp hcap₀
        obtain ⟨s₂, hs₂⟩ := (hc (h.take i) (h[i].1, q)).mp hnq
        refine ⟨max s₁ s₂, ?_⟩
        rw [evalCapPair_mono c O (le_max_left _ _) h i hs₁,
          evalCodeStage_mono c O (le_max_right _ _) hs₂]
        simp
      · rintro ⟨s, ⟨⟨hok, hsome⟩, hidx⟩, rfl⟩
        obtain ⟨⟨n', q⟩, hs₂⟩ := Option.isSome_iff_exists.mp hsome
        rw [hs₂, Option.getD_some] at hidx ⊢
        have hprev : evalCapPair c (oraclePrefix O s) s h i =
            (true, (evalCapPair c (oraclePrefix O s) s h i).2) := Prod.ext hok rfl
        exact ⟨_, q, (ih _ (Nat.le_of_lt hlt)).mpr ⟨s, hprev⟩,
          (hc (h.take i) (h[i].1, q)).mpr ⟨s, by rw [← hidx]; exact hs₂⟩, rfl⟩
  simpa using hi h.length le_rfl

private def evalCapAbovePow (c : TauCeti.Oracle.Single.Code) (pref : List ℕ) (s m : ℕ)
    (h : List (ℕ × Bool)) : Bool :=
  let res := evalCapPair c pref s h h.length
  nodupNatBool (h.map Prod.fst) && res.1 && decide ((2 : ℚ) ^ m < res.2)

private lemma computableIn_evalCapAbovePow (c : TauCeti.Oracle.Single.Code) (O : ℕ → Bool) :
    ComputableIn {seqOracle O} (fun q : (ℕ × List Bool) × ℕ ↦
      evalCapAbovePow c (oraclePrefix O q.2.unpair.2) q.2.unpair.2 q.1.1
        ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD [])) := by
  have hs : Computable (fun q : (ℕ × List Bool) × ℕ ↦ q.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hm : Computable (fun q : (ℕ × List Bool) × ℕ ↦ q.1.1) :=
    (Primrec.fst.comp Primrec.fst).to_comp
  have hh : Computable (fun q : (ℕ × List Bool) × ℕ ↦
      (Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []) :=
    (Primrec.option_getD_default.comp
      (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
  have hnodup : Computable (fun q : (ℕ × List Bool) × ℕ ↦
      nodupNatBool
        (((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []).map Prod.fst)) :=
    (primrec_nodupNatBool.comp (Primrec.list_map Primrec.id
      (Primrec.fst.comp Primrec.snd).to₂)).to_comp.comp hh
  have horacle : ComputableIn {seqOracle O}
      (fun q : (ℕ × List Bool) × ℕ ↦ oraclePrefix O q.2.unpair.2) :=
    (computableIn_oraclePrefix O).comp hs.computableIn
  have hres : ComputableIn {seqOracle O}
      (fun q : (ℕ × List Bool) × ℕ ↦
        evalCapPair c (oraclePrefix O q.2.unpair.2) q.2.unpair.2
          ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD [])
          ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []).length) :=
    ((computable_evalCapPair c).computableIn.comp
      (((horacle.pair hs.computableIn).pair hh.computableIn).pair
        (Computable.list_length.comp hh).computableIn)).of_eq fun _ ↦ rfl
  have hpow : Computable (fun q : (ℕ × List Bool) × ℕ ↦ (2 : ℚ) ^ q.1.1) :=
    (computable_rat_pow.comp (Computable.const (2 : ℚ)) hm).of_eq fun _ ↦ rfl
  have hlt : ComputableIn {seqOracle O} (fun q : (ℕ × List Bool) × ℕ ↦
      decide ((2 : ℚ) ^ q.1.1 <
        (evalCapPair c (oraclePrefix O q.2.unpair.2) q.2.unpair.2
          ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD [])
          ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []).length).2)) :=
    (computablePred_rat_lt.decide.computableIn.comp
      (hpow.computableIn.pair (Primrec.snd.to_comp.computableIn.comp hres))).of_eq fun _ ↦ rfl
  exact (Primrec.and.to_comp.computableIn.comp
    ((Primrec.and.to_comp.computableIn.comp
      (hnodup.computableIn.pair (Primrec.fst.to_comp.computableIn.comp hres))).pair hlt)).of_eq
    fun _ ↦ rfl

/-- **Martin-Löf randomness implies Kolmogorov–Loveland randomness**: for every oracle
`O : ℕ → Bool` and sequence `X : ℕ → Bool`, `IsMartinLofRandomIn O X → IsKLRandomIn O X`
($\mathrm{MLR}^O \subseteq \mathrm{KLR}^O$). -/
theorem IsMartinLofRandomIn.isKLRandomIn {O X : ℕ → Bool}
    (hX : IsMartinLofRandomIn O X) : IsKLRandomIn O X := by
  rintro ⟨B, hB, hS⟩
  obtain ⟨c, hc⟩ := exists_code_for_strategy hB.recursiveIn
  let H : ℕ → Set (List (ℕ × Bool)) := fun m ↦
    {h : List (ℕ × Bool) | IsScanHistory h ∧ ∃ cap ∈ realizedCapital B h, (2 : ℚ) ^ m < cap}
  let V : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ h ∈ H m, scanCylinder h
  have hVce : IsUniformCEOpenSeqIn O V := by
    let P (p : ℕ × List Bool) (code : ℕ) : Prop :=
      let h := (Encodable.decode (α := List (ℕ × Bool)) code.unpair.1).getD []
      let s := code.unpair.2
      evalCapAbovePow c (oraclePrefix O s) s p.1 h = true ∧ p.2 ∈ constrainedWords h
    have hP1 : ComputablePredIn {seqOracle O}
        (fun q : (ℕ × List Bool) × ℕ ↦
          evalCapAbovePow c (oraclePrefix O q.2.unpair.2) q.2.unpair.2 q.1.1
            ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []) = true) :=
      computablePredIn_iff.mpr ⟨_, computableIn_evalCapAbovePow c O, fun _ ↦ Iff.rfl⟩
    have hdecH : Computable (fun q : (ℕ × List Bool) × ℕ ↦
        (Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD []) :=
      (Primrec.option_getD_default.comp
        (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
    have hmemCW : Primrec (fun p : List (ℕ × Bool) × List Bool ↦
        decide (p.2 ∈ constrainedWords p.1)) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp
        (primrec_constrainedWords.comp Primrec.fst) Primrec.snd).decide.of_eq
        fun ⟨cs, τ⟩ ↦ by simp
    have hP2 : ComputablePredIn {seqOracle O}
        (fun q : (ℕ × List Bool) × ℕ ↦
          q.1.2 ∈ constrainedWords
            ((Encodable.decode (α := List (ℕ × Bool)) q.2.unpair.1).getD [])) :=
      computablePredIn_iff.mpr ⟨_,
        (hmemCW.to_comp.comp (hdecH.pair (Primrec.snd.comp Primrec.fst).to_comp)).computableIn,
        fun _ ↦ by simp⟩
    have hPand : REPredIn {seqOracle O} (fun q : (ℕ × List Bool) × ℕ ↦ P q.1 q.2) :=
      (hP1.and hP2).rePredIn
    have hPex : REPredIn {seqOracle O} (fun p : ℕ × List Bool ↦ ∃ code, P p code) := by
      rw [← coe_seqNatOracle O] at hPand ⊢
      exact hPand.exists_nat
    refine isUniformCEOpenSeqIn_iff.mpr ⟨fun p ↦ ∃ code, P p code, hPex, fun m ↦ ?_⟩
    ext Y
    simp only [V, H, scanCylinder_eq_biUnion_constrainedWords, Set.mem_iUnion, exists_prop,
      Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨h, ⟨hhval, cap, hcap, hlt⟩, τ, hτ, hYτ⟩
      obtain ⟨s, hs⟩ := (mem_realizedCapital_iff_exists_evalCapPair hc h cap).mp hcap
      refine ⟨τ, ⟨Nat.pair (Encodable.encode h) s, ?_, ?_⟩, hYτ⟩
      · simp [evalCapAbovePow, nodupNatBool_eq_true_iff, isScanHistory_iff.mp hhval, hs, hlt]
      · simpa using hτ
    · rintro ⟨τ, ⟨code, hcap, hτ⟩, hYτ⟩
      set h := (Encodable.decode (α := List (ℕ × Bool)) code.unpair.1).getD []
      set s := code.unpair.2
      simp only [evalCapAbovePow, Bool.and_eq_true, nodupNatBool_eq_true_iff,
        ← isScanHistory_iff, decide_eq_true_eq] at hcap
      rcases hcap with ⟨⟨hhval, hok⟩, hlt⟩
      have hev : evalCapPair c (oraclePrefix O s) s h h.length =
          (true, (evalCapPair c (oraclePrefix O s) s h h.length).2) :=
        Prod.ext hok rfl
      exact ⟨h, ⟨hhval, _,
        (mem_realizedCapital_iff_exists_evalCapPair hc h _).mpr ⟨s, hev⟩, hlt⟩,
        τ, hτ, hYτ⟩
  have hVmeas : ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    let M : Set (List (ℕ × Bool)) := minimalPrefixes (H m)
    have hVEq : V m = ⋃ h ∈ M, scanCylinder h := by
      refine Set.Subset.antisymm ?_
        (Set.biUnion_mono (minimalPrefixes_subset (H m)) fun _ _ ↦ subset_rfl)
      intro Y hY
      rcases Set.mem_iUnion₂.mp hY with ⟨h, hh, hYh⟩
      obtain ⟨h₀, hh₀, hpre⟩ := exists_mem_minimalPrefixes_isPrefix hh
      exact Set.mem_iUnion₂.mpr ⟨h₀, hh₀, List.IsPrefix.scanCylinder_subset hpre hYh⟩
    have hMcount : M.Countable := Set.Countable.mono (Set.subset_univ M) Set.countable_univ
    rw [hVEq]
    calc fairCoinMeasure (⋃ h ∈ M, scanCylinder h)
        ≤ ∑' h : M, fairCoinMeasure (scanCylinder (h : List (ℕ × Bool))) :=
          MeasureTheory.measure_biUnion_le fairCoinMeasure hMcount scanCylinder
      _ = ∑' h : M, (2 : ℝ≥0∞)⁻¹ ^ (h : List (ℕ × Bool)).length := by
          congr 1; funext h
          exact fairCoinMeasure_scanCylinder (minimalPrefixes_subset (H m) h.2).1
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
          tsum_ennreal_two_inv_pow_le_of_isPrefixFree hB (isPrefixFree_minimalPrefixes (H m))
            (fun h hh ↦ minimalPrefixes_subset (H m) hh)
  have hmem : X ∈ ⋂ m : ℕ, V m := by
    refine Set.mem_iInter.mpr fun m ↦ ?_
    obtain ⟨k, h, cap, hk, hlt⟩ := (succeedsKL_iff_exists_two_pow.mp hS) m
    obtain ⟨_, hcyl, hcap⟩ := mem_klPlay_iff.mp hk
    exact Set.mem_iUnion₂.mpr
      ⟨h, ⟨isScanHistory_of_mem_klPlay hB hk, cap, hcap, hlt⟩, hcyl⟩
  exact (isMartinLofRandomIn_iff.mp hX V (isMartinLofTestIn_iff.mpr ⟨hVce, hVmeas⟩)) hmem

/-- **Unrelativized Martin-Löf randomness implies Kolmogorov–Loveland randomness**
($\mathrm{MLR} \subseteq \mathrm{KLR}$). -/
theorem IsMartinLofRandom.isKLRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) : IsKLRandom X :=
  (isMartinLofRandomIn_const_false_iff.mpr hX).isKLRandomIn

/-- No `O`-computable sequence `X : ℕ → Bool` is `O`-Kolmogorov–Loveland random. -/
theorem not_isKLRandomIn_of_computableIn {O X : ℕ → Bool}
    (hX : ComputableIn {seqOracle O} X) : ¬ IsKLRandomIn O X := by
  intro hkl
  let stratFun : List (ℕ × Bool) → ℕ × ℚ := fun h ↦
    let n := if h.map Prod.fst = List.range h.length then h.length else constraintBound h
    (n, if X n then 0 else 1)
  have hqComp : ComputableIn {seqOracle O} (fun h : List (ℕ × Bool) ↦
      if X (if h.map Prod.fst = List.range h.length then h.length else constraintBound h)
      then (0 : ℚ) else 1) :=
    computableIn_cond (hX.comp computable_klNextIndex.computableIn)
      (ComputableIn.const (0 : ℚ)) (ComputableIn.const (1 : ℚ))
  let B : List (ℕ × Bool) →. (ℕ × ℚ) := fun h ↦ Part.some (stratFun h)
  have hB : IsKLBetStrategyIn O B := by
    refine ⟨(computable_klNextIndex.computableIn.pair hqComp).of_eq fun _ ↦ rfl,
      fun h n q _ hnq ↦ ?_⟩
    rw [Part.mem_some_iff] at hnq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnq.symm
    refine ⟨klNextIndex_not_mem h, ?_⟩
    cases X _ <;> norm_num
  have hplay : ∀ k : ℕ,
      ((List.range k).map (fun i ↦ (i, X i)), (2 : ℚ) ^ k) ∈ klPlay B X k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mem_klPlay_succ_iff]
      let h := (List.range k).map (fun i ↦ (i, X i))
      have hfst : h.map Prod.fst = List.range k := by
        simp [h, List.map_map, Function.comp_def]
      have hlen : h.length = k := by simp [h]
      let qk : ℚ := if X k then 0 else 1
      have hBmem : (k, qk) ∈ B h := by
        have hmem : stratFun h ∈ B h := Part.mem_some _
        have hstep : stratFun h = (k, qk) := by simp [stratFun, qk, hfst, hlen]
        exact hstep ▸ hmem
      refine ⟨h, (2 : ℚ) ^ k, k, qk, ih, hBmem, ?_, ?_⟩
      · simp [h, List.range_succ]
      · dsimp only [qk]; cases hXk : X k <;> simp [klStepFactor, pow_succ, mul_comm]
  refine hkl ⟨B, hB, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_two_pow_gt_rat M
  exact ⟨k, (List.range k).map (fun i ↦ (i, X i)), (2 : ℚ) ^ k, hplay k, hk⟩

/-- No oracle `O : ℕ → Bool` is `O`-Kolmogorov–Loveland random. -/
theorem not_isKLRandomIn_self (O : ℕ → Bool) : ¬ IsKLRandomIn O O :=
  not_isKLRandomIn_of_computableIn (computableIn_self O)

/-- Existence witness: for every oracle `O : ℕ → Bool`, there exists an `O`-KL random sequence. -/
theorem exists_isKLRandomIn (O : ℕ → Bool) : ∃ X : ℕ → Bool, IsKLRandomIn O X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandomIn O; ⟨X, hX.isKLRandomIn⟩

/-- Separation witness: for every oracle `O : ℕ → Bool`, there exists a sequence that is not
`O`-KL random. -/
theorem exists_not_isKLRandomIn (O : ℕ → Bool) : ∃ X : ℕ → Bool, ¬ IsKLRandomIn O X :=
  ⟨O, not_isKLRandomIn_self O⟩

/-- No `O`-computable sequence `X : ℕ → Bool` is `O`-computably random. -/
theorem not_isComputableRandomIn_of_computableIn {O X : ℕ → Bool}
    (hX : ComputableIn {seqOracle O} X) : ¬ IsComputableRandomIn O X := by
  intro hcr
  have hprefComp : ComputableIn {seqOracle O} (prefixWord X) := computableIn_prefixWord hX
  let d : List Bool → ℚ := fun σ ↦
    if σ == prefixWord X σ.length then (2 : ℚ) ^ σ.length else 0
  have hdComp : ComputableIn {seqOracle O} d := by
    have hguard : ComputableIn {seqOracle O}
        (fun σ : List Bool ↦ σ == prefixWord X σ.length) :=
      ((PrimrecRel.decide Primrec.eq).to_comp.computableIn.comp (ComputableIn.id.pair
        (hprefComp.comp Primrec.list_length.to_comp.computableIn))).of_eq fun σ ↦
        congr_arg Part.some <| by
          dsimp only [id]; by_cases hEq : σ = prefixWord X σ.length
          · rw [decide_eq_true hEq, beq_iff_eq.mpr hEq]
          · rw [decide_eq_false hEq, beq_eq_false_iff_ne.mpr hEq]
    have hpow : ComputableIn {seqOracle O} (fun σ : List Bool ↦ (2 : ℚ) ^ σ.length) :=
      (computable_rat_pow.computableIn.comp
        ((ComputableIn.const (2 : ℚ)).pair Primrec.list_length.to_comp.computableIn)).of_eq
        fun _ ↦ rfl
    exact (computableIn_cond hguard hpow (ComputableIn.const (0 : ℚ))).of_eq fun _ ↦ rfl
  have hdMart : IsRationalMartingale d := by
    refine ⟨fun σ ↦ by dsimp only [d]; split_ifs <;> positivity, fun σ ↦ ?_⟩
    by_cases hS : σ = prefixWord X σ.length
    · have hdS : d σ = (2 : ℚ) ^ σ.length := by simp only [d, beq_iff_eq]; exact ite_eq_left hS
      have hchild : ∀ b : Bool,
          d (σ ++ [b]) = if b = X σ.length then (2 : ℚ) ^ (σ.length + 1) else 0 := fun b ↦ by
        have hlen : (σ ++ [b]).length = σ.length + 1 := by simp
        simp only [d, beq_iff_eq, hlen, prefixWord_succ, ← hS, List.append_cancel_left_eq,
          List.cons.injEq, and_true]
      rw [hdS, hchild false, hchild true]
      cases X σ.length <;> simp [pow_succ] <;> ring
    · have hdS : d σ = 0 := by simp only [d, beq_iff_eq]; exact ite_eq_right hS
      have hne : ∀ b : Bool, σ ++ [b] ≠ prefixWord X (σ ++ [b]).length := fun b hcat ↦ by
        rw [List.length_append, List.length_singleton, prefixWord_succ] at hcat
        exact hS (List.append_inj_left' hcat rfl)
      have hZero : ∀ b : Bool, d (σ ++ [b]) = 0 := fun b ↦ by
        simp only [d, beq_iff_eq]; exact ite_eq_right (hne b)
      rw [hdS, hZero false, hZero true]; ring
  refine hcr ⟨d, hdComp, hdMart, fun M ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_two_pow_gt_rat M
  exact ⟨n, by simpa [d] using hn⟩

/-- Existence witness: for every oracle `O : ℕ → Bool`, there exists an `O`-computably random
sequence. -/
theorem exists_isComputableRandomIn (O : ℕ → Bool) : ∃ X : ℕ → Bool, IsComputableRandomIn O X :=
  let ⟨X, hX⟩ := exists_isKLRandomIn O; ⟨X, hX.isComputableRandomIn⟩

/-- Separation witness: for every oracle `O : ℕ → Bool`, there exists a sequence that is not
`O`-computably random. -/
theorem exists_not_isComputableRandomIn (O : ℕ → Bool) :
    ∃ X : ℕ → Bool, ¬ IsComputableRandomIn O X :=
  ⟨O, not_isComputableRandomIn_of_computableIn (computableIn_self O)⟩

end RealizedCapitalAndMLRInclusion

end PaperLib.Computability
