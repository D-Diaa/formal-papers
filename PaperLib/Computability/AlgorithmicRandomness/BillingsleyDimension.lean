module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.WordComplexity
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Computability.AlgorithmicRandomness.Schnorr
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import TauCeti.Computability.RE

/-!
# Effective Sequence Classes, Computable and Bernoulli Measures, and Billingsley Dimension

This module develops the topological, measure-theoretic, and Kolmogorov-complexity theory of
effective Hausdorff, strong (packing), and Billingsley dimensions on symbolic sequence spaces
`ℕ → α` and finite-alphabet Cantor spaces `ℕ → Fin m`:

- Downward-closed prefix trees `PaperLib.Computability.IsPrefixWordTree` and closed path spaces
  `PaperLib.Computability.treePaths`, König's compactness dichotomy over finite alphabets,
  effectively open ($\Sigma^0_1$) and effectively closed ($\Pi^0_1$) sequence classes
  (`PaperLib.Computability.IsEffectivelyOpenSeqSet`,
  `PaperLib.Computability.IsEffectivelyClosedSeqSet`), the computable-tree characterization of
  $\Pi^0_1$ classes and König sharpness for `∅`, and total Turing functionals
  `PaperLib.Computability.IsTotalTuringFunctional` via `Computability.evalWordMachine`.
- Multiplicative Bernoulli sequence measures `PaperLib.Computability.IsBernoulliSeqMeasure`,
  infinite product realizations `PaperLib.Computability.bernoulliSeqMeasure` from `PMF α` with
  finite discrete uniqueness, computable sequence probability measures
  `PaperLib.Computability.IsComputableSeqMeasure`, and the uniform Bernoulli measure
  `PaperLib.Computability.uniformFinSeqMeasure` on `ℕ → Fin m`.
- Quotient perturbation invariance (`PaperLib.Computability.liminf_div_eq_of_abs_sub_le`,
  `PaperLib.Computability.limsup_div_eq_of_abs_sub_le`), Mayordomo's effective Hausdorff and strong
  dimensions (`PaperLib.Computability.effectiveDim`, `PaperLib.Computability.effectiveStrongDim`)
  and Lutz–Mayordomo effective Billingsley dimensions (`PaperLib.Computability.billingsleyDim`,
  `PaperLib.Computability.billingsleyStrongDim`) with `ℝ≥0∞` companions, filter boundedness and
  `toReal` bridges, universal bounds $0 \le \dim(x) \le \mathrm{Dim}(x) \le 1$ ($m \ge 2$),
  coincidence for `uniformFinSeqMeasure`, dimension `0` of computable sequences, and dimension `1`
  of Martin-Löf random binary sequences.

## Main declarations

- `PaperLib.Computability.IsPrefixWordTree`, `PaperLib.Computability.treePaths`,
  `PaperLib.Computability.IsEffectivelyOpenSeqSet`,
  `PaperLib.Computability.IsEffectivelyClosedSeqSet`,
  `PaperLib.Computability.isEffectivelyClosedSeqSet_iff_exists_computable_tree`,
  `PaperLib.Computability.IsTotalTuringFunctional`: prefix trees, $\Sigma^0_1$/$\Pi^0_1$ classes,
  computable tree representations, König sharpness, and total Turing functionals.
- `PaperLib.Computability.IsBernoulliSeqMeasure`, `PaperLib.Computability.bernoulliSeqMeasure`,
  `PaperLib.Computability.IsComputableSeqMeasure`, `PaperLib.Computability.uniformFinSeqMeasure`:
  Bernoulli and computable probability measures on sequence spaces.
- `PaperLib.Computability.liminf_div_eq_of_abs_sub_le`,
  `PaperLib.Computability.limsup_div_eq_of_abs_sub_le`,
  `PaperLib.Computability.effectiveDim`, `PaperLib.Computability.effectiveStrongDim`,
  `PaperLib.Computability.effectiveDimENNReal`,
  `PaperLib.Computability.effectiveStrongDimENNReal`,
  `PaperLib.Computability.billingsleyDim`, `PaperLib.Computability.billingsleyStrongDim`,
  `PaperLib.Computability.billingsleyDimENNReal`,
  `PaperLib.Computability.billingsleyStrongDimENNReal`: effective and Billingsley Hausdorff and
  strong dimensions in `ℝ` and `ℝ≥0∞`, boundedness and `toReal` bridges, unit-interval bounds,
  uniform-measure coincidence, and computable/random extremal witnesses.

## References

- Patrick Billingsley (1960), *"Hausdorff dimension in probability theory"*, *Illinois Journal of
  Mathematics* 4, 187–209, DOI `10.1215/ijm/1255455863`.
- Elvira Mayordomo (2002), *"A Kolmogorov complexity characterization of constructive Hausdorff
  dimension"*, *Information Processing Letters* 84(1), 1–3, DOI `10.1016/s0020-0190(02)00343-5`.
- Jack H. Lutz (2003), *"The dimensions of individual strings and sequences"*, *Information and
  Computation* 187(1), 49–79, DOI `10.1016/s0890-5401(03)00187-1`.
- Klaus Weihrauch (2000), *Computable Analysis: An Introduction*, Springer, ISBN
  `978-3-540-66817-6`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, DOI `10.1093/acprof:oso/9780199230761.001.0001`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Springer, ISBN `978-0-387-95567-4`.
-/

open Computability Encodable Computable Filter Topology MeasureTheory
open scoped ENNReal

public section

namespace PaperLib.Computability

section TreesClassesAndFunctionals

private lemma exists_code_eval_dom_iff {γ : Type*} [Primcodable γ] {W : Set γ}
    (hW : REPred (· ∈ W)) :
    ∃ c : Nat.Partrec.Code, ∀ u : γ, (c.eval (encode u)).Dom ↔ u ∈ W := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  refine ⟨c, fun u ↦ ?_⟩
  have hc' := congr_fun hc (encode u)
  simp only [encodek, Part.coe_some, Part.bind_some] at hc'
  rw [hc']; simp [Part.assert]

/-- A subset `T : Set (List α)` of finite words is a downward-closed prefix tree if `u <+: v` and
`v ∈ T` imply `u ∈ T`. -/
@[expose] def IsPrefixWordTree {α : Type*} (T : Set (List α)) : Prop :=
  ∀ ⦃u v : List α⦄, u <+: v → v ∈ T → u ∈ T

lemma isPrefixWordTree_def {α : Type*} (T : Set (List α)) :
    IsPrefixWordTree T = ∀ ⦃u v : List α⦄, u <+: v → v ∈ T → u ∈ T := rfl

@[grind =] lemma isPrefixWordTree_iff {α : Type*} {T : Set (List α)} :
    IsPrefixWordTree T ↔ ∀ ⦃u v : List α⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- Infinite path space $[T] \subseteq \alpha^{\mathbb{N}}$ of `T : Set (List α)`, consisting of
all sequences `x : ℕ → α` with `prefixWord x n ∈ T` for all `n : ℕ`. -/
@[expose] def treePaths {α : Type*} (T : Set (List α)) : Set (ℕ → α) :=
  {x : ℕ → α | ∀ n : ℕ, prefixWord x n ∈ T}

lemma treePaths_def {α : Type*} (T : Set (List α)) :
    treePaths T = {x : ℕ → α | ∀ n : ℕ, prefixWord x n ∈ T} := rfl

@[grind =] lemma mem_treePaths_iff {α : Type*} {T : Set (List α)} {x : ℕ → α} :
    x ∈ treePaths T ↔ ∀ n : ℕ, prefixWord x n ∈ T := Iff.rfl

/-- Over a discrete topological alphabet `α`, `treePaths T` is closed in `ℕ → α`. -/
theorem isClosed_treePaths {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (T : Set (List α)) : IsClosed (treePaths T) := by
  have heq : treePaths T = ⋂ n : ℕ, {x : ℕ → α | List.ofFn (fun i : Fin n ↦ x i) ∈ T} := by
    ext x; simp [mem_treePaths_iff, prefixWord_def]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (fun (x : ℕ → α) (i : Fin n) ↦ x i) :=
    continuous_pi fun i ↦ continuous_apply (i : ℕ)
  exact (isClosed_discrete {f : Fin n → α | List.ofFn f ∈ T}).preimage hcont

/-- Over a compact discrete alphabet `α`, `treePaths T` is compact in `ℕ → α`. -/
theorem isCompact_treePaths {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [CompactSpace α]
    (T : Set (List α)) : IsCompact (treePaths T) :=
  (isClosed_treePaths T).isCompact

/-- König's lemma over any finite alphabet `α`: for a downward-closed prefix tree
`T : Set (List α)`, `(treePaths T).Nonempty` holds iff `T` is infinite. -/
theorem IsPrefixWordTree.nonempty_treePaths_iff_infinite {α : Type*} [Finite α]
    {T : Set (List α)} (hT : IsPrefixWordTree T) :
    (treePaths T).Nonempty ↔ T.Infinite := by
  refine ⟨fun ⟨x, hx⟩ ↦ Set.infinite_of_injective_forall_mem
    (fun m n hmn ↦ by simpa using congr_arg List.length hmn) (mem_treePaths_iff.mp hx),
    fun hinf ↦ ?_⟩
  classical
  let Ext (u : List α) : Prop := {v ∈ T | u <+: v}.Infinite
  have hbranch : ∀ u : List α, Ext u → ∃ a : α, Ext (u ++ [a]) := fun u hu ↦ by
    by_contra hnone; push Not at hnone
    have hfin : (insert u (⋃ a : α, {v ∈ T | (u ++ [a]) <+: v})).Finite :=
      (Set.finite_iUnion fun a ↦ Set.not_infinite.mp (hnone a)).insert u
    refine hu (hfin.subset ?_)
    rintro v ⟨hvT, ⟨r, rfl⟩⟩
    rcases r with _ | ⟨a, r'⟩
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨a, hvT, r', by simp⟩)
  have hroot : Ext [] := by simpa [Ext] using hinf
  let nextSym (u : {w : List α // Ext w}) : α := Classical.choose (hbranch u.1 u.2)
  let nextNode (u : {w : List α // Ext w}) : {w : List α // Ext w} :=
    ⟨u.1 ++ [nextSym u], Classical.choose_spec (hbranch u.1 u.2)⟩
  let nodeSeq (n : ℕ) : {w : List α // Ext w} := nextNode^[n] ⟨[], hroot⟩
  let x (n : ℕ) : α := nextSym (nodeSeq n)
  have hpref (n : ℕ) : prefixWord x n = (nodeSeq n).1 := by
    induction n with
    | zero => simp [nodeSeq]
    | succ n ih =>
      rw [prefixWord_succ, ih]
      dsimp only [nodeSeq, x, nextNode]; rw [Function.iterate_succ_apply']
  refine ⟨x, mem_treePaths_iff.mpr fun n ↦ ?_⟩
  rw [hpref]; obtain ⟨v, hvT, huv⟩ := (nodeSeq n).2.nonempty; exact hT huv hvT

/-- Levelwise König equivalence over a finite alphabet `α`: `(treePaths T).Nonempty` holds iff `T`
contains a word of every length `n : ℕ`. -/
theorem IsPrefixWordTree.nonempty_treePaths_iff_forall_length {α : Type*} [Finite α]
    {T : Set (List α)} (hT : IsPrefixWordTree T) :
    (treePaths T).Nonempty ↔ ∀ n : ℕ, ∃ w ∈ T, w.length = n := by
  refine ⟨fun ⟨x, hx⟩ n ↦ ⟨prefixWord x n, hx n, length_prefixWord x n⟩, fun hall ↦ ?_⟩
  rw [hT.nonempty_treePaths_iff_infinite]
  choose w hwT hwlen using hall
  refine Set.infinite_of_injective_forall_mem (fun m n hmn ↦ ?_) hwT
  have h := congr_arg List.length hmn; rwa [hwlen m, hwlen n] at h

/-- A sequence set `S : Set (ℕ → α)` is effectively open ($\Sigma^0_1$) if it is the union of word
cylinders over a c.e. set `W : Set (List α)`. -/
@[expose] def IsEffectivelyOpenSeqSet {α : Type*} [Primcodable α] (S : Set (ℕ → α)) : Prop :=
  ∃ W : Set (List α), REPred (· ∈ W) ∧ S = ⋃ σ ∈ W, PiNat.wordCylinder σ

lemma isEffectivelyOpenSeqSet_def {α : Type*} [Primcodable α] (S : Set (ℕ → α)) :
    IsEffectivelyOpenSeqSet S =
      (∃ W : Set (List α), REPred (· ∈ W) ∧ S = ⋃ σ ∈ W, PiNat.wordCylinder σ) := rfl

@[grind =] lemma isEffectivelyOpenSeqSet_iff {α : Type*} [Primcodable α] {S : Set (ℕ → α)} :
    IsEffectivelyOpenSeqSet S ↔
      ∃ W : Set (List α), REPred (· ∈ W) ∧ S = ⋃ σ ∈ W, PiNat.wordCylinder σ := Iff.rfl

/-- Equivalence between c.e.-word-set and computable-sequence presentations of
`PaperLib.Computability.IsEffectivelyOpenSeqSet`. -/
theorem isEffectivelyOpenSeqSet_iff_exists_computable {α : Type*} [Primcodable α]
    {S : Set (ℕ → α)} :
    IsEffectivelyOpenSeqSet S ↔
      ∃ f : ℕ → List α, Computable f ∧ (S = ∅ ∨ S = ⋃ i : ℕ, PiNat.wordCylinder (f i)) := by
  refine ⟨fun ⟨W, hW, hS⟩ ↦ ?_, fun ⟨f, hf, hS⟩ ↦ ?_⟩
  · by_cases hemp : W = ∅
    · exact ⟨fun _ ↦ [], Computable.const [], Or.inl (by simp [hS, hemp])⟩
    · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨c, hc⟩ := exists_code_eval_dom_iff hW
      let f : ℕ → List α := fun s ↦
        match decode (α := List α) s.unpair.2 with
        | none => w₀
        | some w => if (c.evaln s.unpair.1 (encode w)).isSome then w else w₀
      have hf_prim : Primrec f := by
        have hdec : Primrec (fun s : ℕ ↦ decode (α := List α) s.unpair.2) :=
          Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)
        have hw : Primrec (fun s : ℕ ↦ (decode (α := List α) s.unpair.2).getD w₀) :=
          Primrec.option_getD.comp hdec (Primrec.const w₀)
        have hev : Primrec (fun s : ℕ ↦
            c.evaln s.unpair.1 (encode ((decode (α := List α) s.unpair.2).getD w₀))) :=
          Nat.Partrec.Code.primrec_evaln.comp
            (((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
              (Primrec.encode.comp hw))
        have hcond : PrimrecPred (fun s : ℕ ↦
            (decode (α := List α) s.unpair.2).isSome = true ∧
              (c.evaln s.unpair.1
                (encode ((decode (α := List α) s.unpair.2).getD w₀))).isSome = true) :=
          (Primrec.eq.comp (Primrec.option_isSome.comp hdec) (Primrec.const true)).and
            (Primrec.eq.comp (Primrec.option_isSome.comp hev) (Primrec.const true))
        refine (Primrec.ite hcond hw (Primrec.const w₀)).of_eq fun s ↦ ?_
        dsimp only [f]; rcases decode (α := List α) s.unpair.2 with _ | w <;> simp
      have hrange : Set.range f = W := by
        ext w; refine ⟨?_, fun hwW ↦ ?_⟩
        · rintro ⟨s, rfl⟩; dsimp only [f]
          rcases decode (α := List α) s.unpair.2 with _ | u
          · exact hw₀
          · dsimp only; split_ifs with hev
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hev
              exact (hc u).mp (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
            · exact hw₀
        · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hc w).mpr hwW)
          obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
          exact ⟨Nat.pair k (encode w), by simp [f, Option.isSome_iff_exists.mpr ⟨v, hk⟩]⟩
      exact ⟨f, hf_prim.to_comp, Or.inr (by rw [hS, ← hrange, Set.biUnion_range])⟩
  · rcases hS with rfl | rfl
    · exact ⟨∅, (Partrec.none : Partrec (fun _ : List α ↦ (Part.none : Part Unit))).dom_re.of_eq
        fun _ ↦ by simp, by simp⟩
    · rcases Primrec.eq (α := List α) with ⟨hdec, hpeq⟩
      have hpred : ComputablePred (fun wi : List α × ℕ ↦ f wi.2 = wi.1) :=
        ⟨fun wi ↦ hdec (f wi.2, wi.1), hpeq.to_comp.comp ((hf.comp snd).pair fst)⟩
      exact ⟨Set.range f, (ComputablePred.rePred_exists hpred).of_eq fun _ ↦ Iff.rfl,
        Set.biUnion_range.symm⟩

/-- A sequence set `P : Set (ℕ → α)` is effectively closed ($\Pi^0_1$) if `Pᶜ` is effectively
open. -/
@[expose] def IsEffectivelyClosedSeqSet {α : Type*} [Primcodable α] (P : Set (ℕ → α)) : Prop :=
  IsEffectivelyOpenSeqSet Pᶜ

lemma isEffectivelyClosedSeqSet_def {α : Type*} [Primcodable α] (P : Set (ℕ → α)) :
    IsEffectivelyClosedSeqSet P = IsEffectivelyOpenSeqSet Pᶜ := rfl

@[simp, grind =] lemma isEffectivelyClosedSeqSet_iff {α : Type*} [Primcodable α]
    {P : Set (ℕ → α)} : IsEffectivelyClosedSeqSet P ↔ IsEffectivelyOpenSeqSet Pᶜ := Iff.rfl

/-- Computable-tree characterization of $\Pi^0_1$ classes: `P : Set (ℕ → α)` is effectively closed
iff `P = treePaths T` for a computable downward-closed prefix tree `T : Set (List α)`. -/
theorem isEffectivelyClosedSeqSet_iff_exists_computable_tree {α : Type*} [Primcodable α]
    {P : Set (ℕ → α)} :
    IsEffectivelyClosedSeqSet P ↔
      ∃ T : Set (List α), ComputablePred (· ∈ T) ∧ IsPrefixWordTree T ∧ P = treePaths T := by
  refine ⟨fun ⟨W, hW, hPc⟩ ↦ ?_, fun ⟨T, hT_comp, _, hP⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_code_eval_dom_iff hW
    let T : Set (List α) :=
      {τ : List α | ∀ j ≤ τ.length, (c.evaln τ.length (encode (τ.take j))).isSome = false}
    have hT_prim : PrimrecPred (· ∈ T) := by
      have hev : Primrec (fun jτ : ℕ × List α ↦
          c.evaln jτ.2.length (encode (jτ.2.take jτ.1))) :=
        Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.list_length.comp Primrec.snd).pair (Primrec.const c)).pair
            (Primrec.encode.comp (Primrec.list_take.comp Primrec.fst Primrec.snd)))
      have hR : PrimrecRel (fun (j : ℕ) (τ : List α) ↦
          (c.evaln τ.length (encode (τ.take j))).isSome = false) :=
        Primrec.eq.comp (Primrec.option_isSome.comp hev) (Primrec.const false)
      exact ((PrimrecRel.forall_mem_list hR).comp
        (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) Primrec.id).of_eq
        fun τ ↦ by simp [T]
    have hT_tree : IsPrefixWordTree T := fun τ₀ τ hpref hτ j hj ↦ by
      have htake : τ₀.take j = τ.take j := by
        rcases hpref with ⟨r, rfl⟩; exact (List.take_append_of_le_length hj).symm
      have hfalse := hτ j (hj.trans hpref.length_le)
      rw [htake]
      by_contra hne
      have hsome : (c.evaln τ₀.length (encode (τ.take j))).isSome = true := by
        cases h : (c.evaln τ₀.length (encode (τ.take j))).isSome <;> simp_all
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      have hv' := Nat.Partrec.Code.evaln_mono hpref.length_le hv
      rw [hv'] at hfalse; simp at hfalse
    refine ⟨T, hT_prim.computablePred, hT_tree, ?_⟩
    ext x
    rw [← not_iff_not, ← Set.mem_compl_iff, hPc, mem_treePaths_iff]
    push Not; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨σ, hσW, hxσ⟩ ↦ ?_, fun ⟨n, hnT⟩ ↦ ?_⟩
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hc σ).mpr hσW)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      refine ⟨max σ.length k, fun hmem ↦ ?_⟩
      have hfalse := hmem σ.length (by rw [length_prefixWord]; exact le_max_left _ _)
      rw [length_prefixWord, take_prefixWord x (le_max_left _ _),
        mem_wordCylinder_iff_prefixWord.mp hxσ,
        Nat.Partrec.Code.evaln_mono (le_max_right σ.length k) hk] at hfalse
      simp at hfalse
    · simp only [T, Set.mem_ofPred_eq, not_forall, length_prefixWord] at hnT
      obtain ⟨j, hj, hnot⟩ := hnT
      have hsome : (c.evaln n (encode ((prefixWord x n).take j))).isSome = true := by
        cases h : (c.evaln n (encode ((prefixWord x n).take j))).isSome <;> simp_all
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      rw [take_prefixWord x hj] at hv
      exact ⟨prefixWord x j,
        (hc _).mp (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩),
        prefixWord_self_mem_wordCylinder x j⟩
  · refine ⟨Tᶜ, hT_comp.not.to_re, ?_⟩
    rw [hP]; ext x
    simp only [Set.mem_compl_iff, mem_treePaths_iff, not_forall, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨prefixWord x n, hn, prefixWord_self_mem_wordCylinder x n⟩,
      fun ⟨σ, hσ, hxσ⟩ ↦ ⟨σ.length, by rwa [mem_wordCylinder_iff_prefixWord.mp hxσ]⟩⟩

/-- Every nonempty $\Pi^0_1$ class on `ℕ → Fin k` equals `treePaths T` for an infinite computable
downward-closed prefix tree `T : Set (List (Fin k))`. -/
theorem nonempty_isEffectivelyClosedSeqSet_fin_iff {k : ℕ} {P : Set (ℕ → Fin k)}
    (hne : P.Nonempty) :
    IsEffectivelyClosedSeqSet P ↔
      ∃ T : Set (List (Fin k)),
        ComputablePred (· ∈ T) ∧ IsPrefixWordTree T ∧ T.Infinite ∧ P = treePaths T := by
  rw [isEffectivelyClosedSeqSet_iff_exists_computable_tree]
  exact ⟨fun ⟨T, hTc, hTt, hP⟩ ↦
      ⟨T, hTc, hTt, hTt.nonempty_treePaths_iff_infinite.mp (hP ▸ hne), hP⟩,
    fun ⟨T, hTc, hTt, _, hP⟩ ↦ ⟨T, hTc, hTt, hP⟩⟩

/-- The empty set in `ℕ → α` is effectively closed ($\Pi^0_1$). -/
theorem isEffectivelyClosedSeqSet_empty (α : Type*) [Primcodable α] :
    IsEffectivelyClosedSeqSet (∅ : Set (ℕ → α)) :=
  ⟨{[]}, (Primrec.eq.comp Primrec.id (Primrec.const ([] : List α))).computablePred.to_re, by simp⟩

/-- König sharpness on `ℕ → Fin k`: although `∅` is $\Pi^0_1$, every infinite prefix tree
`T : Set (List (Fin k))` satisfies `treePaths T ≠ ∅`. -/
theorem treePaths_ne_empty_of_infinite {k : ℕ} {T : Set (List (Fin k))}
    (hT : IsPrefixWordTree T) (hinf : T.Infinite) : treePaths T ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp (hT.nonempty_treePaths_iff_infinite.mpr hinf)

/-- Unpruned finite-tree sharpness: the nonempty computable prefix tree `{[]}` has empty path space
`treePaths {[]} = ∅`. -/
theorem treePaths_singleton_nil_eq_empty (k : ℕ) :
    treePaths ({[]} : Set (List (Fin k))) = ∅ := by
  ext x; simp only [mem_treePaths_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_forall]
  exact ⟨1, fun h ↦ by have hlen := congr_arg List.length h; simp at hlen⟩

/-- A map `Φ : (ℕ → α) → (ℕ → β)` is a total Turing functional if some computable prefix-monotone
word machine `φ : List α → List β` computes `Φ` everywhere via `evalWordMachine`. -/
@[expose] def IsTotalTuringFunctional {α β : Type*} [Primcodable α] [Primcodable β]
    (Φ : (ℕ → α) → (ℕ → β)) : Prop :=
  ∃ φ : List α → List β,
    Computable φ ∧ IsPrefixMonotone φ ∧ ∀ x : ℕ → α, evalWordMachine φ x = Part.some (Φ x)

lemma isTotalTuringFunctional_def {α β : Type*} [Primcodable α] [Primcodable β]
    (Φ : (ℕ → α) → (ℕ → β)) :
    IsTotalTuringFunctional Φ =
      (∃ φ : List α → List β,
        Computable φ ∧ IsPrefixMonotone φ ∧
          ∀ x : ℕ → α, evalWordMachine φ x = Part.some (Φ x)) := rfl

@[grind =] lemma isTotalTuringFunctional_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {Φ : (ℕ → α) → (ℕ → β)} :
    IsTotalTuringFunctional Φ ↔
      ∃ φ : List α → List β,
        Computable φ ∧ IsPrefixMonotone φ ∧
          ∀ x : ℕ → α, evalWordMachine φ x = Part.some (Φ x) := Iff.rfl

/-- Characterization of `IsTotalTuringFunctional` by unbounded output prefix lengths and exact
initial-segment agreement `prefixWord (Φ x) |φ(x ↾ r)| = φ (x ↾ r)`. -/
theorem isTotalTuringFunctional_iff_tendsto_prefixWord {α β : Type*} [Primcodable α] [Primcodable β]
    {Φ : (ℕ → α) → (ℕ → β)} :
    IsTotalTuringFunctional Φ ↔
      ∃ φ : List α → List β,
        Computable φ ∧ IsPrefixMonotone φ ∧
          (∀ x : ℕ → α, Tendsto (fun r : ℕ ↦ (φ (prefixWord x r)).length) atTop atTop) ∧
          ∀ (x : ℕ → α) (r : ℕ),
            prefixWord (Φ x) (φ (prefixWord x r)).length = φ (prefixWord x r) := by
  refine ⟨fun ⟨φ, hc, hφ, heval⟩ ↦ ⟨φ, hc, hφ, fun x ↦ ?_, fun x r ↦ ?_⟩,
    fun ⟨φ, hc, hφ, htend, hpfx⟩ ↦ ⟨φ, hc, hφ, fun x ↦ ?_⟩⟩
  · exact hφ.evalWordMachine_dom_iff_tendsto.mp (by rw [heval x]; trivial)
  · have hmem : Φ x ∈ evalWordMachine φ x := by rw [heval x]; exact Part.mem_some _
    exact mem_wordCylinder_iff_prefixWord.mp ((hφ.mem_evalWordMachine_iff.mp hmem).2 r)
  · rw [Part.eq_some_iff, hφ.mem_evalWordMachine_iff]
    exact ⟨fun k ↦ ((htend x).eventually_gt_atTop k).exists,
      fun r ↦ mem_wordCylinder_iff_prefixWord.mpr (hpfx x r)⟩

/-- The identity map on `ℕ → α` is a total Turing functional. -/
theorem IsTotalTuringFunctional.id (α : Type*) [Primcodable α] :
    IsTotalTuringFunctional (_root_.id : (ℕ → α) → (ℕ → α)) :=
  isTotalTuringFunctional_iff_tendsto_prefixWord.mpr
    ⟨_root_.id, Computable.id, IsPrefixMonotone.id,
      fun _ ↦ by simp only [id_eq, length_prefixWord]; exact tendsto_id, fun _ _ ↦ by simp⟩

/-- Total Turing functionals are closed under composition. -/
theorem IsTotalTuringFunctional.comp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {Ψ : (ℕ → β) → (ℕ → γ)} {Φ : (ℕ → α) → (ℕ → β)}
    (hΨ : IsTotalTuringFunctional Ψ) (hΦ : IsTotalTuringFunctional Φ) :
    IsTotalTuringFunctional (Ψ ∘ Φ) := by
  obtain ⟨φ₂, hc₂, hm₂, he₂⟩ := hΨ; obtain ⟨φ₁, hc₁, hm₁, he₁⟩ := hΦ
  refine ⟨φ₂ ∘ φ₁, hc₂.comp hc₁, hm₂.comp hm₁, fun x ↦ ?_⟩
  rw [hm₁.evalWordMachine_comp hm₂]; dsimp only
  rw [he₁ x, Part.bind_some, he₂ (Φ x), Function.comp_apply]

/-- Every total Turing functional `Φ : (ℕ → α) → (ℕ → β)` is continuous when `α` is discrete. -/
theorem IsTotalTuringFunctional.continuous {α β : Type*} [Primcodable α] [Primcodable β]
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β]
    {Φ : (ℕ → α) → (ℕ → β)} (hΦ : IsTotalTuringFunctional Φ) : Continuous Φ := by
  obtain ⟨φ, _, _, htend, hpfx⟩ := isTotalTuringFunctional_iff_tendsto_prefixWord.mp hΦ
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨r, hr⟩ := ((htend x).eventually_gt_atTop k).exists
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(PiNat.isOpen_wordCylinder (prefixWord x r)).mem_nhds
    (prefixWord_self_mem_wordCylinder x r)] with y hy
  have hy_eq : prefixWord y r = prefixWord x r := by
    simpa using mem_wordCylinder_iff_prefixWord.mp hy
  have hcoord : ∀ (z : ℕ → α) (hz : k < (φ (prefixWord z r)).length),
      Φ z k = (φ (prefixWord z r))[k] := fun z hz ↦ by
    have h := congr_arg (fun w ↦ w[k]?) (hpfx z r)
    rwa [List.getElem?_eq_getElem (by simpa [hpfx z r] using hz), List.getElem?_eq_getElem hz,
      Option.some.injEq, getElem_prefixWord] at h
  rw [hcoord y (by simpa [hy_eq] using hr), hcoord x hr]; simp [hy_eq]

/-- Every total Turing functional maps computable sequences to computable sequences. -/
theorem IsTotalTuringFunctional.computable_apply {α β : Type*} [Primcodable α] [Primcodable β]
    {Φ : (ℕ → α) → (ℕ → β)} (hΦ : IsTotalTuringFunctional Φ) {x : ℕ → α} (hx : Computable x) :
    Computable (Φ x) := by
  obtain ⟨φ, hc, _, htend, hpfx⟩ := isTotalTuringFunctional_iff_tendsto_prefixWord.mp hΦ
  have hφx : Computable (fun r : ℕ ↦ φ (prefixWord x r)) := hc.comp (computable_prefixWord hx)
  have hpred : ComputablePred (fun kr : ℕ × ℕ ↦ kr.1 < (φ (prefixWord x kr.2)).length) :=
    Computable.computablePred
      (Primrec.nat_lt.decide.to_comp.comp fst (Computable.list_length.comp (hφx.comp snd)))
  have hex : ∀ k : ℕ, ∃ r : ℕ, k < (φ (prefixWord x r)).length :=
    fun k ↦ ((htend x).eventually_gt_atTop k).exists
  have hfind : Computable (fun k : ℕ ↦ Nat.find (hex k)) := Computable.find hpred hex
  refine Computable.option_some_iff.mp
    ((Computable.list_getElem?.comp (hφx.comp hfind) Computable.id).of_eq fun k ↦ ?_)
  dsimp only [id_eq]
  have hr : k < (φ (prefixWord x (Nat.find (hex k)))).length := Nat.find_spec (hex k)
  have heq := hpfx x (Nat.find (hex k))
  rw [List.getElem?_eq_getElem hr]; congr 1
  have hget := congr_arg (fun w ↦ w[k]?) heq
  rw [List.getElem?_eq_getElem (by simpa [heq] using hr), List.getElem?_eq_getElem hr,
    Option.some.injEq, getElem_prefixWord] at hget
  exact hget.symm

/-- Preimages of $\Sigma^0_1$ classes under total Turing functionals are $\Sigma^0_1$. -/
theorem IsTotalTuringFunctional.preimage_isEffectivelyOpenSeqSet {α β : Type*}
    [Primcodable α] [Primcodable β] {Φ : (ℕ → α) → (ℕ → β)} (hΦ : IsTotalTuringFunctional Φ)
    {U : Set (ℕ → β)} (hU : IsEffectivelyOpenSeqSet U) :
    IsEffectivelyOpenSeqSet (Φ ⁻¹' U) := by
  classical
  obtain ⟨φ, hc, _, htend, hpfx⟩ := isTotalTuringFunctional_iff_tendsto_prefixWord.mp hΦ
  obtain ⟨W, hW, rfl⟩ := hU
  obtain ⟨c, hcode⟩ := exists_code_eval_dom_iff hW
  let W' : Set (List α) := {σ : List α | ∃ τ ∈ W, τ <+: φ σ}
  have hW'_re : REPred (· ∈ W') := by
    let Q (σ : List α) (s : ℕ) : Prop :=
      ∃ τ : List β, decode (α := List β) s.unpair.2 = some τ ∧
        (c.evaln s.unpair.1 (encode τ)).isSome = true ∧ τ <+: φ σ
    have hdec : Computable (fun p : List α × ℕ ↦ decode (α := List β) p.2.unpair.2) :=
      (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to_comp
    have hev : ComputablePred (fun q : (List α × ℕ) × List β ↦
        (c.evaln q.1.2.unpair.1 (encode q.2)).isSome = true) :=
      (Primrec.eq.comp
        (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))).pair
            (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd))))
        (Primrec.const true)).computablePred
    rcases List.primrecRel_isPrefix (α := β) with ⟨hdecP, hpP⟩
    have hpref : ComputablePred (fun q : (List α × ℕ) × List β ↦ q.2 <+: φ q.1.1) :=
      ⟨fun q ↦ hdecP (q.2, φ q.1.1), hpP.to_comp.comp (snd.pair (hc.comp (fst.comp fst)))⟩
    have hstep : ComputablePred (fun p : List α × ℕ ↦ Q p.1 p.2) :=
      ComputablePred.exists_eq_some_and hdec (hev.and hpref)
    refine (ComputablePred.rePred_exists hstep).of_eq fun σ ↦ ?_
    refine ⟨fun ⟨s, τ, _, hsome, hp⟩ ↦ ?_, fun ⟨τ, hτW, hp⟩ ↦ ?_⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨τ, (hcode τ).mp (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩), hp⟩
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hcode τ).mpr hτW)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hv
      exact ⟨Nat.pair k (encode τ), τ, by simp, by simp [Option.isSome_iff_exists.mpr ⟨v, hk⟩], hp⟩
  refine ⟨W', hW'_re, ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, W', Set.mem_ofPred_eq]
  refine ⟨fun ⟨τ, hτW, hxτ⟩ ↦ ?_, fun ⟨σ, ⟨τ, hτW, hpref⟩, hxσ⟩ ↦ ⟨τ, hτW, ?_⟩⟩
  · obtain ⟨r, hr⟩ := ((htend x).eventually_gt_atTop τ.length).exists
    exact ⟨prefixWord x r, ⟨τ, hτW, hpfx x r ▸ (mem_wordCylinder_iff_isPrefix hr.le).mp hxτ⟩,
      prefixWord_self_mem_wordCylinder x r⟩
  · have h1 := hpfx x σ.length
    rw [mem_wordCylinder_iff_prefixWord.mp hxσ] at h1
    exact hpref.wordCylinder_subset (mem_wordCylinder_iff_prefixWord.mpr h1)

/-- Preimages of $\Pi^0_1$ classes under total Turing functionals are $\Pi^0_1$. -/
theorem IsTotalTuringFunctional.preimage_isEffectivelyClosedSeqSet {α β : Type*}
    [Primcodable α] [Primcodable β] {Φ : (ℕ → α) → (ℕ → β)} (hΦ : IsTotalTuringFunctional Φ)
    {P : Set (ℕ → β)} (hP : IsEffectivelyClosedSeqSet P) :
    IsEffectivelyClosedSeqSet (Φ ⁻¹' P) :=
  hΦ.preimage_isEffectivelyOpenSeqSet hP

end TreesClassesAndFunctionals

section BernoulliAndComputableMeasures

/-- A measure `μ` on `ℕ → α` is a Bernoulli sequence measure if `IsProbabilityMeasure μ` holds and
`μ [σ ++ [a]] = μ [σ] * μ [a]` for all `σ : List α` and `a : α`. -/
@[expose] def IsBernoulliSeqMeasure {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (σ : List α) (a : α),
      μ (PiNat.wordCylinder (σ ++ [a])) =
        μ (PiNat.wordCylinder σ) * μ (PiNat.wordCylinder [a])

lemma isBernoulliSeqMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    IsBernoulliSeqMeasure μ =
      (IsProbabilityMeasure μ ∧
        ∀ (σ : List α) (a : α),
          μ (PiNat.wordCylinder (σ ++ [a])) =
            μ (PiNat.wordCylinder σ) * μ (PiNat.wordCylinder [a])) := rfl

@[grind =] lemma isBernoulliSeqMeasure_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} :
    IsBernoulliSeqMeasure μ ↔
      IsProbabilityMeasure μ ∧
        ∀ (σ : List α) (a : α),
          μ (PiNat.wordCylinder (σ ++ [a])) =
            μ (PiNat.wordCylinder σ) * μ (PiNat.wordCylinder [a]) := Iff.rfl

/-- Every Bernoulli sequence measure evaluates on `PiNat.wordCylinder σ` as the product of
single-symbol cylinder measures along `σ`. -/
theorem IsBernoulliSeqMeasure.wordCylinder_eq_prod {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} (hμ : IsBernoulliSeqMeasure μ) (σ : List α) :
    μ (PiNat.wordCylinder σ) = (σ.map fun a ↦ μ (PiNat.wordCylinder [a])).prod := by
  have := hμ.1
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ a ih => simp [hμ.2 τ a, ih]

/-- Bernoulli product sequence measure on `ℕ → α` induced by `p : PMF α`. -/
noncomputable def bernoulliSeqMeasure {α : Type*} [MeasurableSpace α] (p : PMF α) :
    Measure (ℕ → α) :=
  Measure.infinitePi fun _ : ℕ ↦ p.toMeasure

lemma bernoulliSeqMeasure_def {α : Type*} [MeasurableSpace α] (p : PMF α) :
    bernoulliSeqMeasure p = Measure.infinitePi fun _ : ℕ ↦ p.toMeasure := by
  unfold bernoulliSeqMeasure; rfl

/-- `PaperLib.Computability.bernoulliSeqMeasure p` is a probability measure on `ℕ → α`. -/
instance instIsProbabilityMeasureBernoulliSeqMeasure {α : Type*} [MeasurableSpace α]
    (p : PMF α) : IsProbabilityMeasure (bernoulliSeqMeasure p) := by
  rw [bernoulliSeqMeasure_def]; infer_instance

/-- Over an alphabet with measurable singletons, `bernoulliSeqMeasure p` assigns mass
`(σ.map p).prod` to `PiNat.wordCylinder σ`. -/
@[simp, grind =]
theorem bernoulliSeqMeasure_wordCylinder {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (σ : List α) :
    bernoulliSeqMeasure p (PiNat.wordCylinder σ) = (σ.map p).prod := by
  let t : ℕ → Set α := fun i ↦ if h : i < σ.length then {σ[i]} else Set.univ
  have hpi : PiNat.wordCylinder σ = Set.pi (Finset.range σ.length : Set ℕ) t := by
    ext x; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [t, hi, h i hi], fun h i hi ↦ by simpa [t, hi] using h i hi⟩
  rw [bernoulliSeqMeasure_def, hpi, Measure.infinitePi_pi]
  · dsimp only [t]; clear hpi t
    induction σ using List.reverseRecOn with
    | nil => simp
    | append_singleton v a ih =>
      have hlen : Finset.range (v ++ [a]).length = Finset.range (v.length + 1) := by simp
      rw [hlen, Finset.prod_range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← ih]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hi' : i < (v ++ [a]).length := by simp; omega
        rw [dite_eq_left hi', dite_eq_left hi, List.getElem_append_left hi]
      · have hn : v.length < (v ++ [a]).length := by simp
        rw [dite_eq_left hn]
        simp [p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  · intro i _; dsimp only [t]; split_ifs; exacts [measurableSet_singleton _, MeasurableSet.univ]

/-- Real cylinder evaluation `(bernoulliSeqMeasure p).real (PiNat.wordCylinder σ)`. -/
@[simp, grind =]
theorem bernoulliSeqMeasure_real_wordCylinder {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (σ : List α) :
    (bernoulliSeqMeasure p).real (PiNat.wordCylinder σ) =
      (σ.map fun a ↦ (p a).toReal).prod := by
  rw [measureReal_def, bernoulliSeqMeasure_wordCylinder]
  induction σ with
  | nil => simp
  | cons a u ih => simp only [List.map_cons, List.prod_cons, ENNReal.toReal_mul, ih]

/-- For every `p : PMF α` on an alphabet with measurable singletons, `bernoulliSeqMeasure p` is a
Bernoulli sequence measure. -/
theorem isBernoulliSeqMeasure_bernoulliSeqMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    IsBernoulliSeqMeasure (bernoulliSeqMeasure p) :=
  ⟨inferInstance, fun σ a ↦ by simp⟩

/-- Uniqueness of Bernoulli sequence measures on finite alphabets with measurable singletons: every
`IsBernoulliSeqMeasure μ` on `ℕ → α` arises from a unique `p : PMF α` via `bernoulliSeqMeasure p`.
-/
theorem IsBernoulliSeqMeasure.existsUnique_bernoulliSeqMeasure {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    (hμ : IsBernoulliSeqMeasure μ) :
    ∃! p : PMF α, bernoulliSeqMeasure p = μ := by
  classical
  cases nonempty_fintype α
  have := hμ.1
  have hdisj_cyl : ∀ (σ : List α), Set.PairwiseDisjoint (Set.univ : Set α)
      (fun a : α ↦ PiNat.wordCylinder (σ ++ [a])) := fun σ a _ b _ hab ↦ by
    have : Nonempty α := ⟨a⟩
    change Disjoint _ _; rw [PiNat.disjoint_wordCylinder_iff]
    rintro (h1 | h2)
    · have heq := h1.eq_of_length (by simp); simp [hab] at heq
    · have heq := h2.eq_of_length (by simp); simp [hab.symm] at heq
  have hsum : ∑ a : α, μ (PiNat.wordCylinder [a]) = 1 := by
    rw [← measure_biUnion_finset (by simpa using hdisj_cyl [])
      fun a _ ↦ PiNat.measurableSet_wordCylinder [a]]
    have hunion : (⋃ a ∈ (Finset.univ : Finset α), PiNat.wordCylinder [a]) = Set.univ := by
      simpa using PiNat.iUnion_wordCylinder_append_singleton ([] : List α)
    rw [hunion, measure_univ]
  let p : PMF α := PMF.ofFintype (fun a ↦ μ (PiNat.wordCylinder [a])) hsum
  refine ⟨p, ?_, fun q hq ↦ ?_⟩
  · dsimp only; symm
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ p.toMeasure) fun s t ht ↦ ?_
    let N : ℕ := s.sup (· + 1)
    let t' : ℕ → Set α := fun i ↦ if i ∈ s then t i else Set.univ
    have ht'_meas : ∀ i : ℕ, MeasurableSet (t' i) := fun i ↦ by
      dsimp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
    have hpi_eq : Set.pi (s : Set ℕ) t = Set.pi (Finset.range N : Set ℕ) t' := by
      ext x; simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
      exact ⟨fun hx i _ ↦ by split_ifs with his; exacts [hx i his, trivial], fun hx i his ↦ by
        simpa [his] using hx i (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) his))⟩
    have htail : ∀ (d : ℕ) (σ : List α), σ.length + d = N →
        μ (PiNat.wordCylinder σ ∩ {x : ℕ → α | ∀ i, σ.length ≤ i → i < N → x i ∈ t' i}) =
          μ (PiNat.wordCylinder σ) * ∏ i ∈ Finset.Ico σ.length N, p.toMeasure (t' i) := by
      intro d; induction d with
      | zero =>
        intro σ hσ; have hlen : σ.length = N := by omega
        have hinter : PiNat.wordCylinder σ ∩
            {x : ℕ → α | ∀ i, σ.length ≤ i → i < N → x i ∈ t' i} = PiNat.wordCylinder σ := by
          ext x; simp [hlen]; omega
        rw [hinter, hlen, Finset.Ico_self, Finset.prod_empty, mul_one]
      | succ d ih =>
        intro σ hσ; have hltN : σ.length < N := by omega
        let tailSet : Set (ℕ → α) := {x : ℕ → α | ∀ i, σ.length ≤ i → i < N → x i ∈ t' i}
        let S (a : α) : Set (ℕ → α) := PiNat.wordCylinder (σ ++ [a]) ∩ tailSet
        have hpart : PiNat.wordCylinder σ ∩ tailSet = ⋃ a ∈ (Finset.univ : Finset α), S a := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left, S]
          rw [exists_and_right, ← Set.mem_iUnion, PiNat.iUnion_wordCylinder_append_singleton]
        have hdisjS : Set.PairwiseDisjoint (Set.univ : Set α) S := fun a ha b hb hab ↦
          Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hdisj_cyl σ ha hb hab)
        have hmeas_tail : MeasurableSet tailSet := by
          have heq : tailSet = ⋂ i ∈ Finset.Ico σ.length N, (fun x : ℕ → α ↦ x i) ⁻¹' t' i := by
            ext x; simp [tailSet]
          rw [heq]
          exact Finset.measurableSet_biInter _ fun i _ ↦
            (ht'_meas i).preimage (measurable_pi_apply i)
        rw [hpart, measure_biUnion_finset (by simpa using hdisjS) fun a _ ↦
          (PiNat.measurableSet_wordCylinder _).inter hmeas_tail]
        have hterm : ∀ a : α, μ (S a) = (t' σ.length).indicator p a *
            (μ (PiNat.wordCylinder σ) * ∏ i ∈ Finset.Ico (σ.length + 1) N, p.toMeasure (t' i)) := by
          intro a; by_cases ha : a ∈ t' σ.length
          · have hSa : S a = PiNat.wordCylinder (σ ++ [a]) ∩
                {x : ℕ → α | ∀ i, (σ ++ [a]).length ≤ i → i < N → x i ∈ t' i} := by
              ext x; simp only [S, tailSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
                List.length_append, List.length_singleton]
              refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i hi₁ hi₂ ↦ hx₂ i (by omega) hi₂⟩,
                fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i hi₁ hi₂ ↦ ?_⟩⟩
              rcases eq_or_lt_of_le hi₁ with rfl | hgt
              · have hxa : x σ.length = a := by
                  simpa using PiNat.mem_wordCylinder_iff.mp hx₁ σ.length (by simp)
                rwa [hxa]
              · exact hx₂ i (by omega) hi₂
            rw [hSa, ih (σ ++ [a]) (by simp; omega), hμ.2 σ a, List.length_append,
              List.length_singleton, Set.indicator_of_mem ha]
            change μ (PiNat.wordCylinder σ) * p a * _ = p a * _; ring
          · have hSa : S a = ∅ := by
              ext x; simp only [S, tailSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_and]
              intro hx₁ hx₂
              have hxa : x σ.length = a := by
                simpa using PiNat.mem_wordCylinder_iff.mp hx₁ σ.length (by simp)
              exact ha (hxa ▸ hx₂ σ.length le_rfl hltN)
            rw [hSa, measure_empty, Set.indicator_of_notMem ha, zero_mul]
        have hpmf : (∑ a : α, (t' σ.length).indicator p a) = p.toMeasure (t' σ.length) := by
          rw [p.toMeasure_apply_eq_toOuterMeasure_apply (ht'_meas σ.length),
            p.toOuterMeasure_apply_fintype]
        have herase : (Finset.Ico σ.length N).erase σ.length = Finset.Ico (σ.length + 1) N := by
          ext j; simp
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul, hpmf, ← mul_assoc,
          mul_comm (p.toMeasure (t' σ.length)), mul_assoc,
          ← Finset.mul_prod_erase (Finset.Ico σ.length N) (fun i ↦ p.toMeasure (t' i))
            (Finset.left_mem_Ico.mpr hltN), herase]
    have hrange : μ (PiNat.wordCylinder ([] : List α) ∩
        {x : ℕ → α | ∀ i, 0 ≤ i → i < N → x i ∈ t' i}) =
        ∏ i ∈ Finset.range N, p.toMeasure (t' i) := by
      simpa [Nat.Ico_zero_eq_range] using htail N [] (by simp)
    have hset_eq : Set.pi (Finset.range N : Set ℕ) t' =
        PiNat.wordCylinder ([] : List α) ∩ {x : ℕ → α | ∀ i, 0 ≤ i → i < N → x i ∈ t' i} := by
      ext x; simp
    rw [hpi_eq, hset_eq, hrange]
    have hsub : (∏ i ∈ s, p.toMeasure (t' i)) = ∏ i ∈ Finset.range N, p.toMeasure (t' i) :=
      Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hi))) fun i _ his ↦ by simp [t', his]
    rw [← hsub]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [t', hi]
  · ext a; have hqa : bernoulliSeqMeasure q (PiNat.wordCylinder [a]) = q a := by simp
    rw [hq] at hqa; exact hqa.symm

/-- A measure `μ` on `ℕ → α` is a computable probability measure if `IsProbabilityMeasure μ` holds
and there exists a computable rational approximation `q : List α × ℕ → ℚ` within `2^{-r}` of
`μ.real [σ]`. -/
@[expose] def IsComputableSeqMeasure {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ q : List α × ℕ → ℚ,
      Computable q ∧
        ∀ (σ : List α) (r : ℕ),
          |(q (σ, r) : ℝ) - μ.real (PiNat.wordCylinder σ)| ≤ (2 : ℝ) ^ (-(r : ℤ))

lemma isComputableSeqMeasure_def {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) :
    IsComputableSeqMeasure μ =
      (IsProbabilityMeasure μ ∧
        ∃ q : List α × ℕ → ℚ,
          Computable q ∧
            ∀ (σ : List α) (r : ℕ),
              |(q (σ, r) : ℝ) - μ.real (PiNat.wordCylinder σ)| ≤ (2 : ℝ) ^ (-(r : ℤ))) := rfl

@[grind =] lemma isComputableSeqMeasure_iff {α : Type*} [Primcodable α] [MeasurableSpace α]
    {μ : Measure (ℕ → α)} :
    IsComputableSeqMeasure μ ↔
      IsProbabilityMeasure μ ∧
        ∃ q : List α × ℕ → ℚ,
          Computable q ∧
            ∀ (σ : List α) (r : ℕ),
              |(q (σ, r) : ℝ) - μ.real (PiNat.wordCylinder σ)| ≤ (2 : ℝ) ^ (-(r : ℤ)) := Iff.rfl

/-- Uniform Bernoulli product measure $\mu_{\mathrm{unif}}$ on `ℕ → Fin m` (`m ≠ 0`). -/
noncomputable def uniformFinSeqMeasure (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  bernoulliSeqMeasure
    (PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
        (ENNReal.natCast_ne_top m)]))

lemma uniformFinSeqMeasure_def (m : ℕ) [NeZero m] :
    uniformFinSeqMeasure m =
      bernoulliSeqMeasure
        (PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹)
          (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
            (ENNReal.natCast_ne_top m)])) := by
  unfold uniformFinSeqMeasure; rfl

/-- `PaperLib.Computability.uniformFinSeqMeasure m` is a probability measure on `ℕ → Fin m`. -/
instance instIsProbabilityMeasureUniformFinSeqMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformFinSeqMeasure m) := by
  rw [uniformFinSeqMeasure_def]; infer_instance

/-- `PaperLib.Computability.uniformFinSeqMeasure m` is a Bernoulli sequence measure. -/
theorem isBernoulliSeqMeasure_uniformFinSeqMeasure (m : ℕ) [NeZero m] :
    IsBernoulliSeqMeasure (uniformFinSeqMeasure m) :=
  isBernoulliSeqMeasure_bernoulliSeqMeasure _

@[simp, grind =]
theorem uniformFinSeqMeasure_wordCylinder (m : ℕ) [NeZero m] (σ : List (Fin m)) :
    uniformFinSeqMeasure m (PiNat.wordCylinder σ) = ((m : ℝ≥0∞)⁻¹) ^ σ.length := by
  rw [uniformFinSeqMeasure_def, bernoulliSeqMeasure_wordCylinder]
  induction σ with
  | nil => simp
  | cons _ u ih => simp [ih, pow_succ']

@[simp, grind =]
theorem uniformFinSeqMeasure_real_wordCylinder (m : ℕ) [NeZero m] (σ : List (Fin m)) :
    (uniformFinSeqMeasure m).real (PiNat.wordCylinder σ) = ((m : ℝ)⁻¹) ^ σ.length := by
  rw [measureReal_def, uniformFinSeqMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- For every nonzero `m : ℕ`, `uniformFinSeqMeasure m` is a computable sequence measure. -/
theorem isComputableSeqMeasure_uniformFinSeqMeasure (m : ℕ) [NeZero m] :
    IsComputableSeqMeasure (uniformFinSeqMeasure m) := by
  refine ⟨inferInstance, fun sr : List (Fin m) × ℕ ↦ ((m : ℚ)⁻¹) ^ sr.1.length,
    Computable₂.comp computable_rat_pow (Computable.const ((m : ℚ)⁻¹))
      (Primrec.list_length.to_comp.comp fst), fun σ r ↦ ?_⟩
  rw [uniformFinSeqMeasure_real_wordCylinder]; push_cast; simp only [sub_self, abs_zero]; positivity

end BernoulliAndComputableMeasures

section EffectiveAndBillingsleyDimensions

private lemma liminf_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n ↦ f n - g n) atTop (𝓝 0)) :
    liminf f atTop = liminf g atTop := by
  rw [liminf_eq, liminf_eq]
  let Sf : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, a ≤ f n}
  let Sg : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, a ≤ g n}
  change sSup Sf = sSup Sg
  have hshift : ∀ {ε : ℝ}, 0 < ε → (∀ a ∈ Sf, a - ε ∈ Sg) ∧ (∀ b ∈ Sg, b - ε ∈ Sf) := by
    intro ε hε
    have hd : ∀ᶠ n in atTop, |f n - g n| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hfg ε hε
    exact ⟨fun a ha ↦ by filter_upwards [ha, hd] with n h1 h2; linarith [(abs_lt.mp h2).2],
      fun b hb ↦ by filter_upwards [hb, hd] with n h1 h2; linarith [(abs_lt.mp h2).1]⟩
  by_cases hne : Sf.Nonempty
  · by_cases hbdd : BddAbove Sf
    · obtain ⟨a₀, ha₀⟩ := hne
      have hne_g : Sg.Nonempty := ⟨a₀ - 1, (hshift zero_lt_one).1 a₀ ha₀⟩
      obtain ⟨B, hB⟩ := hbdd
      have hbdd_g : BddAbove Sg :=
        ⟨B + 1, fun b hb ↦ by linarith [hB ((hshift zero_lt_one).2 b hb)]⟩
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        have hε : 0 < (sSup Sf - sSup Sg) / 2 := by linarith
        have hle := csSup_le ⟨a₀, ha₀⟩ fun a ha ↦ show a ≤ sSup Sg + (sSup Sf - sSup Sg) / 2 by
          linarith [le_csSup hbdd_g ((hshift hε).1 a ha)]
        linarith
      · by_contra hlt; push Not at hlt
        have hε : 0 < (sSup Sg - sSup Sf) / 2 := by linarith
        have hle := csSup_le hne_g fun b hb ↦ show b ≤ sSup Sf + (sSup Sg - sSup Sf) / 2 by
          linarith [le_csSup ⟨B, hB⟩ ((hshift hε).2 b hb)]
        linarith
    · have hSf : Sf = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨a, ha, hxa⟩ := not_bddAbove_iff.mp hbdd x
        exact ha.mono fun _ h ↦ hxa.le.trans h
      have hSg : Sg = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        have hx1 : x + 1 ∈ Sf := by rw [hSf]; trivial
        simpa using (hshift zero_lt_one).1 (x + 1) hx1
      rw [hSf, hSg]
  · have hSf : Sf = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hSg : Sg = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦
      hne ⟨b - 1, (hshift zero_lt_one).2 b hb⟩
    rw [hSf, hSg]

private lemma limsup_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n ↦ f n - g n) atTop (𝓝 0)) :
    limsup f atTop = limsup g atTop := by
  rw [limsup_eq, limsup_eq]
  let Tf : Set ℝ := {b : ℝ | ∀ᶠ n in atTop, f n ≤ b}
  let Tg : Set ℝ := {b : ℝ | ∀ᶠ n in atTop, g n ≤ b}
  change sInf Tf = sInf Tg
  have hshift : ∀ {ε : ℝ}, 0 < ε → (∀ b ∈ Tf, b + ε ∈ Tg) ∧ (∀ b ∈ Tg, b + ε ∈ Tf) := by
    intro ε hε
    have hd : ∀ᶠ n in atTop, |f n - g n| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hfg ε hε
    exact ⟨fun b hb ↦ by filter_upwards [hb, hd] with n h1 h2; linarith [(abs_lt.mp h2).1],
      fun b hb ↦ by filter_upwards [hb, hd] with n h1 h2; linarith [(abs_lt.mp h2).2]⟩
  by_cases hne : Tf.Nonempty
  · by_cases hbdd : BddBelow Tf
    · obtain ⟨b₀, hb₀⟩ := hne
      have hne_g : Tg.Nonempty := ⟨b₀ + 1, (hshift zero_lt_one).1 b₀ hb₀⟩
      obtain ⟨B, hB⟩ := hbdd
      have hbdd_g : BddBelow Tg :=
        ⟨B - 1, fun b hb ↦ by linarith [hB ((hshift zero_lt_one).2 b hb)]⟩
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        have hε : 0 < (sInf Tf - sInf Tg) / 2 := by linarith
        have hge := le_csInf hne_g fun b hb ↦ show sInf Tf - (sInf Tf - sInf Tg) / 2 ≤ b by
          linarith [csInf_le ⟨B, hB⟩ ((hshift hε).2 b hb)]
        linarith
      · by_contra hlt; push Not at hlt
        have hε : 0 < (sInf Tg - sInf Tf) / 2 := by linarith
        have hge := le_csInf ⟨b₀, hb₀⟩ fun b hb ↦ show sInf Tg - (sInf Tg - sInf Tf) / 2 ≤ b by
          linarith [csInf_le hbdd_g ((hshift hε).1 b hb)]
        linarith
    · have hTf : Tf = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨b, hb, hbx⟩ := not_bddBelow_iff.mp hbdd x
        exact hb.mono fun _ h ↦ h.trans hbx.le
      have hTg : Tg = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        have hx1 : x - 1 ∈ Tf := by rw [hTf]; trivial
        simpa using (hshift zero_lt_one).1 (x - 1) hx1
      rw [hTf, hTg]
  · have hTf : Tf = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hTg : Tg = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦
      hne ⟨b + 1, (hshift zero_lt_one).2 b hb⟩
    rw [hTf, hTg]

/-- Additive-perturbation invariance for `Filter.liminf` of quotients: if `|u n - v n| ≤ C` for all
`n : ℕ` and `d n → ∞`, then `liminf (u / d) = liminf (v / d)` at `Filter.atTop`. -/
theorem liminf_div_eq_of_abs_sub_le {u v d : ℕ → ℝ} {C : ℝ}
    (huv : ∀ n : ℕ, |u n - v n| ≤ C) (hd : Tendsto d atTop atTop) :
    liminf (fun n ↦ u n / d n) atTop = liminf (fun n ↦ v n / d n) atTop := by
  refine liminf_eq_of_tendsto_sub_zero (squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop hd : Tendsto (fun n ↦ max C 0 / d n) atTop (𝓝 0)))
  filter_upwards [hd.eventually_gt_atTop 0] with n hdn
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hdn]
  exact div_le_div_of_nonneg_right ((huv n).trans (le_max_left C 0)) hdn.le

/-- Additive-perturbation invariance for `Filter.limsup` of quotients: if `|u n - v n| ≤ C` for all
`n : ℕ` and `d n → ∞`, then `limsup (u / d) = limsup (v / d)` at `Filter.atTop`. -/
theorem limsup_div_eq_of_abs_sub_le {u v d : ℕ → ℝ} {C : ℝ}
    (huv : ∀ n : ℕ, |u n - v n| ≤ C) (hd : Tendsto d atTop atTop) :
    limsup (fun n ↦ u n / d n) atTop = limsup (fun n ↦ v n / d n) atTop := by
  refine limsup_eq_of_tendsto_sub_zero (squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop hd : Tendsto (fun n ↦ max C 0 / d n) atTop (𝓝 0)))
  filter_upwards [hd.eventually_gt_atTop 0] with n hdn
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hdn]
  exact div_le_div_of_nonneg_right ((huv n).trans (le_max_left C 0)) hdn.le

/-- Effective Hausdorff dimension $\dim(x)$ of `x : ℕ → Fin m`. -/
noncomputable def effectiveDim {m : ℕ} (x : ℕ → Fin m) : ℝ :=
  liminf (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
    ((n : ℝ) * Real.logb 2 (m : ℝ))) atTop

lemma effectiveDim_def {m : ℕ} (x : ℕ → Fin m) :
    effectiveDim x = liminf (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
      ((n : ℝ) * Real.logb 2 (m : ℝ))) atTop := by
  unfold effectiveDim; rfl

/-- Effective strong (packing) dimension $\mathrm{Dim}(x)$ of `x : ℕ → Fin m`. -/
noncomputable def effectiveStrongDim {m : ℕ} (x : ℕ → Fin m) : ℝ :=
  limsup (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
    ((n : ℝ) * Real.logb 2 (m : ℝ))) atTop

lemma effectiveStrongDim_def {m : ℕ} (x : ℕ → Fin m) :
    effectiveStrongDim x = limsup (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
      ((n : ℝ) * Real.logb 2 (m : ℝ))) atTop := by
  unfold effectiveStrongDim; rfl

/-- Extended nonnegative real effective Hausdorff dimension `effectiveDimENNReal x : ℝ≥0∞`. -/
noncomputable def effectiveDimENNReal {m : ℕ} (x : ℕ → Fin m) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal ((typedPrefixComplexity (prefixWord x n) : ℝ) /
    ((n : ℝ) * Real.logb 2 (m : ℝ)))) atTop

lemma effectiveDimENNReal_def {m : ℕ} (x : ℕ → Fin m) :
    effectiveDimENNReal x = liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) / ((n : ℝ) * Real.logb 2 (m : ℝ)))) atTop := by
  unfold effectiveDimENNReal; rfl

/-- Extended nonnegative real effective strong dimension `effectiveStrongDimENNReal x : ℝ≥0∞`. -/
noncomputable def effectiveStrongDimENNReal {m : ℕ} (x : ℕ → Fin m) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal ((typedPrefixComplexity (prefixWord x n) : ℝ) /
    ((n : ℝ) * Real.logb 2 (m : ℝ)))) atTop

lemma effectiveStrongDimENNReal_def {m : ℕ} (x : ℕ → Fin m) :
    effectiveStrongDimENNReal x = limsup (fun n : ℕ ↦ ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) / ((n : ℝ) * Real.logb 2 (m : ℝ)))) atTop := by
  unfold effectiveStrongDimENNReal; rfl

/-- Effective Billingsley Hausdorff dimension $\dim^\mu(x)$ with respect to `μ`. -/
noncomputable def billingsleyDim {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) : ℝ :=
  liminf (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
    (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) atTop

lemma billingsleyDim_def {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) :
    billingsleyDim μ x = liminf (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
      (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) atTop := by
  unfold billingsleyDim; rfl

/-- Effective Billingsley strong (packing) dimension $\mathrm{Dim}^\mu(x)$ with respect to `μ`. -/
noncomputable def billingsleyStrongDim {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) : ℝ :=
  limsup (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
    (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) atTop

lemma billingsleyStrongDim_def {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) :
    billingsleyStrongDim μ x = limsup (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
      (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) atTop := by
  unfold billingsleyStrongDim; rfl

/-- Extended nonnegative real effective Billingsley Hausdorff dimension in `ℝ≥0∞`. -/
noncomputable def billingsleyDimENNReal {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal ((typedPrefixComplexity (prefixWord x n) : ℝ) /
    (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))))) atTop

lemma billingsleyDimENNReal_def {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) :
    billingsleyDimENNReal μ x = liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))))) atTop := by
  unfold billingsleyDimENNReal; rfl

/-- Extended nonnegative real effective Billingsley strong dimension in `ℝ≥0∞`. -/
noncomputable def billingsleyStrongDimENNReal {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal ((typedPrefixComplexity (prefixWord x n) : ℝ) /
    (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))))) atTop

lemma billingsleyStrongDimENNReal_def {α : Type*} [Primcodable α] [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (x : ℕ → α) :
    billingsleyStrongDimENNReal μ x = limsup (fun n : ℕ ↦ ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))))) atTop := by
  unfold billingsleyStrongDimENNReal; rfl

private lemma tendsto_logb_add_two_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := ε * Real.log 2 / 4
  have ha_pos : 0 < a := by positivity
  have h_const : Tendsto (fun n : ℕ ↦ (2 * a + |Real.log a|) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hev_const : ∀ᶠ n : ℕ in atTop, (2 * a + |Real.log a|) / (n : ℝ) < ε * Real.log 2 / 2 :=
    (Metric.tendsto_nhds.mp h_const (ε * Real.log 2 / 2) (by positivity)).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  filter_upwards [eventually_ge_atTop 1, hev_const] with n hn1 hn_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 2) / (n : ℝ) :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) hn_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, Real.logb, div_right_comm]
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ a * ((n : ℝ) + 2) + |Real.log a| := by
    have hmul := Real.log_mul ha_pos.ne' (by positivity : (n : ℝ) + 2 ≠ 0)
    have hsub := Real.log_le_sub_one_of_pos (mul_pos ha_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2))
    linarith [neg_abs_le (Real.log a)]
  have hdiv_le : Real.log ((n : ℝ) + 2) / (n : ℝ) / Real.log 2 ≤
      (a + (2 * a + |Real.log a|) / (n : ℝ)) / Real.log 2 := by
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    calc Real.log ((n : ℝ) + 2) / (n : ℝ)
        ≤ (a * ((n : ℝ) + 2) + |Real.log a|) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = a + (2 * a + |Real.log a|) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  refine lt_of_le_of_lt hdiv_le ?_
  have hsum : a + (2 * a + |Real.log a|) / (n : ℝ) < 3 * ε * Real.log 2 / 4 := by
    dsimp [a] at hn_small ⊢; linarith
  have hdiv_lt := div_lt_div_of_pos_right hsum hlog2_pos
  have hrhs : 3 * ε * Real.log 2 / 4 / Real.log 2 = 3 * ε / 4 := by field_simp [hlog2_pos.ne']
  linarith

private lemma eventually_complexity_le_mul_fin (k : ℕ) (x : ℕ → Fin k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (typedPrefixComplexity (prefixWord x n) : ℝ) ≤ M * (n : ℝ) := by
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.logb 2 ((n : ℝ) + 2) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp tendsto_logb_add_two_div_atTop 1 zero_lt_one)] with n hn1 hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.dist_eq, sub_zero] at hd
    have hlt : Real.logb 2 ((n : ℝ) + 2) / (n : ℝ) < 1 := (le_abs_self _).trans_lt hd
    exact (div_lt_one hn_pos).mp hlt |>.le
  rcases k with _ | _ | k'
  · exact Fin.elim0 (x 0)
  · have hrep : Computable (fun s : List Bool ↦ List.replicate s.length (0 : Fin 1)) := by
      have hp : Primrec (fun n : ℕ ↦ List.replicate n (0 : Fin 1)) :=
        (Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const (0 : Fin 1))
          Primrec.snd).to₂).of_eq fun n ↦ by induction n <;> simp_all [List.replicate_succ]
      exact (hp.comp Primrec.list_length).to_comp
    obtain ⟨c₁, hc₁⟩ := typedPrefixComplexity_map_le hrep
    obtain ⟨c₂, hc₂⟩ := exists_abs_typedPrefixComplexity_sub_prefixComplexity_le
    obtain ⟨c₃, hc₃⟩ := prefixComplexityNat_le_two_mul_length_bits
    refine ⟨(c₁ + c₂ + c₃ + 5 : ℝ), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hpfx : prefixWord x n = List.replicate (natAsString n).length (0 : Fin 1) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by ext; omega
    have hK₁ : typedPrefixComplexity (prefixWord x n) ≤
        typedPrefixComplexity (natAsString n) + c₁ := hpfx ▸ hc₁ (natAsString n)
    have hK₂ := (abs_le.mp (hc₂ (natAsString n))).2
    have hK₃ := hc₃ n; rw [prefixComplexityNat_def] at hK₃
    have hbits := four_mul_length_bits_le n
    have hnat : typedPrefixComplexity (prefixWord x n) ≤ n + (c₁ + c₂ + c₃ + 4) := by omega
    have hR : (typedPrefixComplexity (prefixWord x n) : ℝ) ≤
        (n : ℝ) + ((c₁ + c₂ + c₃ + 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast at hR; nlinarith
  · have hk2 : 2 ≤ k' + 2 := by omega
    obtain ⟨c, hc⟩ := exists_typedPrefixComplexity_list_fin_le (k' + 2) hk2
    have hlog_nn : 0 ≤ Real.logb 2 ((k' + 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ k' + 2))
    refine ⟨Real.logb 2 ((k' + 2 : ℕ) : ℝ) + 4 + (c : ℝ), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hlog_ev] with n hn1 hln
    have hbound := hc (prefixWord x n); rw [length_prefixWord] at hbound
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith

private lemma uniform_linear_decay {m : ℕ} [NeZero m] (hm : 2 ≤ m) (x : ℕ → Fin m) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤
      -Real.logb 2 ((uniformFinSeqMeasure m).real (PiNat.wordCylinder (prefixWord x n))) := by
  refine ⟨Real.logb 2 (m : ℝ), Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m)),
    Eventually.of_forall fun n ↦ ?_⟩
  rw [uniformFinSeqMeasure_real_wordCylinder, length_prefixWord, Real.logb_pow, Real.logb_inv]
  linarith

/-- Whenever `-log₂ μ.real [x ↾ n]` grows at least linearly, the Billingsley ratio sequence on
`ℕ → Fin k` is bounded above under `Filter.atTop`. -/
theorem isBoundedUnder_le_billingsleyDim_ratio {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) := by
  obtain ⟨c, hc_pos, hev⟩ := hlin
  obtain ⟨M, hM_nn, hM⟩ := eventually_complexity_le_mul_fin k x
  refine ⟨M / c, ?_⟩; simp only [eventually_map]
  filter_upwards [eventually_ge_atTop 1, hev, hM] with n hn1 hcn hMn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
  calc (typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))
      ≤ (M * (n : ℝ)) / (c * (n : ℝ)) := div_le_div₀ (by positivity) hMn hcn_pos hcn
    _ = M / c := by field_simp [hn_pos.ne', hc_pos.ne']

/-- Under linear cylinder decay on `ℕ → Fin k`, the Billingsley ratio sequence is bounded below by
`0` under `Filter.atTop`. -/
theorem isBoundedUnder_ge_billingsleyDim_ratio {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) := by
  obtain ⟨c, hc_pos, hev⟩ := hlin
  refine ⟨0, ?_⟩; simp only [eventually_map]
  filter_upwards [eventually_ge_atTop 1, hev] with n hn1 hcn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact div_nonneg (Nat.cast_nonneg _) ((mul_pos hc_pos hn_pos).trans_le hcn).le

/-- Coboundedness (`≤`) of the Billingsley ratio sequence under linear cylinder decay. -/
theorem isCoboundedUnder_le_billingsleyDim_ratio {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) :=
  (isBoundedUnder_ge_billingsleyDim_ratio hlin).isCobounded_le

/-- Coboundedness (`≥`) of the Billingsley ratio sequence under linear cylinder decay. -/
theorem isCoboundedUnder_ge_billingsleyDim_ratio {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) :=
  (isBoundedUnder_le_billingsleyDim_ratio hlin).isCobounded_ge

/-- Under linear cylinder decay on `ℕ → Fin k`, `billingsleyStrongDimENNReal μ x ≠ ⊤`. -/
theorem billingsleyStrongDimENNReal_ne_top {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    billingsleyStrongDimENNReal μ x ≠ ⊤ := by
  obtain ⟨B, hB⟩ := isBoundedUnder_le_billingsleyDim_ratio hlin
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) ≤ ENNReal.ofReal B := by
    simpa [eventually_map] using hB.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (limsup_le_of_le ⟨0, by simp⟩ hev)

/-- Under linear cylinder decay on `ℕ → Fin k`, `billingsleyDimENNReal μ x ≠ ⊤`. -/
theorem billingsleyDimENNReal_ne_top {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    billingsleyDimENNReal μ x ≠ ⊤ :=
  ne_top_of_le_ne_top (billingsleyStrongDimENNReal_ne_top hlin)
    (liminf_le_limsup ⟨⊤, by simp⟩ ⟨0, by simp⟩)

/-- Under linear cylinder decay on `ℕ → Fin k`,
`(billingsleyDimENNReal μ x).toReal = billingsleyDim μ x`. -/
theorem toReal_billingsleyDimENNReal {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    (billingsleyDimENNReal μ x).toReal = billingsleyDim μ x := by
  obtain ⟨B, hB⟩ := isBoundedUnder_le_billingsleyDim_ratio hlin
  have hev_le : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) ≤ ENNReal.ofReal B := by
    simpa [eventually_map] using hB.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn
  rw [billingsleyDimENNReal_def, ← ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hev_le,
    billingsleyDim_def]
  obtain ⟨c, hc_pos, hev⟩ := hlin
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1, hev] with n hn1 hcn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _)
    ((mul_pos hc_pos hn_pos).trans_le hcn).le)

/-- Under linear cylinder decay on `ℕ → Fin k`,
`(billingsleyStrongDimENNReal μ x).toReal = billingsleyStrongDim μ x`. -/
theorem toReal_billingsleyStrongDimENNReal {k : ℕ} {μ : Measure (ℕ → Fin k)} {x : ℕ → Fin k}
    (hlin : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ≤ -Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n)))) :
    (billingsleyStrongDimENNReal μ x).toReal = billingsleyStrongDim μ x := by
  obtain ⟨B, hB⟩ := isBoundedUnder_le_billingsleyDim_ratio hlin
  have hev_le : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal
      ((typedPrefixComplexity (prefixWord x n) : ℝ) /
        (-Real.logb 2 (μ.real (PiNat.wordCylinder (prefixWord x n))))) ≤ ENNReal.ofReal B := by
    simpa [eventually_map] using hB.mono fun _ hn ↦ ENNReal.ofReal_le_ofReal hn
  rw [billingsleyStrongDimENNReal_def, ← ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top hev_le,
    billingsleyStrongDim_def]
  obtain ⟨c, hc_pos, hev⟩ := hlin
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 1, hev] with n hn1 hcn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  exact ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _)
    ((mul_pos hc_pos hn_pos).trans_le hcn).le)

/-- Coincidence `billingsleyDim (uniformFinSeqMeasure m) x = effectiveDim x`. -/
@[simp, grind =]
theorem billingsleyDim_uniformFinSeqMeasure (m : ℕ) [NeZero m] (x : ℕ → Fin m) :
    billingsleyDim (uniformFinSeqMeasure m) x = effectiveDim x := by
  rw [billingsleyDim_def, effectiveDim_def]
  refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
  rw [uniformFinSeqMeasure_real_wordCylinder, length_prefixWord, Real.logb_pow, Real.logb_inv]; ring

/-- Coincidence `billingsleyStrongDim (uniformFinSeqMeasure m) x = effectiveStrongDim x`. -/
@[simp, grind =]
theorem billingsleyStrongDim_uniformFinSeqMeasure (m : ℕ) [NeZero m] (x : ℕ → Fin m) :
    billingsleyStrongDim (uniformFinSeqMeasure m) x = effectiveStrongDim x := by
  rw [billingsleyStrongDim_def, effectiveStrongDim_def]
  refine limsup_congr (Eventually.of_forall fun n ↦ ?_)
  rw [uniformFinSeqMeasure_real_wordCylinder, length_prefixWord, Real.logb_pow, Real.logb_inv]; ring

/-- For `2 ≤ m`, the `effectiveDim` ratio sequence is bounded above under `Filter.atTop`. -/
theorem isBoundedUnder_le_effectiveDim_ratio {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        ((n : ℝ) * Real.logb 2 (m : ℝ))) := by
  have h := isBoundedUnder_le_billingsleyDim_ratio (@uniform_linear_decay m ⟨by omega⟩ hm x)
  convert h using 2 with n
  rw [@uniformFinSeqMeasure_real_wordCylinder m ⟨by omega⟩, length_prefixWord, Real.logb_pow,
    Real.logb_inv]; ring

/-- For `2 ≤ m`, the `effectiveDim` ratio sequence is bounded below by `0` under `Filter.atTop`. -/
theorem isBoundedUnder_ge_effectiveDim_ratio {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        ((n : ℝ) * Real.logb 2 (m : ℝ))) := by
  have h := isBoundedUnder_ge_billingsleyDim_ratio (@uniform_linear_decay m ⟨by omega⟩ hm x)
  convert h using 2 with n
  rw [@uniformFinSeqMeasure_real_wordCylinder m ⟨by omega⟩, length_prefixWord, Real.logb_pow,
    Real.logb_inv]; ring

/-- Coboundedness (`≤`) of the `effectiveDim` ratio sequence (`2 ≤ m`). -/
theorem isCoboundedUnder_le_effectiveDim_ratio {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        ((n : ℝ) * Real.logb 2 (m : ℝ))) :=
  (isBoundedUnder_ge_effectiveDim_ratio hm x).isCobounded_le

/-- Coboundedness (`≥`) of the `effectiveDim` ratio sequence (`2 ≤ m`). -/
theorem isCoboundedUnder_ge_effectiveDim_ratio {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
        ((n : ℝ) * Real.logb 2 (m : ℝ))) :=
  (isBoundedUnder_le_effectiveDim_ratio hm x).isCobounded_ge

/-- For `2 ≤ m`, `effectiveStrongDimENNReal x ≠ ⊤`. -/
theorem effectiveStrongDimENNReal_ne_top {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    effectiveStrongDimENNReal x ≠ ⊤ := by
  have heq : effectiveStrongDimENNReal x =
      billingsleyStrongDimENNReal (@uniformFinSeqMeasure m ⟨by omega⟩) x := by
    rw [effectiveStrongDimENNReal_def, billingsleyStrongDimENNReal_def]
    refine limsup_congr (Eventually.of_forall fun n ↦ ?_)
    rw [@uniformFinSeqMeasure_real_wordCylinder m ⟨by omega⟩, length_prefixWord, Real.logb_pow,
      Real.logb_inv]; ring_nf
  rw [heq]
  exact billingsleyStrongDimENNReal_ne_top (@uniform_linear_decay m ⟨by omega⟩ hm x)

/-- For `2 ≤ m`, `effectiveDimENNReal x ≠ ⊤`. -/
theorem effectiveDimENNReal_ne_top {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    effectiveDimENNReal x ≠ ⊤ :=
  ne_top_of_le_ne_top (effectiveStrongDimENNReal_ne_top hm x)
    (liminf_le_limsup ⟨⊤, by simp⟩ ⟨0, by simp⟩)

/-- For `2 ≤ m`, `(effectiveDimENNReal x).toReal = effectiveDim x`. -/
@[simp, grind =]
theorem toReal_effectiveDimENNReal {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    (effectiveDimENNReal x).toReal = effectiveDim x := by
  have heq : effectiveDimENNReal x =
      billingsleyDimENNReal (@uniformFinSeqMeasure m ⟨by omega⟩) x := by
    rw [effectiveDimENNReal_def, billingsleyDimENNReal_def]
    refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
    rw [@uniformFinSeqMeasure_real_wordCylinder m ⟨by omega⟩, length_prefixWord, Real.logb_pow,
      Real.logb_inv]
    ring_nf
  rw [heq, toReal_billingsleyDimENNReal (@uniform_linear_decay m ⟨by omega⟩ hm x),
    @billingsleyDim_uniformFinSeqMeasure m ⟨by omega⟩]

/-- For `2 ≤ m`, `(effectiveStrongDimENNReal x).toReal = effectiveStrongDim x`. -/
@[simp, grind =]
theorem toReal_effectiveStrongDimENNReal {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    (effectiveStrongDimENNReal x).toReal = effectiveStrongDim x := by
  have heq : effectiveStrongDimENNReal x =
      billingsleyStrongDimENNReal (@uniformFinSeqMeasure m ⟨by omega⟩) x := by
    rw [effectiveStrongDimENNReal_def, billingsleyStrongDimENNReal_def]
    refine limsup_congr (Eventually.of_forall fun n ↦ ?_)
    rw [@uniformFinSeqMeasure_real_wordCylinder m ⟨by omega⟩, length_prefixWord, Real.logb_pow,
      Real.logb_inv]
    ring_nf
  rw [heq, toReal_billingsleyStrongDimENNReal (@uniform_linear_decay m ⟨by omega⟩ hm x),
    @billingsleyStrongDim_uniformFinSeqMeasure m ⟨by omega⟩]

/-- Universal lower bound `0 ≤ effectiveDim x` for `2 ≤ m`. -/
theorem effectiveDim_nonneg {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    0 ≤ effectiveDim x := by
  rw [← toReal_effectiveDimENNReal hm x]; exact ENNReal.toReal_nonneg

/-- Monotonicity `effectiveDim x ≤ effectiveStrongDim x` for `2 ≤ m`. -/
theorem effectiveDim_le_effectiveStrongDim {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    effectiveDim x ≤ effectiveStrongDim x :=
  liminf_le_limsup (isBoundedUnder_le_effectiveDim_ratio hm x)
    (isBoundedUnder_ge_effectiveDim_ratio hm x)

/-- Universal upper bound `effectiveStrongDim x ≤ 1` for `2 ≤ m`. -/
theorem effectiveStrongDim_le_one {m : ℕ} (hm : 2 ≤ m) (x : ℕ → Fin m) :
    effectiveStrongDim x ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_typedPrefixComplexity_list_fin_le m hm
  have hlog_m : 1 ≤ Real.logb 2 (m : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)
  let u (n : ℕ) : ℝ :=
    1 + (4 * (Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) + (c : ℝ) / (n : ℝ)) / Real.logb 2 (m : ℝ)
  have htend : Tendsto u atTop (𝓝 1) := by
    have h1 := tendsto_logb_add_two_div_atTop.const_mul 4
    have h2 : Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [u] using tendsto_const_nhds.add ((h1.add h2).div_const (Real.logb 2 (m : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop,
      (typedPrefixComplexity (prefixWord x n) : ℝ) / ((n : ℝ) * Real.logb 2 (m : ℝ)) ≤ u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hden_pos : 0 < (n : ℝ) * Real.logb 2 (m : ℝ) := mul_pos hn_pos (by linarith)
    have hK := hc (prefixWord x n); rw [length_prefixWord] at hK
    have hdiv := div_le_div_of_nonneg_right hK hden_pos.le
    have hrewrite : ((n : ℝ) * Real.logb 2 (m : ℝ) + 4 * Real.logb 2 ((n : ℝ) + 2) + (c : ℝ)) /
        ((n : ℝ) * Real.logb 2 (m : ℝ)) = u n := by
      dsimp [u]; have hlog_ne : Real.logb 2 (m : ℝ) ≠ 0 := by linarith
      field_simp [hn_pos.ne', hlog_ne]; ring
    linarith
  rw [effectiveStrongDim_def, ← htend.limsup_eq]
  exact limsup_le_limsup hev (isCoboundedUnder_le_effectiveDim_ratio hm x) htend.isBoundedUnder_le

/-- For every computable sequence `x : ℕ → Fin m` (`2 ≤ m`), `K(x ↾ n) / (n * log₂ m) → 0`. -/
theorem tendsto_effectiveDim_ratio_zero_of_computable {m : ℕ} (hm : 2 ≤ m) {x : ℕ → Fin m}
    (hx : Computable x) :
    Tendsto (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord x n) : ℝ) /
      ((n : ℝ) * Real.logb 2 (m : ℝ))) atTop (𝓝 0) := by
  have hf : Computable (fun s : List Bool ↦ prefixWord x s.length) :=
    (computable_prefixWord hx).comp Primrec.list_length.to_comp
  obtain ⟨c₁, hc₁⟩ := typedPrefixComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := exists_abs_typedPrefixComplexity_sub_prefixComplexity_le
  obtain ⟨c₃, hc₃⟩ := prefixComplexityNat_le_two_log
  have hlog_m : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  let upper (n : ℕ) : ℝ :=
    (2 * (Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) + ((c₁ + c₂ + c₃ : ℕ) : ℝ) / (n : ℝ)) /
      Real.logb 2 (m : ℝ)
  have hupper : Tendsto upper atTop (𝓝 0) := by
    have h1 := tendsto_logb_add_two_div_atTop.const_mul 2
    have h2 : Tendsto (fun n : ℕ ↦ ((c₁ + c₂ + c₃ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [upper] using (h1.add h2).div_const (Real.logb 2 (m : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact div_nonneg (Nat.cast_nonneg _) (mul_pos hn_pos hlog_m).le
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hden_pos : 0 < (n : ℝ) * Real.logb 2 (m : ℝ) := mul_pos hn_pos hlog_m
    have hK₁ : typedPrefixComplexity (prefixWord x n) ≤
        typedPrefixComplexity (natAsString n) + c₁ := by simpa using hc₁ (natAsString n)
    have hK₂ := (abs_le.mp (hc₂ (natAsString n))).2
    have hK₃ := hc₃ n; rw [prefixComplexityNat_def] at hK₃
    have hnat : typedPrefixComplexity (prefixWord x n) ≤ 2 * Nat.log2 n + (c₁ + c₂ + c₃) := by omega
    have hlog2_le : (Nat.log2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      have hpow : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) + 2 := by
        have h1 : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (Nat.log2_self_le (by omega))
        push_cast at h1; linarith
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hnum_le : (typedPrefixComplexity (prefixWord x n) : ℝ) ≤
        2 * Real.logb 2 ((n : ℝ) + 2) + ((c₁ + c₂ + c₃ : ℕ) : ℝ) := by
      have hR : (typedPrefixComplexity (prefixWord x n) : ℝ) ≤
          2 * (Nat.log2 n : ℝ) + ((c₁ + c₂ + c₃ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hrew : (2 * Real.logb 2 ((n : ℝ) + 2) + ((c₁ + c₂ + c₃ : ℕ) : ℝ)) /
        ((n : ℝ) * Real.logb 2 (m : ℝ)) = upper n := by
      dsimp [upper]; field_simp [hn_pos.ne', hlog_m.ne']
    linarith

/-- Every computable sequence `x : ℕ → Fin m` (`2 ≤ m`) has `effectiveDim x = 0`. -/
theorem effectiveDim_eq_zero_of_computable {m : ℕ} (hm : 2 ≤ m) {x : ℕ → Fin m}
    (hx : Computable x) : effectiveDim x = 0 :=
  (tendsto_effectiveDim_ratio_zero_of_computable hm hx).liminf_eq

/-- Every computable sequence `x : ℕ → Fin m` (`2 ≤ m`) has `effectiveStrongDim x = 0`. -/
theorem effectiveStrongDim_eq_zero_of_computable {m : ℕ} (hm : 2 ≤ m) {x : ℕ → Fin m}
    (hx : Computable x) : effectiveStrongDim x = 0 :=
  (tendsto_effectiveDim_ratio_zero_of_computable hm hx).limsup_eq

/-- Witness of dimension `0` over `Fin m` (`2 ≤ m`). -/
theorem exists_effectiveDim_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : ℕ → Fin m, effectiveDim x = 0 ∧ effectiveStrongDim x = 0 :=
  ⟨fun _ ↦ ⟨0, by omega⟩, effectiveDim_eq_zero_of_computable hm (Computable.const _),
    effectiveStrongDim_eq_zero_of_computable hm (Computable.const _)⟩

/-- Canonical bit-to-symbol bijection `Bool → Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- For every Martin-Löf random binary sequence `X : ℕ → Bool`, `boolToFin2 ∘ X : ℕ → Fin 2` has
complexity density tending to `1`. -/
theorem tendsto_effectiveDim_ratio_one_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) :
    Tendsto (fun n : ℕ ↦ (typedPrefixComplexity (prefixWord (boolToFin2 ∘ X) n) : ℝ) /
      ((n : ℝ) * Real.logb 2 (2 : ℝ))) atTop (𝓝 1) := by
  obtain ⟨d, hd⟩ := hX.isPrefixComplexRandom
  let fin2ToBool : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hret : ∀ b : Bool, fin2ToBool (boolToFin2 b) = b := by rintro (_ | _) <;> rfl
  have hmap_comp : Computable (List.map fin2ToBool) :=
    (Primrec.list_map Primrec.id
      (Primrec.eq.comp Primrec.snd (Primrec.const (1 : Fin 2))).decide.to₂).to_comp
  obtain ⟨c₁, hc₁⟩ := typedPrefixComplexity_map_le hmap_comp
  obtain ⟨c₂, hc₂⟩ := exists_abs_typedPrefixComplexity_sub_prefixComplexity_le
  obtain ⟨c₃, hc₃⟩ := exists_typedPrefixComplexity_list_fin_le 2 le_rfl
  let lower (n : ℕ) : ℝ := 1 - ((d + c₂ + c₁ : ℕ) : ℝ) / (n : ℝ)
  let upper (n : ℕ) : ℝ := 1 + 4 * (Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) + (c₃ : ℝ) / (n : ℝ)
  have hlower : Tendsto lower atTop (𝓝 1) := by
    simpa [lower] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ ((d + c₂ + c₁ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0))
  have hupper : Tendsto upper atTop (𝓝 1) := by
    have h1 := tendsto_logb_add_two_div_atTop.const_mul 4
    have h2 : Tendsto (fun n : ℕ ↦ (c₃ : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [upper, add_assoc] using tendsto_const_nhds.add (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpfx_inv : (prefixWord (boolToFin2 ∘ X) n).map fin2ToBool = prefixWord X n :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [hret]
    have hK_map : typedPrefixComplexity (prefixWord X n) ≤
        typedPrefixComplexity (prefixWord (boolToFin2 ∘ X) n) + c₁ := by
      simpa [hpfx_inv] using hc₁ (prefixWord (boolToFin2 ∘ X) n)
    have hK_eq := (abs_le.mp (hc₂ (prefixWord X n))).1
    have hK_ml := hd n
    have hnat : n ≤ typedPrefixComplexity (prefixWord (boolToFin2 ∘ X) n) + (d + c₂ + c₁) := by
      omega
    have hR : (n : ℝ) - ((d + c₂ + c₁ : ℕ) : ℝ) ≤
        (typedPrefixComplexity (prefixWord (boolToFin2 ∘ X) n) : ℝ) := by
      have hcast : (n : ℝ) ≤ (typedPrefixComplexity (prefixWord (boolToFin2 ∘ X) n) : ℝ) +
          ((d + c₂ + c₁ : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Real.logb_self_eq_one (by norm_num), mul_one]
    have hdiv := div_le_div_of_nonneg_right hR hn_pos.le
    dsimp [lower]
    have hrew : ((n : ℝ) - ((d + c₂ + c₁ : ℕ) : ℝ)) / (n : ℝ) =
        1 - ((d + c₂ + c₁ : ℕ) : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hK := hc₃ (prefixWord (boolToFin2 ∘ X) n)
    push_cast at hK
    rw [length_prefixWord, Real.logb_self_eq_one (by norm_num), mul_one] at hK
    rw [Real.logb_self_eq_one (by norm_num), mul_one]
    have hdiv := div_le_div_of_nonneg_right hK hn_pos.le
    dsimp [upper]
    have hrew : ((n : ℝ) + 4 * Real.logb 2 ((n : ℝ) + 2) + (c₃ : ℝ)) / (n : ℝ) =
        1 + 4 * (Real.logb 2 ((n : ℝ) + 2) / (n : ℝ)) + (c₃ : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith

/-- Every Martin-Löf random `X : ℕ → Bool` maps via `boolToFin2` to a sequence in `ℕ → Fin 2` of
effective Hausdorff dimension `1`. -/
theorem effectiveDim_eq_one_of_isMartinLofRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    effectiveDim (boolToFin2 ∘ X) = 1 :=
  (tendsto_effectiveDim_ratio_one_of_isMartinLofRandom hX).liminf_eq

/-- Every Martin-Löf random `X : ℕ → Bool` maps via `boolToFin2` to a sequence in `ℕ → Fin 2` of
effective strong dimension `1`. -/
theorem effectiveStrongDim_eq_one_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) : effectiveStrongDim (boolToFin2 ∘ X) = 1 :=
  (tendsto_effectiveDim_ratio_one_of_isMartinLofRandom hX).limsup_eq

/-- Witness of dimension `1` on `ℕ → Fin 2`. -/
theorem exists_effectiveDim_eq_one :
    ∃ x : ℕ → Fin 2, effectiveDim x = 1 ∧ effectiveStrongDim x = 1 := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨boolToFin2 ∘ X, effectiveDim_eq_one_of_isMartinLofRandom hX,
    effectiveStrongDim_eq_one_of_isMartinLofRandom hX⟩

end EffectiveAndBillingsleyDimensions

end PaperLib.Computability

end
