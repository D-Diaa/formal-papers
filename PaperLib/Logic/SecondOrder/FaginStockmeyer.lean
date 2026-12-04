/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Fagin.Ordered.Verifier
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import PaperLib.Logic.SecondOrder.AlternationHierarchy
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Fagin.Converse
import CslibFrontier.Computability.Complexity.Fagin.Ordered
import CslibFrontier.Computability.Complexity.Fagin.Small
import CslibFrontier.Computability.Complexity.Fagin.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Logics.FirstOrder.Encoding.PowerBound
import CslibFrontier.Logics.FirstOrder.Encoding.Sum
import CslibFrontier.Logics.SecondOrder.Encoding
import CslibFrontier.Logics.SecondOrder.Projection
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# The Fagin–Stockmeyer Theorem

This module proves the Fagin–Stockmeyer characterization of the polynomial-time hierarchy by
the second-order quantifier alternation hierarchy (`Σ¹_k`, `Π¹_k`):

* **Unordered finite structures**: for every finite relational vocabulary `v` and every `k ≥ 1`,
  an isomorphism-closed class `K` is `Σ¹_k`-definable iff `v.queryLanguage K ∈ Σ^p_k`, and
  `Π¹_k`-definable iff `v.queryLanguage K ∈ Π^p_k`.
* **Canonically ordered finite structures**: for every finite relational vocabulary `v` and every
  `k ≥ 1`, an ordered query `K` is ordered `Σ¹_k`-definable iff `K.encodedLanguage v ∈ Σ^p_k`,
  and ordered `Π¹_k`-definable iff `K.encodedLanguage v ∈ Π^p_k`.

## Main results

* `PaperLib.Logic.SecondOrder.PrenexSentence.queryLanguage_mem_PH`: unordered upper bound.
* `PaperLib.Logic.SecondOrder.PrenexSentence.ordered_encodedLanguage_mem_PH`: ordered upper bound.
* `PaperLib.Logic.SecondOrder.orderedDefinable_of_mem_PH`: ordered lower bound for `k ≥ 1`.
* `PaperLib.Logic.SecondOrder.definable_of_queryLanguage_mem_PH`: unordered lower bound for `k ≥ 1`.
* `PaperLib.Logic.SecondOrder.sigma1Definable_iff_queryLanguage_mem_SigmaP`,
  `PaperLib.Logic.SecondOrder.pi1Definable_iff_queryLanguage_mem_PiP`: **Fagin–Stockmeyer
  theorem** on all finite relational structures.
* `PaperLib.Logic.SecondOrder.orderedSigma1Definable_iff_encodedLanguage_mem_SigmaP`,
  `PaperLib.Logic.SecondOrder.orderedPi1Definable_iff_encodedLanguage_mem_PiP`: **ordered
  Fagin–Stockmeyer theorem** on canonically ordered finite structures.

## References

* R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in:
  *Complexity of Computation*, SIAM–AMS Proceedings, vol. 7, 1974, pp. 43–73.
* L. J. Stockmeyer, *The polynomial-time hierarchy*, Theoretical Computer Science 3 (1976),
  1–22. DOI: `10.1016/0304-3975(76)90061-X`.
* N. Immerman, *Descriptive Complexity*, Springer, 1999, Chapter 7 (Theorem 7.20).
  DOI: `10.1007/978-1-4612-0539-5`.
-/

public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder Language Structure CategoryTheory
open Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

universe u v

/-! ### Fagin–Stockmeyer upper bounds (unordered and ordered) -/

/-- First-order model checking (fixed sentence, finite relational vocabulary) belongs to `P`. -/
private theorem fo_queryLanguage_mem_P {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (φ : L.Sentence) :
    v.queryLanguage {M | M ⊨ φ} ∈ P encStructure := by
  let Φ₀ : ESO.Sentence L := ESO.Sentence.ofSentence φ
  let ℓ : ESO.Sentence.Layout Φ₀ := Classical.choice inferInstance
  refine ⟨fun a => v.checkShape a && ℓ.eval v a (encStructure a).length [] Φ₀.matrix [], ?_,
    fun a => ?_⟩
  · exact ComputableInPolyTime.bool_and' v.computableInPolyTime_checkShape
      (ℓ.computableInPolyTime_eval Φ₀.matrix .id' (ComputableInPolyTime.encoding_length _)
        (ComputableInPolyTime.const []) (ComputableInPolyTime.const []))
  · simp only [Vocabulary.mem_queryLanguage, Bool.and_eq_true, v.checkShape_eq_true_iff,
      ℓ.eval_matrix_eq_true_iff]
    refine and_congr_right fun _ => ?_
    let _ := v.decode a
    have hex :
        @Sentence.Realize _ (Fin a.1) (ℓ.expansion v a (encStructure a).length []) Φ₀.matrix ↔
        Fin a.1 ⊨ φ := by
      let _ := ESO.varLanguage.structure (ℓ.certRel a.1 (encStructure a).length [])
      exact LHom.realize_onSentence (Fin a.1) LHom.sumInl φ
    exact hex.symm

/-- Reorder `(L.sum numericLanguage).sum R` into `(L.sum R).sum numericLanguage`. -/
private abbrev orderedReorderMap (L R : Language) :
    (FO.Ordered.language L).sum R →ᴸ FO.Ordered.language (L.sum R) :=
  PrenexSentence.swapSum L FO.Ordered.numericLanguage R

/-- Inverse reordering `(L.sum R).sum numericLanguage →ᴸ (L.sum numericLanguage).sum R`. -/
private abbrev orderedReorderInvMap (L R : Language) :
    FO.Ordered.language (L.sum R) →ᴸ (FO.Ordered.language L).sum R :=
  PrenexSentence.swapSum L R FO.Ordered.numericLanguage

/-- **Fagin–Stockmeyer upper bound (unordered)**: every `Σ¹_k` sentence has query language in
`Σ^p_k`, and every `Π¹_k` sentence has query language in `Π^p_k`. -/
theorem PrenexSentence.queryLanguage_mem_PH {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) :
    ∀ {q : Bool} {k : ℕ} (Φ : PrenexSentence q k L),
      (if q then v.queryLanguage {M | Φ.Realize M} ∈ SigmaP k encStructure
       else v.queryLanguage {M | Φ.Realize M} ∈ PiP k encStructure)
  | true, 0, .matrix φ => by
    simpa only [↓reduceIte, SigmaP_zero, Realize] using fo_queryLanguage_mem_P v φ
  | false, 0, .matrix φ => by
    simpa only [Bool.false_eq_true, ↓reduceIte, PiP_zero, Realize] using fo_queryLanguage_mem_P v φ
  | true, k + 1, @PrenexSentence.block _ _ _ Var hfin arity body => by
    classical
    let _ := hfin
    let Φ₀ : ESO.Sentence L := ⟨Var, arity, ⊤⟩
    let ℓ : ESO.Sentence.Layout Φ₀ := Classical.choice inferInstance
    let e : Fin (Nat.card Var) ≃ Var := (Finite.equivFin Var).symm
    let v' : Vocabulary (L.sum (ESO.varLanguage arity)) :=
      v.sum (ESO.varLanguage.vocabulary arity e)
    have hbody : v'.queryLanguage {M | body.Realize M} ∈ PiP k encStructure := by
      have := queryLanguage_mem_PH v' body
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using this
    let f : EncodedStructure × List Bool → EncodedStructure := ℓ.witnessInput e
    have hpre : {p : EncodedStructure × List Bool |
        f p ∈ v'.queryLanguage {M | body.Realize M}} ∈ PiP k (encPair encStructure encBits) :=
      PolyTimeReducible.mem_PiP ⟨f, ℓ.computableInPolyTime_witnessInput e, fun _ => Iff.rfl⟩ hbody
    simp only [↓reduceIte]
    refine mem_SigmaP_succ_iff.mpr ⟨ℓ.polynomial, _, hpre, Set.ext fun a => ?_⟩
    simp only [Vocabulary.mem_queryLanguage, Set.mem_ofPred_eq, Realize, f]
    constructor
    · rintro ⟨ha, R, hR⟩
      have hN : 0 < (encStructure a).length := by enc_len [encStructure]
      obtain ⟨w, hw, hcert⟩ := ℓ.exists_certificate (card_le_length_encStructure a) hN R
      refine ⟨w, hw, (ℓ.wellFormed_witnessInput_iff e v a w).mpr ha, ?_⟩
      have hdec := ℓ.decode_witnessInput e v a w ha
      change @PrenexSentence.Realize _ _ _ body (Fin a.1) (v'.decode (ℓ.witnessInput e (a, w)))
      rw [hdec, hcert]
      exact hR
    · rintro ⟨w, _, hwf', hbody'⟩
      have ha := (ℓ.wellFormed_witnessInput_iff e v a w).mp hwf'
      refine ⟨ha, ℓ.certRel a.1 (encStructure a).length w, ?_⟩
      have hdec := ℓ.decode_witnessInput e v a w ha
      change @PrenexSentence.Realize _ _ _ body (Fin a.1) (v'.decode (ℓ.witnessInput e (a, w)))
        at hbody'
      rwa [hdec] at hbody'
  | false, k + 1, Φ => by
    have hneg : v.queryLanguage {M | Φ.neg.Realize M} ∈ SigmaP (k + 1) encStructure := by
      have := queryLanguage_mem_PH v Φ.neg
      simpa only [Bool.not_false, ↓reduceIte] using this
    have hcompl : (v.queryLanguage {M | Φ.neg.Realize M})ᶜ ∈ PiP (k + 1) encStructure :=
      compl_mem_PiP_iff.mpr hneg
    have hwf : {a | v.WellFormed a} ∈ PiP (k + 1) encStructure := by
      refine PiP_mono (Nat.zero_le _) ?_
      dsimp only
      rw [PiP_zero]
      exact ⟨v.checkShape, v.computableInPolyTime_checkShape,
        fun a => (v.checkShape_eq_true_iff a).symm⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert inter_mem_PiP hwf hcompl using 1
    ext a
    simp only [Vocabulary.mem_queryLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, PrenexSentence.realize_neg]
    tauto
termination_by q k _ => 2 * k + if q then 0 else 1

/-- **Fagin–Stockmeyer upper bound (ordered)**: every ordered `Σ¹_k` sentence has encoded
language in `Σ^p_k`, and every ordered `Π¹_k` sentence has encoded language in `Π^p_k`. -/
theorem PrenexSentence.ordered_encodedLanguage_mem_PH {L : Language} [L.IsRelational]
    (v : Vocabulary L) :
    ∀ {q : Bool} {k : ℕ} (Φ : PrenexSentence q k (FO.Ordered.language L)),
      (if q then
        FO.Ordered.Query.encodedLanguage {M : FO.Ordered.Structure L | Φ.Realize M} v ∈
          SigmaP k encStructure
       else
        FO.Ordered.Query.encodedLanguage {M : FO.Ordered.Structure L | Φ.Realize M} v ∈
          PiP k encStructure)
  | true, 0, .matrix φ => by
    have hEq : FO.Ordered.Query.encodedLanguage
        {M | (PrenexSentence.matrix (q := true) φ).Realize M} v =
        FO.Ordered.queryLanguage v φ := by
      ext a
      by_cases hn : 2 ≤ a.1
      · let _ : Fact (2 ≤ a.1) := ⟨hn⟩
        rw [FO.Ordered.mem_queryLanguage]
        simp only [FO.Ordered.Query.encodedLanguage, Set.mem_ofPred_eq, Realize,
          FO.Ordered.decoded]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hn, h2⟩⟩
      · simp only [FO.Ordered.Query.encodedLanguage, Set.mem_ofPred_eq,
          FO.Ordered.notMem_queryLanguage_of_lt_two v (Nat.lt_of_not_le hn) φ, iff_false]
        rintro ⟨_, h2, _⟩; exact hn h2
    simp only [↓reduceIte, SigmaP_zero, hEq]
    exact L_subset_P (FO.Ordered.queryLanguage_mem_L v φ)
  | false, 0, .matrix φ => by
    have hEq : FO.Ordered.Query.encodedLanguage
        {M | (PrenexSentence.matrix (q := false) φ).Realize M} v =
        FO.Ordered.queryLanguage v φ := by
      ext a
      by_cases hn : 2 ≤ a.1
      · let _ : Fact (2 ≤ a.1) := ⟨hn⟩
        rw [FO.Ordered.mem_queryLanguage]
        simp only [FO.Ordered.Query.encodedLanguage, Set.mem_ofPred_eq, Realize,
          FO.Ordered.decoded]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hn, h2⟩⟩
      · simp only [FO.Ordered.Query.encodedLanguage, Set.mem_ofPred_eq,
          FO.Ordered.notMem_queryLanguage_of_lt_two v (Nat.lt_of_not_le hn) φ, iff_false]
        rintro ⟨_, h2, _⟩; exact hn h2
    simp only [Bool.false_eq_true, ↓reduceIte, PiP_zero, hEq]
    exact L_subset_P (FO.Ordered.queryLanguage_mem_L v φ)
  | true, k + 1, @PrenexSentence.block _ _ _ Var hfin arity body => by
    classical
    let _ := hfin
    let Φ₀ : ESO.Sentence (FO.Ordered.language L) := ⟨Var, arity, ⊤⟩
    let ℓ : ESO.Sentence.Layout Φ₀ := Classical.choice inferInstance
    let e : Fin (Nat.card Var) ≃ Var := (Finite.equivFin Var).symm
    let v' : Vocabulary (L.sum (ESO.varLanguage arity)) :=
      v.sum (ESO.varLanguage.vocabulary arity e)
    let body' : PrenexSentence false k (FO.Ordered.language (L.sum (ESO.varLanguage arity))) :=
      body.mapLHom (orderedReorderMap L (ESO.varLanguage arity))
    have hbody :
        FO.Ordered.Query.encodedLanguage {M | body'.Realize M} v' ∈ PiP k encStructure := by
      have := ordered_encodedLanguage_mem_PH v' body'
      simpa only [Bool.false_eq_true, ↓reduceIte] using this
    let f : EncodedStructure × List Bool → EncodedStructure := ℓ.witnessInput e
    have hpre : {p : EncodedStructure × List Bool |
        f p ∈ FO.Ordered.Query.encodedLanguage {M | body'.Realize M} v'} ∈
        PiP k (encPair encStructure encBits) :=
      PolyTimeReducible.mem_PiP ⟨f, ℓ.computableInPolyTime_witnessInput e, fun _ => Iff.rfl⟩ hbody
    simp only [↓reduceIte]
    refine mem_SigmaP_succ_iff.mpr ⟨ℓ.polynomial, _, hpre, Set.ext fun a => ?_⟩
    simp only [FO.Ordered.Query.encodedLanguage, FO.Ordered.decoded, Set.mem_ofPred_eq, Realize, f]
    constructor
    · rintro ⟨ha, hn, R, hR⟩
      have hN : 0 < (encStructure a).length := by enc_len [encStructure]
      obtain ⟨w, hw, hcert⟩ := ℓ.exists_certificate (card_le_length_encStructure a) hN R
      refine ⟨w, hw, (ℓ.wellFormed_witnessInput_iff e v a w).mpr ha, hn, ?_⟩
      let _ : Fact (2 ≤ a.1) := ⟨hn⟩
      let _ := v.decode a
      let _ := ESO.varLanguage.structure R
      change @PrenexSentence.Realize _ _ _ body' (Fin a.1)
        (@sumStructure _ _ (Fin a.1) (v'.decode (ℓ.witnessInput e (a, w))) _)
      rw [ℓ.decode_witnessInput e v a w ha, hcert]
      exact (body.realize_mapLHom (orderedReorderMap L (ESO.varLanguage arity)) (Fin a.1)).mpr hR
    · rintro ⟨w, _, hwf', hn, hbody'⟩
      have ha := (ℓ.wellFormed_witnessInput_iff e v a w).mp hwf'
      refine ⟨ha, hn, ℓ.certRel a.1 (encStructure a).length w, ?_⟩
      let _ : Fact (2 ≤ a.1) := ⟨hn⟩
      let _ := v.decode a
      let _ := ESO.varLanguage.structure (ℓ.certRel a.1 (encStructure a).length w)
      change @PrenexSentence.Realize _ _ _ body' (Fin a.1)
        (@sumStructure _ _ (Fin a.1) (v'.decode (ℓ.witnessInput e (a, w))) _) at hbody'
      rw [ℓ.decode_witnessInput e v a w ha] at hbody'
      exact (body.realize_mapLHom (orderedReorderMap L (ESO.varLanguage arity)) (Fin a.1)).mp hbody'
  | false, k + 1, Φ => by
    have hneg := ordered_encodedLanguage_mem_PH v Φ.neg
    simp only [Bool.not_false, ↓reduceIte] at hneg
    have hcompl : (FO.Ordered.Query.encodedLanguage {M | Φ.neg.Realize M} v)ᶜ ∈
        PiP (k + 1) encStructure :=
      compl_mem_PiP_iff.mpr hneg
    have hwf : {a : EncodedStructure | v.WellFormed a ∧ 2 ≤ a.1} ∈ PiP (k + 1) encStructure := by
      refine PiP_mono (Nat.zero_le _) ?_
      dsimp only
      rw [PiP_zero]
      exact ⟨fun a => v.checkShape a && decide (2 ≤ a.1),
        ComputableInPolyTime.bool_and' v.computableInPolyTime_checkShape
          (ComputableInPolyTime.unary_le.comp
            ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))),
        fun a => by simp [v.checkShape_eq_true_iff]⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert inter_mem_PiP hwf hcompl using 1
    ext a
    simp only [FO.Ordered.Query.encodedLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, PrenexSentence.realize_neg]
    constructor
    · rintro ⟨ha, hn, hΦ⟩
      exact ⟨⟨ha, hn⟩, fun ⟨_, _, hneg⟩ => hneg hΦ⟩
    · rintro ⟨⟨ha, hn⟩, hnot⟩
      refine ⟨ha, hn, ?_⟩
      by_contra hΦ
      exact hnot ⟨ha, hn, hΦ⟩
termination_by q k _ => 2 * k + if q then 0 else 1

/-! ### Fagin–Stockmeyer lower bounds (ordered, then unordered) -/

/-- **Ordered Fagin–Stockmeyer lower bound**: for every `k ≥ 1`, ordered queries in `Σ^p_k`
(resp. `Π^p_k`) are definable in ordered `Σ¹_k` (resp. `Π¹_k`). -/
theorem orderedDefinable_of_mem_PH :
    ∀ (k : ℕ), 1 ≤ k → ∀ {L : Language} [L.IsRelational] (v : Vocabulary L)
      (K : FO.Ordered.Query L),
      (K.encodedLanguage v ∈ SigmaP k encStructure → OrderedSigma1Definable k K) ∧
      (K.encodedLanguage v ∈ PiP k encStructure → OrderedPi1Definable k K)
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, _, L, _, v, K => by
    constructor
    · intro h
      rw [SigmaP_one] at h
      exact orderedSigma1Definable_one_iff_esoDefinable.mpr
        (FO.Ordered.ESODefinable.of_encodedLanguage_mem_NP v h)
    · intro h
      have hcompl : Kᶜ.encodedLanguage v ∈ SigmaP 1 encStructure := by
        rw [SigmaP_one]
        have h1 : (K.encodedLanguage v)ᶜ ∈ NP encStructure :=
          (PiP_one_eq_coNP (enc := encStructure) ▸ h) |> mem_coNP.mp |> (by
            simpa only [compl_compl] using ·)
        have hwf : {a : EncodedStructure | v.WellFormed a ∧ 2 ≤ a.1} ∈ NP encStructure :=
          P_subset_NP ⟨fun a => v.checkShape a && decide (2 ≤ a.1),
            ComputableInPolyTime.bool_and' v.computableInPolyTime_checkShape
              (ComputableInPolyTime.unary_le.comp
                ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))),
            fun a => by simp [v.checkShape_eq_true_iff]⟩
        have hinter : ({a : EncodedStructure | v.WellFormed a ∧ 2 ≤ a.1} ∩
            (K.encodedLanguage v)ᶜ) ∈ NP encStructure := by
          rw [← SigmaP_one] at h1 hwf ⊢; exact inter_mem_SigmaP hwf h1
        convert hinter using 1
        ext a
        simp only [FO.Ordered.Query.encodedLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨ha, hn, hK⟩; exact ⟨⟨ha, hn⟩, fun ⟨_, _, h⟩ => hK h⟩
        · rintro ⟨⟨ha, hn⟩, hnot⟩; exact ⟨ha, hn, fun h => hnot ⟨ha, hn, h⟩⟩
      exact orderedSigma1Definable_compl_iff.mp
        (orderedSigma1Definable_one_iff_esoDefinable.mpr
          (FO.Ordered.ESODefinable.of_encodedLanguage_mem_NP v (SigmaP_one ▸ hcompl)))
  | k + 2, _, L, _, v, K => by
    have ih := fun {L' : Language} [L'.IsRelational] =>
      orderedDefinable_of_mem_PH (k + 1) (Nat.le_add_left 1 k) (L := L')
    have hSigma : ∀ {L' : Language} [L'.IsRelational] (v' : Vocabulary L')
        (K' : FO.Ordered.Query L'),
        K'.encodedLanguage v' ∈ SigmaP (k + 2) encStructure →
          OrderedSigma1Definable (k + 2) K' := by
      intro L' _ v' K' hS
      obtain ⟨p, B, hB, hAB⟩ := exists_mem_PiP_of_mem_SigmaP_succ hS
      obtain ⟨r, _, _, hpow⟩ := v'.exists_pow_bound (fun n => p.eval n) (by fun_prop)
      let unitEquiv : Fin 1 ≃ Unit :=
        ⟨fun _ => (), fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      let L_ext := L'.sum (ESO.varLanguage (fun _ : Unit => r))
      let v_ext := v'.sum (ESO.varLanguage.vocabulary (fun _ : Unit => r) unitEquiv)
      let rSym : (n : ℕ) × L_ext.Relations n :=
        ⟨r, Sum.inr (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
      let K_ext : FO.Ordered.Query L_ext := {M |
        let a := FO.Ordered.encode v' ⟨M.size, M.size_ge_two,
          (LHom.sumInl : L' →ᴸ L_ext).reduct M⟩
        let tab := v_ext.table (FO.Ordered.encode v_ext M) rSym
        (a, tab.take (p.eval (encStructure a).length)) ∈ B}
      have hK_ext : K_ext.encodedLanguage v_ext ∈ PiP (k + 1) encStructure := by
        let g : EncodedStructure → EncodedStructure × List Bool := fun a_ext =>
          let a : EncodedStructure := (a_ext.1, a_ext.2.take v'.count)
          (a, (a_ext.2.getD v'.count []).take (p.eval (encStructure a).length))
        have hg : ComputableInPolyTime g encStructure (encPair encStructure encBits) := by
          have ha : ComputableInPolyTime (fun x : EncodedStructure => (x.1, x.2.take v'.count))
              encStructure encStructure :=
            (ComputableInPolyTime.fst _ _).prod
              (ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.snd _ _)
                (ComputableInPolyTime.const v'.count))
          exact ha.prod (ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
              (ComputableInPolyTime.const v'.count) [])
            ((ComputableInPolyTime.unary_eval p).comp
              ((ComputableInPolyTime.encoding_length encStructure).comp ha)))
        have hpre : {a_ext | g a_ext ∈ B} ∈ PiP (k + 1) encStructure :=
          PolyTimeReducible.mem_PiP ⟨g, hg, fun _ => Iff.rfl⟩ hB
        have hwf : {a_ext : EncodedStructure | v_ext.WellFormed a_ext ∧ 2 ≤ a_ext.1} ∈
            PiP (k + 1) encStructure := by
          refine PiP_mono (Nat.zero_le _) ?_
          dsimp only
          rw [PiP_zero]
          exact ⟨fun a => v_ext.checkShape a && decide (2 ≤ a.1),
            ComputableInPolyTime.bool_and' v_ext.computableInPolyTime_checkShape
              (ComputableInPolyTime.unary_le.comp
                ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))),
            fun a => by simp [v_ext.checkShape_eq_true_iff]⟩
        convert inter_mem_PiP hwf hpre using 1
        ext a_ext
        simp only [FO.Ordered.Query.encodedLanguage, Set.mem_inter_iff, Set.mem_ofPred_eq, K_ext]
        have hiff : v_ext.WellFormed a_ext → ∀ (hn : 2 ≤ a_ext.1),
            (let a := FO.Ordered.encode v' ⟨(FO.Ordered.decoded v_ext a_ext hn).size,
                (FO.Ordered.decoded v_ext a_ext hn).size_ge_two,
                (LHom.sumInl : L' →ᴸ L_ext).reduct (FO.Ordered.decoded v_ext a_ext hn)⟩
             let tab := v_ext.table (FO.Ordered.encode v_ext (FO.Ordered.decoded v_ext a_ext hn))
               rSym
             (a, tab.take (p.eval (encStructure a).length)) ∈ B) ↔ g a_ext ∈ B := by
          intro hwf_ext hn
          let M_dec := FO.Ordered.decoded v_ext a_ext hn
          have heq_enc : FO.Ordered.encode v_ext M_dec = a_ext :=
            (v_ext.wellFormed_iff a_ext).mp hwf_ext
          have hv_cnt : v_ext.count = v'.count + 1 := rfl
          have ha_eq : FO.Ordered.encode v' ⟨M_dec.size, M_dec.size_ge_two,
              (LHom.sumInl : L' →ᴸ L_ext).reduct M_dec⟩ =
              (a_ext.1, a_ext.2.take v'.count) := by
            refine Prod.ext rfl (List.ext_getElem ?_ fun i hi₁ hi₂ => ?_)
            · have := hwf_ext.1; simp [FO.Ordered.encode, Vocabulary.encode]; omega
            · have hi_lt : i < a_ext.2.length := by
                have := hwf_ext.1; simp [FO.Ordered.encode, Vocabulary.encode] at hi₁; omega
              have hi_v : i < v'.count := by
                simpa [FO.Ordered.encode, Vocabulary.encode] using hi₁
              simp only [FO.Ordered.encode, Vocabulary.encode, List.getElem_ofFn,
                List.getElem_take]
              refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
              · have h2 := hwf_ext.2
                  (Fin.castAdd (ESO.varLanguage.vocabulary (fun _ : Unit => r) unitEquiv).count
                    ⟨i, hi_v⟩)
                dsimp only [v_ext] at h2
                rw [Vocabulary.arity_sum_castAdd] at h2
                simp only [Fin.val_castAdd] at h2
                rw [List.getD_eq_getElem _ _ hi_lt] at h2
                rw [Vocabulary.length_relTable]
                simpa [Vocabulary.arity, M_dec, FO.Ordered.decoded] using h2.symm
              · simp only [Vocabulary.relTable, List.getElem_ofFn]
                have hj₁' : j < a_ext.1 ^ (v'.symbol ⟨i, hi_v⟩).1 := by
                  simpa [Vocabulary.relTable, M_dec, FO.Ordered.decoded] using hj₁
                have hdec : (v_ext.decode a_ext).RelMap (Sum.inl (v'.symbol ⟨i, hi_v⟩).2)
                    (finFunctionFinEquiv.symm ⟨j, hj₁'⟩) ↔
                    a_ext.2[i][j] = true := by
                  have hrel := v_ext.relMap_decode a_ext (Sum.inl (v'.symbol ⟨i, hi_v⟩).2)
                    (finFunctionFinEquiv.symm ⟨j, hj₁'⟩)
                  have hidx : v_ext.index ⟨_, Sum.inl (v'.symbol ⟨i, hi_v⟩).2⟩ = i :=
                    (Vocabulary.index_sum_inl v' _ (v'.symbol ⟨i, hi_v⟩)).trans
                      (by simp [Vocabulary.index])
                  refine hrel.trans ?_
                  simp only [Vocabulary.table, hidx, List.getD_eq_getElem _ _ hi_lt,
                    tupleIndex_symm]
                  rw [List.getD_eq_getElem _ _ hj₂]
                classical
                cases hb : a_ext.2[i][j]
                · exact decide_eq_false fun h => by
                    have := hdec.mp h; rw [hb] at this; exact Bool.false_ne_true this
                · exact decide_eq_true (hdec.mpr hb)
          have htab_eq : v_ext.table a_ext rSym = a_ext.2.getD v'.count [] := by
            let rVar : (n : ℕ) × (ESO.varLanguage (fun _ : Unit => r)).Relations n :=
              ⟨r, (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
            have hidx : v_ext.index rSym = v'.count :=
              (Vocabulary.index_sum_inr v' _ rVar).trans (by
                rw [ESO.varLanguage.index_vocabulary]; rfl)
            simp only [Vocabulary.table, hidx]
          rw [heq_enc, ha_eq, htab_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, (hiff h1 h2).mp h3⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, (hiff h1 h2).mpr h3⟩⟩
      obtain ⟨Ψ, hΨ⟩ := (ih v_ext K_ext).2 hK_ext
      refine ⟨.block (fun _ : Unit => r)
        (Ψ.mapLHom (orderedReorderInvMap L' (ESO.varLanguage (fun _ : Unit => r)))), fun M => ?_⟩
      rw [PrenexSentence.realize_block_true]
      have hM : M ∈ K' ↔ ∃ w : List Bool,
          w.length = p.eval (encStructure (FO.Ordered.encode v' M)).length ∧
            (FO.Ordered.encode v' M, w) ∈ B := by
        rw [← FO.Ordered.mem_encodedLanguage_encode v' K' M, hAB]
      rw [hM]
      constructor
      · rintro ⟨w, hw, hwB⟩
        let R : ∀ _ : Unit, Set (Fin r → Fin M.size) :=
          fun _ => {x | w.getD (tupleIndex x) false = true}
        refine ⟨R, ?_⟩
        let _ := ESO.varLanguage.structure R
        rw [Ψ.realize_mapLHom (orderedReorderInvMap L' _)]
        let M_ext : FO.Ordered.Structure L_ext := ⟨M.size, M.size_ge_two,
          @sumStructure L' (ESO.varLanguage (fun _ : Unit => r)) (Fin M.size) M.input
            (ESO.varLanguage.structure R)⟩
        refine (hΨ M_ext).mp ?_
        have hlen_lt : p.eval (encStructure (FO.Ordered.encode v' M)).length < M.size ^ r :=
          hpow (FO.Ordered.encode v' M) (v'.wellFormed_encode M (Equiv.refl _)) M.size_ge_two
        have htake : (v_ext.table (FO.Ordered.encode v_ext M_ext) rSym).take
            (p.eval (encStructure (FO.Ordered.encode v' M)).length) = w := by
          have htab := v_ext.table_encode (M := M_ext) (Equiv.refl _) rSym
          dsimp only [FO.Ordered.encode] at htab ⊢
          rw [htab]
          have hlen_eq : (List.take (p.eval (encStructure (FO.Ordered.encode v' M)).length)
              (Vocabulary.relTable (Fin M_ext.size) (Equiv.refl (Fin M_ext.size)) rSym)).length =
              w.length := by
            rw [List.length_take, Vocabulary.length_relTable, hw]
            exact Nat.min_eq_left (Nat.le_of_lt hlen_lt)
          refine List.ext_getElem hlen_eq fun j hj₁ hj₂ => ?_
          simp only [List.getElem_take, Vocabulary.relTable, List.getElem_ofFn]
          have hj_lt : j < M_ext.size ^ r := by
            simpa [M_ext] using lt_of_lt_of_le hj₂ (hw ▸ Nat.le_of_lt hlen_lt)
          have hrel : (M_ext.input).RelMap rSym.snd (finFunctionFinEquiv.symm ⟨j, hj_lt⟩) ↔
              w[j] = true := by
            change w.getD (tupleIndex (finFunctionFinEquiv.symm ⟨j, hj_lt⟩)) false = true ↔ _
            rw [tupleIndex_symm, List.getD_eq_getElem _ _ hj₂]
          classical
          cases hb : w[j]
          · exact decide_eq_false (by simp [hrel, hb])
          · exact decide_eq_true (by simp [hrel, hb])
        have hM_reduct : (⟨M_ext.size, M_ext.size_ge_two,
            (LHom.sumInl : L' →ᴸ L_ext).reduct M_ext⟩ : FO.Ordered.Structure L') = M :=
          FO.Ordered.Structure.ext rfl fun _ _ => Iff.rfl
        change (FO.Ordered.encode v' ⟨M_ext.size, M_ext.size_ge_two,
            (LHom.sumInl : L' →ᴸ L_ext).reduct M_ext⟩,
          (v_ext.table (FO.Ordered.encode v_ext M_ext) rSym).take _) ∈ B
        rw [hM_reduct, htake]
        exact hwB
      · rintro ⟨R, hR⟩
        let _ := ESO.varLanguage.structure R
        rw [Ψ.realize_mapLHom (orderedReorderInvMap L' _)] at hR
        let M_ext : FO.Ordered.Structure L_ext := ⟨M.size, M.size_ge_two,
          @sumStructure L' (ESO.varLanguage (fun _ : Unit => r)) (Fin M.size) M.input
            (ESO.varLanguage.structure R)⟩
        have hMext := (hΨ M_ext).mpr hR
        have hlen_lt : p.eval (encStructure (FO.Ordered.encode v' M)).length < M.size ^ r :=
          hpow (FO.Ordered.encode v' M) (v'.wellFormed_encode M (Equiv.refl _)) M.size_ge_two
        refine ⟨(v_ext.table (FO.Ordered.encode v_ext M_ext) rSym).take
          (p.eval (encStructure (FO.Ordered.encode v' M)).length), ?_, hMext⟩
        have htab := v_ext.table_encode (M := M_ext) (Equiv.refl _) rSym
        rw [List.length_take]
        dsimp only [FO.Ordered.encode] at htab ⊢
        rw [htab, Vocabulary.length_relTable]
        exact Nat.min_eq_left (Nat.le_of_lt hlen_lt)
    refine ⟨hSigma v K, fun hPi => ?_⟩
    have hcompl : Kᶜ.encodedLanguage v ∈ SigmaP (k + 2) encStructure := by
      have h1 : (K.encodedLanguage v)ᶜ ∈ SigmaP (k + 2) encStructure :=
        compl_mem_SigmaP_iff.mpr hPi
      have hwf : {a : EncodedStructure | v.WellFormed a ∧ 2 ≤ a.1} ∈
          SigmaP (k + 2) encStructure := by
        refine SigmaP_mono (Nat.zero_le _) ?_
        dsimp only
        rw [SigmaP_zero]
        exact ⟨fun a => v.checkShape a && decide (2 ≤ a.1),
          ComputableInPolyTime.bool_and' v.computableInPolyTime_checkShape
            (ComputableInPolyTime.unary_le.comp
              ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))),
          fun a => by simp [v.checkShape_eq_true_iff]⟩
      convert inter_mem_SigmaP hwf h1 using 1
      ext a
      simp only [FO.Ordered.Query.encodedLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ha, hn, hK⟩; exact ⟨⟨ha, hn⟩, fun ⟨_, _, h⟩ => hK h⟩
      · rintro ⟨⟨ha, hn⟩, hnot⟩; exact ⟨ha, hn, fun h => hnot ⟨ha, hn, h⟩⟩
    exact orderedSigma1Definable_compl_iff.mp (hSigma v Kᶜ hcompl)

/-! ### Unordered Fagin–Stockmeyer lower bound -/

private def checkStrictLinearOrder (n : ℕ) (ltTab : List Bool) : Bool :=
  (List.range n).all (fun a => !ltTab.getD (a + n * a) false) &&
  (List.range n).all (fun a => (List.range n).all fun b => (List.range n).all fun c =>
    !(ltTab.getD (a + n * b) false && ltTab.getD (b + n * c) false) ||
      ltTab.getD (a + n * c) false) &&
  (List.range n).all (fun a => (List.range n).all fun b =>
    ltTab.getD (a + n * b) false || (a == b) || ltTab.getD (b + n * a) false)

private theorem checkStrictLinearOrder_eq_true_iff (n : ℕ) (ltTab : List Bool) :
    checkStrictLinearOrder n ltTab = true ↔
      (∀ a < n, ltTab.getD (a + n * a) false ≠ true) ∧
      (∀ a < n, ∀ b < n, ∀ c < n,
        ltTab.getD (a + n * b) false = true →
        ltTab.getD (b + n * c) false = true →
        ltTab.getD (a + n * c) false = true) ∧
      (∀ a < n, ∀ b < n,
        ltTab.getD (a + n * b) false = true ∨ a = b ∨ ltTab.getD (b + n * a) false = true) := by
  simp only [checkStrictLinearOrder, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, Bool.eq_false_iff, or_assoc, and_assoc]
  constructor
  · rintro ⟨hirr, htr, htri⟩
    refine ⟨hirr, fun a ha b hb c hc h1 h2 => ?_, htri⟩
    rcases htr a ha b hb c hc with h | h
    · exact absurd ((Bool.and_eq_true _ _).mpr ⟨h1, h2⟩) h
    · exact h
  · rintro ⟨hirr, htr, htri⟩
    refine ⟨hirr, fun a ha b hb c hc => ?_, htri⟩
    by_cases h1 : ltTab.getD (a + n * b) false = true
    · by_cases h2 : ltTab.getD (b + n * c) false = true
      · exact .inr (htr a ha b hb c hc h1 h2)
      · exact .inl fun h => h2 ((Bool.and_eq_true _ _).mp h).2
    · exact .inl fun h => h1 ((Bool.and_eq_true _ _).mp h).1

private def orderRank (n : ℕ) (ltTab : List Bool) (i : ℕ) : ℕ :=
  ((List.range n).filter fun j => ltTab.getD (j + n * i) false).length

private def invOrderRank (n : ℕ) (ltTab : List Bool) (k : ℕ) : ℕ :=
  ((List.range n).filter fun i => orderRank n ltTab i == k).headD 0

private def reindexIndex (n : ℕ) (inv : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, cur => inv (cur % n) + n * reindexIndex n inv m (cur / n)

private def reindexTable (n : ℕ) (inv : ℕ → ℕ) (d : ℕ) (tab : List Bool) : List Bool :=
  (List.range (n ^ d)).map fun idx => tab.getD (reindexIndex n inv d idx) false

private theorem finFunctionFinEquiv_symm_cast {a b r : ℕ} (h : a = b) (j : ℕ) (h1 : j < a ^ r)
    (h2 : j < b ^ r) (t : Fin r) :
    finCongr h (finFunctionFinEquiv.symm ⟨j, h1⟩ t) = finFunctionFinEquiv.symm ⟨j, h2⟩ t := by
  subst h; rfl

private theorem computableInPolyTime_ltGetD :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × ℕ) => q.1.2.getD (q.2.1 + q.1.1 * q.2.2) false)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encBool :=
  ComputableInPolyTime.bitsGetDWithInput
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    false

private theorem computableInPolyTime_checkStrictLinearOrder (c : ℕ) :
    ComputableInPolyTime
      (fun a : EncodedStructure => checkStrictLinearOrder a.1 (a.2.getD c []))
      encStructure encBool := by
  open ComputableInPolyTime in
  have h1 : ComputableInPolyTime (fun a : EncodedStructure => a.1) encStructure encUnary :=
    fst _ _
  have h2 : ComputableInPolyTime (fun a : EncodedStructure => a.2.getD c [])
      encStructure encBits :=
    listGetDWithInput (snd _ _) (const c) []
  have hbase : ComputableInPolyTime
      (fun q : ℕ × List Bool => checkStrictLinearOrder q.1 q.2)
      (encPair encUnary encBits) encBool := by
    unfold checkStrictLinearOrder
    have hirr : ComputableInPolyTime
        (fun q : ℕ × List Bool => (List.range q.1).all fun a => !q.2.getD (a + q.1 * a) false)
        (encPair encUnary encBits) encBool :=
      allWith (bool_not.comp (computableInPolyTime_ltGetD.comp
        ((fst _ _).prod ((snd _ _).prod (snd _ _))))) id' (range.comp (fst _ _))
    have htrC : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
          !(q.1.1.2.getD (q.1.2.1 + q.1.1.1 * q.1.2.2) false &&
            q.1.1.2.getD (q.1.2.2 + q.1.1.1 * q.2) false) ||
            q.1.1.2.getD (q.1.2.1 + q.1.1.1 * q.2) false)
        (encPair (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encUnary)
        encBool :=
      bool_or'
        (bool_not.comp (bool_and' (computableInPolyTime_ltGetD.comp (fst _ _))
          (computableInPolyTime_ltGetD.comp
            (((fst _ _).comp (fst _ _)).prod
              (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _))))))
        (computableInPolyTime_ltGetD.comp
          (((fst _ _).comp (fst _ _)).prod
            (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _))))
    have htrB : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ =>
          (List.range p.1.1).all fun b => (List.range p.1.1).all fun c =>
            !(p.1.2.getD (p.2 + p.1.1 * b) false && p.1.2.getD (b + p.1.1 * c) false) ||
              p.1.2.getD (p.2 + p.1.1 * c) false)
        (encPair (encPair encUnary encBits) encUnary) encBool :=
      allWith
        (allWith htrC
          (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
          (range.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
        id'
        (range.comp ((fst _ _).comp (fst _ _)))
    have htr : ComputableInPolyTime
        (fun q : ℕ × List Bool =>
          (List.range q.1).all fun a => (List.range q.1).all fun b => (List.range q.1).all fun c =>
            !(q.2.getD (a + q.1 * b) false && q.2.getD (b + q.1 * c) false) ||
              q.2.getD (a + q.1 * c) false)
        (encPair encUnary encBits) encBool :=
      allWith htrB id' (range.comp (fst _ _))
    have htriB : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × ℕ) × ℕ =>
          p.1.1.2.getD (p.1.2 + p.1.1.1 * p.2) false || (p.1.2 == p.2) ||
            p.1.1.2.getD (p.2 + p.1.1.1 * p.1.2) false)
        (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
      bool_or'
        (bool_or'
          (computableInPolyTime_ltGetD.comp
            (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))))
          (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _)))
        (computableInPolyTime_ltGetD.comp
          (((fst _ _).comp (fst _ _)).prod ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
    have htri : ComputableInPolyTime
        (fun q : ℕ × List Bool =>
          (List.range q.1).all fun a => (List.range q.1).all fun b =>
            q.2.getD (a + q.1 * b) false || (a == b) || q.2.getD (b + q.1 * a) false)
        (encPair encUnary encBits) encBool :=
      allWith (allWith htriB id' (range.comp ((fst _ _).comp (fst _ _))))
        id' (range.comp (fst _ _))
    exact bool_and' (bool_and' hirr htr) htri
  exact hbase.comp (h1.prod h2)

private theorem computableInPolyTime_orderRank :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => orderRank q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  open ComputableInPolyTime in
  unfold orderRank
  exact (length_list encUnary).comp
    (filterWith
      (computableInPolyTime_ltGetD.comp
        (((fst _ _).comp (fst _ _)).prod ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
      id' (range.comp ((fst _ _).comp (fst _ _))))

private theorem computableInPolyTime_invOrderRank :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => invOrderRank q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  open ComputableInPolyTime in
  unfold invOrderRank
  exact (headD (encA := encUnary) 0).comp
    (filterWith
      (unary_beq
        (computableInPolyTime_orderRank.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
        ((snd _ _).comp (fst _ _)))
      id' (range.comp ((fst _ _).comp (fst _ _))))

private theorem computableInPolyTime_reindexTable (d : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        reindexTable q.1.1 (invOrderRank q.1.1 q.1.2) d q.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  have hgo : ∀ m : ℕ,
      ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          reindexIndex q.1.1 (invOrderRank q.1.1 q.1.2) m q.2)
        (encPair (encPair encUnary encBits) encUnary) encUnary := by
    intro m
    induction m with
    | zero => exact ComputableInPolyTime.const 0
    | succ m ihm =>
      have hdiv : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => q.2 / q.1.1)
          (encPair (encPair encUnary encBits) encUnary) encUnary := by fun_prop
      have hmod : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => q.2 % q.1.1)
          (encPair (encPair encUnary encBits) encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.unary_add'
        (computableInPolyTime_invOrderRank.comp ((ComputableInPolyTime.fst _ _).prod hmod))
        (ComputableInPolyTime.unary_mul'
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (ihm.comp ((ComputableInPolyTime.fst _ _).prod hdiv)))
  unfold reindexTable
  have h1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encUnary
  have h2 := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBits) encUnary
  have hmap : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (List.range (q.1.1 ^ d)).map fun idx =>
          q.2.getD (reindexIndex q.1.1 (invOrderRank q.1.1 q.1.2) d idx) false)
      (encPair (encPair encUnary encBits) encBits) (encList encBool) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp h1)
        ((hgo d).comp (((ComputableInPolyTime.fst _ _).comp h1).prod h2)) false)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.unary_pow d).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  exact (bits_encList_polyTime encBool).2.comp hmap

private def orderedExtClass {L' : Language} (v' : Vocabulary L')
    (p : Polynomial ℕ) (B : Set (EncodedStructure × List Bool)) (r : ℕ) :
    Set (Bundled.{0} ((L'.sum ESO.orderLanguage).sum
      (ESO.varLanguage (fun _ : Unit => r))).Structure) :=
  let L_ord := L'.sum ESO.orderLanguage
  let L_ext := L_ord.sum (ESO.varLanguage (fun _ : Unit => r))
  let embL : L' →ᴸ L_ext := (LHom.sumInl : L_ord →ᴸ L_ext).comp (LHom.sumInl : L' →ᴸ L_ord)
  let rSym : (n : ℕ) × L_ext.Relations n :=
    ⟨r, Sum.inr (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
  {M | 2 ≤ Nat.card M ∧
    ∃ (e : M ≃ Fin (Nat.card M)),
      (∀ x : Fin 2 → M,
        RelMap (L := L_ext) (Sum.inl (Sum.inr ESO.ltSym)) x ↔ e (x 0) < e (x 1)) ∧
      let a := @Vocabulary.encode L' v' M (embL.reduct M) _ e
      let w := (@Vocabulary.relTable L_ext M _ _ e rSym).take (p.eval (encStructure a).length)
      (a, w) ∈ B}

private theorem orderedExtClass_isoClosed {L' : Language} (v' : Vocabulary L')
    (p : Polynomial ℕ) (B : Set (EncodedStructure × List Bool)) (r : ℕ) :
    IsoClosed (orderedExtClass v' p B r) := by
  let L_ord := L'.sum ESO.orderLanguage
  let L_ext := L_ord.sum (ESO.varLanguage (fun _ : Unit => r))
  let embL : L' →ᴸ L_ext := (LHom.sumInl : L_ord →ᴸ L_ext).comp (LHom.sumInl : L' →ᴸ L_ord)
  let rSym : (n : ℕ) × L_ext.Relations n :=
    ⟨r, Sum.inr (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
  intro M N _ iso
  let _ : Finite N := Finite.of_equiv _ iso.toEquiv
  suffices ∀ (M₁ N₁ : Bundled.{0} L_ext.Structure) [Finite M₁], (M₁ ≃[L_ext] N₁) →
      M₁ ∈ orderedExtClass v' p B r → N₁ ∈ orderedExtClass v' p B r by
    exact ⟨this M N iso, this N M iso.symm⟩
  rintro M₁ N₁ _ iso ⟨h2, e, hlt, hBmem⟩
  have hc : Nat.card M₁ = Nat.card N₁ := Nat.card_congr iso.toEquiv
  let e' : N₁ ≃ Fin (Nat.card N₁) := iso.symm.toEquiv.trans (e.trans (finCongr hc))
  refine ⟨hc ▸ h2, e', fun x => ?_, ?_⟩
  · have hx := hlt (iso.symm ∘ x)
    have hrel := iso.symm.map_rel (Sum.inl (Sum.inr ESO.ltSym)) x
    simp only [e', Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
    exact hrel.symm.trans hx
  · have henc : @Vocabulary.encode L' v' N₁ (embL.reduct N₁) _ e' =
        @Vocabulary.encode L' v' M₁ (embL.reduct M₁) _ e := by
      let _ : L'.Structure N₁ := embL.reduct N₁
      let _ : L'.Structure M₁ := embL.reduct M₁
      refine v'.encode_congr e' e hc.symm fun R x => ?_
      have hrel := iso.symm.map_rel (Sum.inl (Sum.inl R)) (e'.symm ∘ x)
      refine hrel.symm.trans ?_
      change RelMap (L := L_ext) (Sum.inl (Sum.inl R)) _ ↔
        RelMap (L := L_ext) (Sum.inl (Sum.inl R)) _
      exact iff_of_eq (congrArg _ (funext fun j => by
        simp only [Function.comp_apply, e', Equiv.symm_trans_apply]
        exact Equiv.apply_symm_apply iso.symm.toEquiv _))
    have htab : @Vocabulary.relTable L_ext N₁ _ _ e' rSym =
        @Vocabulary.relTable L_ext M₁ _ _ e rSym := by
      refine List.ext_getElem (by simp [Vocabulary.length_relTable, hc]) fun j hj₁ hj₂ => ?_
      simp only [Vocabulary.relTable, List.getElem_ofFn]
      refine decide_eq_decide.mpr ?_
      have hj₁' : j < Nat.card N₁ ^ r := by simpa [Vocabulary.relTable] using hj₁
      have hj₂' : j < Nat.card M₁ ^ r := by simpa [Vocabulary.relTable] using hj₂
      have hrel := iso.symm.map_rel (Sum.inr (⟨(), rfl⟩ : (ESO.varLanguage _).Relations r))
        (e'.symm ∘ finFunctionFinEquiv.symm ⟨j, hj₁'⟩)
      refine hrel.symm.trans ?_
      have hcomp : iso.symm ∘ e'.symm ∘ finFunctionFinEquiv.symm (⟨j,
        hj₁'⟩ : Fin (Nat.card N₁ ^ r)) =
          e.symm ∘ finFunctionFinEquiv.symm (⟨j, hj₂'⟩ : Fin (Nat.card M₁ ^ r)) := by
        funext t
        simp only [Function.comp_apply, e', Equiv.symm_trans_apply]
        have hinv : iso.symm (iso.symm.toEquiv.symm
            (e.symm ((finCongr hc).symm (finFunctionFinEquiv.symm ⟨j, hj₁'⟩ t)))) =
            e.symm ((finCongr hc).symm (finFunctionFinEquiv.symm ⟨j, hj₁'⟩ t)) :=
          Equiv.apply_symm_apply iso.symm.toEquiv _
        rw [hinv, finCongr_symm, finFunctionFinEquiv_symm_cast hc.symm]
      rw [hcomp]
    dsimp only [orderedExtClass] at hBmem ⊢
    rwa [henc, htab]

private theorem orderedExtClass_mem_PiP {L' : Language} [L'.IsRelational] (v' : Vocabulary L')
    (p : Polynomial ℕ) (B : Set (EncodedStructure × List Bool)) (r k : ℕ)
    (hB : B ∈ PiP (k + 1) (encPair encStructure encBits)) :
    let unitEquiv : Fin 1 ≃ Unit :=
      ⟨fun _ => (), fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
    let v_ord := v'.sum (ESO.varLanguage.vocabulary (fun _ : Unit => 2) unitEquiv)
    let v_ext := v_ord.sum (ESO.varLanguage.vocabulary (fun _ : Unit => r) unitEquiv)
    v_ext.queryLanguage (orderedExtClass v' p B r) ∈ PiP (k + 1) encStructure := by
  let unitEquiv : Fin 1 ≃ Unit :=
    ⟨fun _ => (), fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  let L_ord := L'.sum ESO.orderLanguage
  let L_ext := L_ord.sum (ESO.varLanguage (fun _ : Unit => r))
  let embL : L' →ᴸ L_ext := (LHom.sumInl : L_ord →ᴸ L_ext).comp (LHom.sumInl : L' →ᴸ L_ord)
  let rVar : (n : ℕ) × (ESO.varLanguage (fun _ : Unit => r)).Relations n :=
    ⟨r, (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
  let rSym : (n : ℕ) × L_ext.Relations n := ⟨r, Sum.inr rVar.2⟩
  let v_ord := v'.sum (ESO.varLanguage.vocabulary (fun _ : Unit => 2) unitEquiv)
  let v_ext := v_ord.sum (ESO.varLanguage.vocabulary (fun _ : Unit => r) unitEquiv)
  let reindexInput : EncodedStructure → EncodedStructure × List Bool := fun a_ext =>
    let n := a_ext.1
    let ltTab := a_ext.2.getD v'.count []
    let inv := invOrderRank n ltTab
    let a : EncodedStructure :=
      (n, List.ofFn fun i : Fin v'.count =>
        reindexTable n inv (v'.arity i) (a_ext.2.getD i.1 []))
    let wTab := reindexTable n inv r (a_ext.2.getD (v'.count + 1) [])
    (a, wTab.take (p.eval (encStructure a).length))
  have hcomp_re : ComputableInPolyTime reindexInput encStructure
      (encPair encStructure encBits) := by
    unfold reindexInput
    have hn : ComputableInPolyTime (fun x : EncodedStructure => x.1) encStructure encUnary :=
      ComputableInPolyTime.fst _ _
    have hlt : ComputableInPolyTime (fun x : EncodedStructure => x.2.getD v'.count [])
        encStructure encBits :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const v'.count) []
    have ha : ComputableInPolyTime
        (fun x : EncodedStructure => (x.1, List.ofFn fun i : Fin v'.count =>
          reindexTable x.1 (invOrderRank x.1 (x.2.getD v'.count [])) (v'.arity i)
            (x.2.getD i.1 []))) encStructure encStructure := by
      refine hn.prod ?_
      rw [show (fun x : EncodedStructure => List.ofFn fun i : Fin v'.count =>
          reindexTable x.1 (invOrderRank x.1 (x.2.getD v'.count [])) (v'.arity i)
            (x.2.getD i.1 [])) =
        fun x => (List.finRange v'.count).map fun i =>
          reindexTable x.1 (invOrderRank x.1 (x.2.getD v'.count [])) (v'.arity i)
            (x.2.getD i.1 []) from funext fun _ => List.ofFn_eq_map]
      refine ComputableInPolyTime.mapConst (List.finRange v'.count) fun i _ => ?_
      exact (computableInPolyTime_reindexTable (v'.arity i)).comp ((hn.prod hlt).prod
        (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const i.1) []))
    have hw : ComputableInPolyTime
        (fun x : EncodedStructure =>
          reindexTable x.1 (invOrderRank x.1 (x.2.getD v'.count [])) r
            (x.2.getD (v'.count + 1) [])) encStructure encBits :=
      (computableInPolyTime_reindexTable r).comp ((hn.prod hlt).prod
        (ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const (v'.count + 1)) []))
    exact ha.prod (ComputableInPolyTime.bitsTakeWithInput hw
      ((ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encStructure).comp ha)))
  have hpre : {a_ext | reindexInput a_ext ∈ B} ∈ PiP (k + 1) encStructure :=
    PolyTimeReducible.mem_PiP ⟨reindexInput, hcomp_re, fun _ => Iff.rfl⟩ hB
  have hguard : {a_ext : EncodedStructure | v_ext.WellFormed a_ext ∧ 2 ≤ a_ext.1 ∧
      checkStrictLinearOrder a_ext.1 (a_ext.2.getD v'.count []) = true} ∈
      PiP (k + 1) encStructure := by
    refine PiP_mono (Nat.zero_le _) ?_
    dsimp only
    rw [PiP_zero]
    exact ⟨fun a => v_ext.checkShape a && decide (2 ≤ a.1) &&
        checkStrictLinearOrder a.1 (a.2.getD v'.count []),
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' v_ext.computableInPolyTime_checkShape
          (ComputableInPolyTime.unary_le.comp
            ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))))
        (computableInPolyTime_checkStrictLinearOrder v'.count),
      fun a => by simp [v_ext.checkShape_eq_true_iff, and_assoc]⟩
  have hidx_lt : v_ext.index ⟨2, Sum.inl (Sum.inr ESO.ltSym)⟩ = v'.count :=
    (Vocabulary.index_sum_inl v_ord _ ⟨2, Sum.inr ESO.ltSym⟩).trans
      ((Vocabulary.index_sum_inr v' _ ⟨2, ESO.ltSym⟩).trans
        (by rw [ESO.varLanguage.index_vocabulary]; rfl))
  have hreindex_correct : ∀ (a_ext : EncodedStructure), 2 ≤ a_ext.1 →
      ∀ (e : Fin a_ext.1 ≃ Fin (Nat.card (Fin a_ext.1))),
      (∀ x : Fin 2 → Fin a_ext.1,
        (v_ext.decode a_ext).RelMap (Sum.inl (Sum.inr ESO.ltSym)) x ↔ e (x 0) < e (x 1)) →
      let _ := v_ext.decode a_ext
      reindexInput a_ext =
        (@Vocabulary.encode L' v' (Fin a_ext.1) (embL.reduct (Fin a_ext.1)) _ e,
          (@Vocabulary.relTable L_ext (Fin a_ext.1) (v_ext.decode a_ext) _ e rSym).take
            (p.eval (encStructure (@Vocabulary.encode L' v' (Fin a_ext.1)
              (embL.reduct (Fin a_ext.1)) _ e)).length)) := by
    intro a_ext h2 e hlt_e
    let _ := v_ext.decode a_ext
    have hcard : Nat.card (Fin a_ext.1) = a_ext.1 := Nat.card_fin a_ext.1
    let e₀ : Fin a_ext.1 ≃ Fin a_ext.1 := e.trans (finCongr hcard)
    let ltTab := a_ext.2.getD v'.count []
    have hlt_tab : ∀ i j : Fin a_ext.1,
        ltTab.getD (i.1 + a_ext.1 * j.1) false = true ↔ e₀ i < e₀ j := by
      intro i j
      have htu : tupleIndex (![i, j] : Fin 2 → Fin a_ext.1) = i.1 + a_ext.1 * j.1 := by
        simp [tupleIndex_apply, Fin.sum_univ_two, mul_comm]
      have hdec := v_ext.relMap_decode a_ext (Sum.inl (Sum.inr ESO.ltSym)) ![i, j]
      simp only [Vocabulary.table, hidx_lt, htu] at hdec
      exact hdec.symm.trans ((hlt_e ![i, j]).trans (by simp only [e₀, Fin.lt_def]; rfl))
    have hrank : ∀ i : Fin a_ext.1, orderRank a_ext.1 ltTab i.1 = (e₀ i).1 := by
      intro i; unfold orderRank
      have hfilt : ((List.range a_ext.1).filter fun j =>
          ltTab.getD (j + a_ext.1 * i.1) false).toFinset =
          (Finset.univ.filter fun j : Fin a_ext.1 => e₀ j < e₀ i).image Fin.val := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hj, hlt⟩ => ⟨⟨j, hj⟩, (hlt_tab ⟨j, hj⟩ i).mp hlt, rfl⟩,
          fun ⟨j', hlt, hj⟩ => ⟨hj ▸ j'.isLt, hj ▸ (hlt_tab j' i).mpr hlt⟩⟩
      have hnodup : ((List.range a_ext.1).filter fun j =>
          ltTab.getD (j + a_ext.1 * i.1) false).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnodup, hfilt,
        Finset.card_image_of_injective _ Fin.val_injective]
      have hcard_lt : (Finset.univ.filter fun j : Fin a_ext.1 => e₀ j < e₀ i).card =
          (Finset.univ.filter fun k : Fin a_ext.1 => k < e₀ i).card :=
        Finset.card_bij (fun j _ => e₀ j) (fun _ hj => by simpa using hj)
          (fun _ _ _ _ h => e₀.injective h) fun k hk => ⟨e₀.symm k, by simpa using hk, by simp⟩
      have hImg : (Finset.univ.filter fun k : Fin a_ext.1 => k < e₀ i).image Fin.val =
          Finset.range (e₀ i).1 := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨_, hj, hk⟩ => hk ▸ hj,
          fun hk => ⟨⟨k, lt_trans hk (e₀ i).isLt⟩, hk, rfl⟩⟩
      rw [hcard_lt, ← Finset.card_image_of_injective _ Fin.val_injective, hImg, Finset.card_range]
    have hinv : ∀ k : Fin a_ext.1, invOrderRank a_ext.1 ltTab k.1 = (e₀.symm k).1 := by
      intro k; unfold invOrderRank
      have hfilt : (List.range a_ext.1).filter (fun i => orderRank a_ext.1 ltTab i == k.1) =
          [(e₀.symm k).1] := by
        have hnodup : ((List.range a_ext.1).filter fun i =>
            orderRank a_ext.1 ltTab i == k.1).Nodup :=
          List.Nodup.filter _ List.nodup_range
        have hmem : ∀ x, x ∈ (List.range a_ext.1).filter
            (fun i => orderRank a_ext.1 ltTab i == k.1) ↔ x = (e₀.symm k).1 := by
          intro x; simp only [List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨fun ⟨hx, hr⟩ => by
              rw [hrank ⟨x, hx⟩] at hr
              simpa using congrArg Fin.val (congrArg e₀.symm (Fin.ext hr)),
            fun hx => ⟨hx ▸ (e₀.symm k).isLt, by simpa [hx] using hrank (e₀.symm k)⟩⟩
        rcases hls : (List.range a_ext.1).filter
            (fun i => orderRank a_ext.1 ltTab i == k.1) with _ | ⟨a, _ | ⟨b, t⟩⟩
        · exfalso; have := (hmem _).mpr rfl; rw [hls] at this; cases this
        · rw [hls] at hmem; exact congrArg (· :: []) ((hmem a).mp List.mem_cons_self)
        · exfalso; rw [hls] at hmem hnodup
          have ha := (hmem a).mp List.mem_cons_self
          have hb := (hmem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [ha, ← hb] at hnodup; exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
      simp [hfilt]
    have hgo_eq : ∀ (d : ℕ) (x : Fin d → Fin a_ext.1),
        reindexIndex a_ext.1 (invOrderRank a_ext.1 ltTab) d (tupleIndex x) =
          tupleIndex (e₀.symm ∘ x) := by
      intro d
      induction d with
      | zero => intro _; simp [reindexIndex, tupleIndex_apply]
      | succ d ihd =>
        intro x
        have hti : tupleIndex x =
          (x 0).1 + a_ext.1 * tupleIndex (fun j : Fin d => x j.succ) := by
          simp only [tupleIndex_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Fin.val_succ, pow_succ]; ring
        have hmod : tupleIndex x % a_ext.1 = (x 0).1 := by
          rw [hti, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (x 0).isLt]
        have hdiv : tupleIndex x / a_ext.1 = tupleIndex (fun j : Fin d => x j.succ) := by
          have hpos : 0 < a_ext.1 := by omega
          rw [hti, Nat.add_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (x 0).isLt, Nat.add_zero]
        rw [reindexIndex, hmod, hdiv, hinv (x 0), ihd (fun j => x j.succ)]
        simp only [tupleIndex_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
          Finset.mul_sum, Function.comp_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Fin.val_succ, pow_succ]; ring
    have henc_eq : (a_ext.1, List.ofFn fun i : Fin v'.count =>
        reindexTable a_ext.1 (invOrderRank a_ext.1 ltTab) (v'.arity i)
          (a_ext.2.getD i.1 [])) =
        @Vocabulary.encode L' v' (Fin a_ext.1) (embL.reduct (Fin a_ext.1)) _ e := by
      refine Prod.ext (by simp [Vocabulary.encode])
        (List.ext_getElem (by simp [Vocabulary.encode]) fun i hi₁ hi₂ => ?_)
      simp only [Vocabulary.encode, List.getElem_ofFn, reindexTable, Vocabulary.relTable]
      refine List.ext_getElem (by simp [Vocabulary.arity]) fun j hj₁ hj₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have htu := hgo_eq (v'.arity ⟨i, by simpa using hi₁⟩)
        (finFunctionFinEquiv.symm ⟨j, by simpa [Vocabulary.arity] using hj₁⟩)
      rw [tupleIndex_symm] at htu
      have hget : (a_ext.2.getD i []).getD (tupleIndex
          (e₀.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [Vocabulary.arity] using hj₁⟩))
          false = true ↔
          ((v_ext.decode a_ext).RelMap (Sum.inl (Sum.inl (v'.symbol ⟨i,
            by simpa using hi₁⟩).2))
            (e.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa using hj₂⟩)) := by
        have hdec := v_ext.relMap_decode a_ext
          (Sum.inl (Sum.inl (v'.symbol ⟨i, by simpa using hi₁⟩).2))
          (e.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa using hj₂⟩)
        have hidx_i : v_ext.index ⟨_, Sum.inl (Sum.inl (v'.symbol ⟨i,
          by simpa using hi₁⟩).2)⟩ = i :=
          (Vocabulary.index_sum_inl v_ord _ ⟨_, Sum.inl (v'.symbol ⟨i, _⟩).2⟩).trans
            ((Vocabulary.index_sum_inl v' _ (v'.symbol ⟨i, _⟩)).trans (by simp [Vocabulary.index]))
        refine (Eq.to_iff ?_).trans hdec.symm
        simp only [Vocabulary.table, hidx_i]
        congr 1; congr 1
        exact congrArg tupleIndex (funext fun t => by
          simp only [Function.comp_apply, e₀, Equiv.symm_trans_apply, finCongr_symm]
          exact congrArg e.symm (finFunctionFinEquiv_symm_cast hcard.symm _ _ _ t))
      rw [htu]
      classical
      have hdec' : (a_ext.2.getD i []).getD (tupleIndex
          (e₀.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [Vocabulary.arity] using hj₁⟩)) false =
          decide ((v_ext.decode a_ext).RelMap (Sum.inl (Sum.inl (v'.symbol ⟨i,
            by simpa using hi₁⟩).2)) (e.symm ∘ finFunctionFinEquiv.symm ⟨j,
              by simpa using hj₂⟩)) := by
        cases hb : (a_ext.2.getD i []).getD (tupleIndex
            (e₀.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [Vocabulary.arity] using hj₁⟩)) false
        · exact (decide_eq_false fun h => by
            have := hget.mpr h; rw [hb] at this; exact Bool.false_ne_true this).symm
        · exact (decide_eq_true (hget.mp hb)).symm
      exact hdec'
    have hw_eq : reindexTable a_ext.1 (invOrderRank a_ext.1 ltTab) r
        (a_ext.2.getD (v'.count + 1) []) =
        @Vocabulary.relTable L_ext (Fin a_ext.1) (v_ext.decode a_ext) _ e rSym := by
      refine List.ext_getElem (by simp [reindexTable, Vocabulary.length_relTable, rSym])
        fun j hj₁ hj₂ => ?_
      simp only [reindexTable, List.getElem_map, List.getElem_range, Vocabulary.relTable,
        List.getElem_ofFn]
      have htu := hgo_eq r (finFunctionFinEquiv.symm ⟨j, by simpa [reindexTable] using hj₁⟩)
      rw [tupleIndex_symm] at htu
      have hget : (a_ext.2.getD (v'.count + 1) []).getD (tupleIndex
          (e₀.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [reindexTable] using hj₁⟩))
          false = true ↔
          (v_ext.decode a_ext).RelMap rSym.2
            (e.symm ∘ finFunctionFinEquiv.symm ⟨j,
              by simpa [Vocabulary.relTable, rSym] using hj₂⟩) := by
        have hdec := v_ext.relMap_decode a_ext rSym.2
          (e.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [Vocabulary.relTable, rSym] using hj₂⟩)
        have hidx_w : v_ext.index ⟨rSym.1, rSym.2⟩ = v'.count + 1 :=
          (Vocabulary.index_sum_inr v_ord _ rVar).trans
            (by rw [ESO.varLanguage.index_vocabulary]; rfl)
        refine (Eq.to_iff ?_).trans hdec.symm
        simp only [Vocabulary.table, hidx_w]
        congr 1; congr 1
        exact congrArg tupleIndex (funext fun t => by
          simp only [Function.comp_apply, e₀, Equiv.symm_trans_apply, finCongr_symm]
          exact congrArg e.symm (finFunctionFinEquiv_symm_cast hcard.symm _ _ _ t))
      rw [htu]
      classical
      cases hb : (a_ext.2.getD (v'.count + 1) []).getD (tupleIndex
          (e₀.symm ∘ finFunctionFinEquiv.symm ⟨j, by simpa [reindexTable] using hj₁⟩)) false
      · exact (decide_eq_false fun h => by
          have := hget.mpr h; rw [hb] at this; exact Bool.false_ne_true this).symm
      · exact (decide_eq_true (hget.mp hb)).symm
    exact Prod.ext henc_eq (by dsimp only [reindexInput]; rw [henc_eq, hw_eq])
  convert inter_mem_PiP hguard hpre using 1
  ext a_ext
  simp only [Vocabulary.mem_queryLanguage, Set.mem_inter_iff, Set.mem_ofPred_eq, orderedExtClass]
  constructor
  · rintro ⟨hwf_ext, h2, e, hlt_e, hBmem⟩
    have hcard : Nat.card (Fin a_ext.1) = a_ext.1 := Nat.card_fin a_ext.1
    have h2' : 2 ≤ a_ext.1 := by rwa [← hcard]
    let e₀ : Fin a_ext.1 ≃ Fin a_ext.1 := e.trans (finCongr hcard)
    have hlt_tab : ∀ i j : Fin a_ext.1,
        (a_ext.2.getD v'.count []).getD (i.1 + a_ext.1 * j.1) false = true ↔ e₀ i < e₀ j := by
      intro i j
      have htu : tupleIndex (![i, j] : Fin 2 → Fin a_ext.1) = i.1 + a_ext.1 * j.1 := by
        simp [tupleIndex_apply, Fin.sum_univ_two, mul_comm]
      have hdec := v_ext.relMap_decode a_ext (Sum.inl (Sum.inr ESO.ltSym)) ![i, j]
      simp only [Vocabulary.table, hidx_lt, htu] at hdec
      exact hdec.symm.trans ((hlt_e ![i, j]).trans (by simp only [e₀, Fin.lt_def]; rfl))
    have hchk : checkStrictLinearOrder a_ext.1 (a_ext.2.getD v'.count []) = true := by
      rw [checkStrictLinearOrder_eq_true_iff]
      refine ⟨fun a ha => ?_, fun a ha b hb c hc h1 h2 => ?_, fun a ha b hb => ?_⟩
      · exact fun h => lt_irrefl _ ((hlt_tab ⟨a, ha⟩ ⟨a, ha⟩).mp h)
      · exact (hlt_tab ⟨a, ha⟩ ⟨c, hc⟩).mpr
          (lt_trans ((hlt_tab ⟨a, ha⟩ ⟨b, hb⟩).mp h1) ((hlt_tab ⟨b, hb⟩ ⟨c, hc⟩).mp h2))
      · rcases lt_trichotomy (e₀ ⟨a, ha⟩) (e₀ ⟨b, hb⟩) with h | h | h
        · exact .inl ((hlt_tab ⟨a, ha⟩ ⟨b, hb⟩).mpr h)
        · exact .inr (.inl (congrArg Fin.val (e₀.injective h)))
        · exact .inr (.inr ((hlt_tab ⟨b, hb⟩ ⟨a, ha⟩).mpr h))
    exact ⟨⟨hwf_ext, h2', hchk⟩, (hreindex_correct a_ext h2' e hlt_e).symm ▸ hBmem⟩
  · rintro ⟨⟨hwf_ext, h2, hchk⟩, hBmem⟩
    let ltTab := a_ext.2.getD v'.count []
    have hlt_rel : ∀ x : Fin 2 → Fin a_ext.1,
        (v_ext.decode a_ext).RelMap (Sum.inl (Sum.inr ESO.ltSym)) x ↔
          ltTab.getD ((x 0).1 + a_ext.1 * (x 1).1) false = true := by
      intro x
      have htu : tupleIndex x = (x 0).1 + a_ext.1 * (x 1).1 := by
        simp [tupleIndex_apply, Fin.sum_univ_two, mul_comm]
      exact (v_ext.relMap_decode a_ext (Sum.inl (Sum.inr ESO.ltSym)) x).trans
        (by simp only [Vocabulary.table, hidx_lt, htu, ltTab])
    obtain ⟨hirr, htr, htri⟩ := (checkStrictLinearOrder_eq_true_iff a_ext.1 ltTab).mp hchk
    let R_lt : ∀ _ : Unit, Set (Fin 2 → Fin a_ext.1) :=
      fun _ => {x | (v_ext.decode a_ext).RelMap (Sum.inl (Sum.inr ESO.ltSym)) x}
    have hlin : (let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2) R_lt
        Fin a_ext.1 ⊨ ESO.isStrictLinearOrderSentence) := by
      rw [ESO.realize_isStrictLinearOrderSentence_iff_irrefl_trans_trichotomous R_lt]
      refine ⟨⟨fun a => ?_, fun a b c ⟨h1, h2⟩ => ?_⟩, fun a b => ?_⟩
      · exact fun h => hirr a.1 a.isLt ((hlt_rel ![a, a]).mp h)
      · exact (hlt_rel ![a, c]).mpr (htr a.1 a.isLt b.1 b.isLt c.1 c.isLt
          ((hlt_rel ![a, b]).mp h1) ((hlt_rel ![b, c]).mp h2))
      · rcases htri a.1 a.isLt b.1 b.isLt with h | h | h
        · exact .inl ((hlt_rel ![a, b]).mpr h)
        · exact .inr (.inl (Fin.ext h))
        · exact .inr (.inr ((hlt_rel ![b, a]).mpr h))
    obtain ⟨e, he⟩ := (ESO.realize_isStrictLinearOrderSentence R_lt).mp hlin
    have hlt_e : ∀ x : Fin 2 → Fin a_ext.1,
        (v_ext.decode a_ext).RelMap (Sum.inl (Sum.inr ESO.ltSym)) x ↔ e (x 0) < e (x 1) := by
      intro x; exact Set.ext_iff.mp (congrFun he ()) x
    have hcard : Nat.card (Fin a_ext.1) = a_ext.1 := Nat.card_fin a_ext.1
    exact ⟨hwf_ext, by change 2 ≤ Nat.card (Fin a_ext.1); rwa [hcard], e, hlt_e,
      (hreindex_correct a_ext h2 e hlt_e) ▸ hBmem⟩

/-- **Unordered Fagin–Stockmeyer lower bound**: for every `k ≥ 1`, every isomorphism-closed class
of finite relational structures in `Σ^p_k` (resp. `Π^p_k`) is `Σ¹_k`-definable
(resp. `Π¹_k`-definable). -/
theorem definable_of_queryLanguage_mem_PH :
    ∀ (k : ℕ), 1 ≤ k → ∀ {L : Language} [L.IsRelational] (v : Vocabulary L)
      (K : Set (Bundled.{0} L.Structure)), IsoClosed K →
      (v.queryLanguage K ∈ SigmaP k encStructure → Sigma1Definable k K) ∧
      (v.queryLanguage K ∈ PiP k encStructure → Pi1Definable k K)
  | 0, hk, _, _, _, _, _ => absurd hk (by omega)
  | 1, _, L, _, v, K, hK => by
    constructor
    · intro h
      rw [SigmaP_one] at h
      exact sigma1Definable_one_iff_esoDefinable.mpr (ESO.Definable.of_queryLanguage_mem_NP v hK h)
    · intro h
      have hcompl : v.queryLanguage Kᶜ ∈ SigmaP 1 encStructure := by
        rw [SigmaP_one]
        have h1 : (v.queryLanguage K)ᶜ ∈ NP encStructure :=
          (PiP_one_eq_coNP (enc := encStructure) ▸ h) |> mem_coNP.mp |> (by
            simpa only [compl_compl] using ·)
        have hwf : {a : EncodedStructure | v.WellFormed a} ∈ NP encStructure :=
          P_subset_NP ⟨v.checkShape, v.computableInPolyTime_checkShape,
            fun a => (v.checkShape_eq_true_iff a).symm⟩
        rw [← SigmaP_one] at h1 hwf ⊢
        convert inter_mem_SigmaP hwf h1 using 1
        ext a; simp only [Vocabulary.mem_queryLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq]; tauto
      have hKc : IsoClosed Kᶜ := fun M N _ e => not_congr (hK e)
      exact sigma1Definable_compl_iff.mp
        (sigma1Definable_one_iff_esoDefinable.mpr
          (ESO.Definable.of_queryLanguage_mem_NP v hKc (SigmaP_one ▸ hcompl)))
  | k + 2, _, L, _, v, K, hK => by
    have ih := fun {L' : Language} [L'.IsRelational] =>
      definable_of_queryLanguage_mem_PH (k + 1) (Nat.le_add_left 1 k) (L := L')
    have hSigma : ∀ {L' : Language} [L'.IsRelational] (v' : Vocabulary L')
        (K' : Set (Bundled.{0} L'.Structure)), IsoClosed K' →
        v'.queryLanguage K' ∈ SigmaP (k + 2) encStructure → Sigma1Definable (k + 2) K' := by
      intro L' _ v' K' hK' hS
      obtain ⟨p, B, hB, hAB⟩ := exists_mem_PiP_of_mem_SigmaP_succ hS
      obtain ⟨r, _, _, hpow⟩ := v'.exists_pow_bound (fun n => p.eval n) (by fun_prop)
      let unitEquiv : Fin 1 ≃ Unit :=
        ⟨fun _ => (), fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      let L_ord := L'.sum ESO.orderLanguage
      let L_ext := L_ord.sum (ESO.varLanguage (fun _ : Unit => r))
      let rSym : (n : ℕ) × L_ext.Relations n :=
        ⟨r, Sum.inr (⟨(), rfl⟩ : (ESO.varLanguage (fun _ : Unit => r)).Relations r)⟩
      let v_ord := v'.sum (ESO.varLanguage.vocabulary (fun _ : Unit => 2) unitEquiv)
      let v_ext := v_ord.sum (ESO.varLanguage.vocabulary (fun _ : Unit => r) unitEquiv)
      obtain ⟨Ψ, hΨ⟩ := (ih v_ext (orderedExtClass v' p B r)
        (orderedExtClass_isoClosed v' p B r)).2 (orderedExtClass_mem_PiP v' p B r k hB)
      let Φ_ge2 : PrenexSentence true (k + 2) L' :=
        ((PrenexSentence.block (q := true) (fun _ : Unit => r) Ψ).andFO
          (LHom.sumInr.onSentence ESO.isStrictLinearOrderSentence)).project
      obtain ⟨φ_small, hsmall⟩ := FO.Definable.inter_card_le_one v' hK'
      refine ⟨(Φ_ge2.andFO (Sentence.cardGe L' 2)).orFO φ_small, fun M _ => ?_⟩
      rw [PrenexSentence.realize_orFO, PrenexSentence.realize_andFO, FO.realize_cardGe_iff_le_card,
        ← hsmall M]
      change M ∈ K' ↔ (M ∈ K' ∧ Nat.card M ≤ 1) ∨ (2 ≤ Nat.card M ∧ Φ_ge2.Realize M)
      have hge2_iff : 2 ≤ Nat.card M → (M ∈ K' ↔ Φ_ge2.Realize M) := by
        intro h2
        rw [PrenexSentence.realize_project]
        simp only [↓reduceIte, PrenexSentence.realize_andFO, PrenexSentence.realize_block_true]
        constructor
        · intro hM
          let e := Finite.equivFin M
          have hmem : v'.encode M e ∈ v'.queryLanguage K' :=
            (v'.mem_queryLanguage_encode hK' M e).mpr hM
          obtain ⟨w, hw, hwB⟩ := (hAB (v'.encode M e)).mp hmem
          let R_ord := ESO.orderRelOfEquiv e
          let R_W : ∀ _ : Unit, Set (Fin r → M) :=
            fun _ => {x | w.getD (tupleIndex (e ∘ x)) false = true}
          refine ⟨R_ord, ESO.realize_isStrictLinearOrderSentence_orderRelOfEquiv e, R_W, ?_⟩
          let _ := ESO.varLanguage.structure R_ord
          let _ := ESO.varLanguage.structure R_W
          let M_ext : Bundled.{0} L_ext.Structure := ⟨M, inferInstance⟩
          let _ : Finite M_ext := ‹Finite M›
          refine (hΨ M_ext).mp ?_
          refine ⟨h2, e, fun _ => Iff.rfl, ?_⟩
          have hlen_lt : p.eval (encStructure (v'.encode M e)).length < (Nat.card M) ^ r := by
            simpa [Vocabulary.encode] using hpow (v'.encode M e) (v'.wellFormed_encode M e)
              (by simpa [Vocabulary.encode] using h2)
          have htake : (@Vocabulary.relTable L_ext M _ _ e rSym).take
              (p.eval (encStructure (v'.encode M e)).length) = w := by
            have hlen_eq : ((@Vocabulary.relTable L_ext M _ _ e rSym).take
                (p.eval (encStructure (v'.encode M e)).length)).length = w.length := by
              rw [List.length_take, Vocabulary.length_relTable, hw]
              exact Nat.min_eq_left (Nat.le_of_lt hlen_lt)
            refine List.ext_getElem hlen_eq fun j hj₁ hj₂ => ?_
            simp only [List.getElem_take, Vocabulary.relTable, List.getElem_ofFn]
            have hrel : RelMap (L := L_ext) (Sum.inr (⟨(), rfl⟩ :
                (ESO.varLanguage (fun _ : Unit => r)).Relations r))
                (e.symm ∘ finFunctionFinEquiv.symm ⟨j, by omega⟩) ↔ w[j] = true := by
              change w.getD (tupleIndex (e ∘ e.symm ∘ finFunctionFinEquiv.symm ⟨j, by omega⟩))
                false = true ↔ _
              simp only [Function.comp_def, Equiv.apply_symm_apply, tupleIndex_symm]
              rw [List.getD_eq_getElem _ _ hj₂]
            classical
            cases hb : w[j]
            · exact decide_eq_false fun h => by
                have := hrel.mp h; rw [hb] at this; exact Bool.false_ne_true this
            · exact decide_eq_true (hrel.mpr hb)
          change (v'.encode M e, (@Vocabulary.relTable L_ext M _ _ e rSym).take
            (p.eval (encStructure (v'.encode M e)).length)) ∈ B
          rwa [htake]
        · rintro ⟨R_ord, _, R_W, hR⟩
          let _ := ESO.varLanguage.structure R_ord
          let _ := ESO.varLanguage.structure R_W
          let M_ext : Bundled.{0} L_ext.Structure := ⟨M, inferInstance⟩
          let _ : Finite M_ext := ‹Finite M›
          obtain ⟨_, e, _, hBmem⟩ := (hΨ M_ext).mpr hR
          have hlen_lt : p.eval (encStructure (v'.encode M e)).length < (Nat.card M) ^ r := by
            simpa [Vocabulary.encode] using hpow (v'.encode M e) (v'.wellFormed_encode M e)
              (by simpa [Vocabulary.encode] using h2)
          have hmem : v'.encode M e ∈ v'.queryLanguage K' :=
            (hAB (v'.encode M e)).mpr ⟨_, by
              rw [List.length_take, Vocabulary.length_relTable]
              exact Nat.min_eq_left (Nat.le_of_lt hlen_lt), hBmem⟩
          exact (v'.mem_queryLanguage_encode hK' M e).mp hmem
      by_cases h2 : 2 ≤ Nat.card M
      · simp [hge2_iff h2, h2, show ¬ Nat.card M ≤ 1 by omega]
      · simp [h2, show Nat.card M ≤ 1 by omega]
    refine ⟨hSigma v K hK, fun hPi => ?_⟩
    have hcompl : v.queryLanguage Kᶜ ∈ SigmaP (k + 2) encStructure := by
      have h1 := compl_mem_SigmaP_iff.mpr hPi
      have hwf : {a : EncodedStructure | v.WellFormed a} ∈ SigmaP (k + 2) encStructure := by
        refine SigmaP_mono (Nat.zero_le _) ?_
        dsimp only
        rw [SigmaP_zero]
        exact ⟨v.checkShape, v.computableInPolyTime_checkShape,
          fun a => (v.checkShape_eq_true_iff a).symm⟩
      convert inter_mem_SigmaP hwf h1 using 1
      ext a; simp only [Vocabulary.mem_queryLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]; tauto
    have hKc : IsoClosed Kᶜ := fun M N _ e => not_congr (hK e)
    exact sigma1Definable_compl_iff.mp (hSigma v Kᶜ hKc hcompl)

/-! ### Complete Fagin–Stockmeyer characterizations -/

/-- **Fagin–Stockmeyer theorem (`Σ¹_k = Σ^p_k`)**: on all finite relational structures over a
finite vocabulary `v`, for every `k ≥ 1`, an isomorphism-closed class `K` is `Σ¹_k`-definable if
and only if `v.queryLanguage K ∈ Σ^p_k`. -/
theorem sigma1Definable_iff_queryLanguage_mem_SigmaP {L : Language} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    Sigma1Definable k K ↔ v.queryLanguage K ∈ SigmaP k encStructure := by
  refine ⟨?_, (definable_of_queryLanguage_mem_PH k hk v K hK).1⟩
  rintro ⟨Φ, hΦ⟩
  have hEq : v.queryLanguage K = v.queryLanguage {M | Φ.Realize M} := by
    ext a
    simp only [Vocabulary.mem_queryLanguage, Set.mem_ofPred_eq]
    let _ : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.1))
    exact and_congr_right fun _ => hΦ (v.decoded a)
  rw [hEq]
  simpa only [↓reduceIte] using PrenexSentence.queryLanguage_mem_PH v Φ

/-- **Fagin–Stockmeyer theorem (`Π¹_k = Π^p_k`)**: on all finite relational structures over a
finite vocabulary `v`, for every `k ≥ 1`, an isomorphism-closed class `K` is `Π¹_k`-definable if
and only if `v.queryLanguage K ∈ Π^p_k`. -/
theorem pi1Definable_iff_queryLanguage_mem_PiP {L : Language} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    Pi1Definable k K ↔ v.queryLanguage K ∈ PiP k encStructure := by
  refine ⟨?_, (definable_of_queryLanguage_mem_PH k hk v K hK).2⟩
  rintro ⟨Φ, hΦ⟩
  have hEq : v.queryLanguage K = v.queryLanguage {M | Φ.Realize M} := by
    ext a
    simp only [Vocabulary.mem_queryLanguage, Set.mem_ofPred_eq]
    let _ : Finite (v.decoded a) := inferInstanceAs (Finite (Fin a.1))
    exact and_congr_right fun _ => hΦ (v.decoded a)
  rw [hEq]
  simpa only [Bool.false_eq_true, ↓reduceIte] using PrenexSentence.queryLanguage_mem_PH v Φ

/-- **Ordered Fagin–Stockmeyer theorem (`Σ¹_k = Σ^p_k`)**: on canonically ordered finite
structures, for every `k ≥ 1`, an ordered query `K` is ordered `Σ¹_k`-definable if and only if
`K.encodedLanguage v ∈ Σ^p_k`. -/
theorem orderedSigma1Definable_iff_encodedLanguage_mem_SigmaP {L : Language} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    OrderedSigma1Definable k K ↔ K.encodedLanguage v ∈ SigmaP k encStructure := by
  refine ⟨?_, (orderedDefinable_of_mem_PH k hk v K).1⟩
  rintro ⟨Φ, hΦ⟩
  have hEq : K = {M : FO.Ordered.Structure L | Φ.Realize M} := Set.ext hΦ
  rw [hEq]
  simpa only [↓reduceIte] using PrenexSentence.ordered_encodedLanguage_mem_PH v Φ

/-- **Ordered Fagin–Stockmeyer theorem (`Π¹_k = Π^p_k`)**: on canonically ordered finite
structures, for every `k ≥ 1`, an ordered query `K` is ordered `Π¹_k`-definable if and only if
`K.encodedLanguage v ∈ Π^p_k`. -/
theorem orderedPi1Definable_iff_encodedLanguage_mem_PiP {L : Language} [L.IsRelational]
    (v : Vocabulary L) {k : ℕ} (hk : 1 ≤ k) (K : FO.Ordered.Query L) :
    OrderedPi1Definable k K ↔ K.encodedLanguage v ∈ PiP k encStructure := by
  refine ⟨?_, (orderedDefinable_of_mem_PH k hk v K).2⟩
  rintro ⟨Φ, hΦ⟩
  have hEq : K = {M : FO.Ordered.Structure L | Φ.Realize M} := Set.ext hΦ
  rw [hEq]
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    PrenexSentence.ordered_encodedLanguage_mem_PH v Φ

/-! ### Non-vacuity witness -/

private example :
    Sigma1Definable 1 {_M : Bundled.{0} Language.empty.Structure | True} := by
  refine ⟨.block (fun _ : Empty => 0) (.matrix ⊤), fun M _ => ⟨fun _ => ⟨fun i => i.elim, ?_⟩,
    fun _ => trivial⟩⟩
  let _ := ESO.varLanguage.structure (M := M) (arity := fun _ : Empty => 0) (fun i => i.elim)
  exact Formula.realize_top.mpr trivial

end PaperLib.Logic.SecondOrder
