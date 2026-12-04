module

public import PaperLib.Computability.TuringDegree.TruthTable.Reducibility

import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import TauCeti.Computability.FriedbergMuchnik.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE

/-!
# Strict Separations in Degtev's Reducibility Hierarchy

This module completes the formalization of Degtev's sequence reducibility hierarchy by proving all
strict separations and pairwise incomparabilities (`\label{thm:tt-degtev-separations}`) via
finite-injury / full-approximation diagonalizations and Friedberg–Muchnik non-computable r.e.
sets.
-/

public section

open Encodable Denumerable _root_.PropositionalLogic PaperLib.PropositionalLogic
open _root_.Computability TauCeti.Oracle.Single PaperLib.Oracle.Single.Code

namespace PaperLib.Computability

/-! ### Private stage-construction and code-simulation helpers -/

section PrivateHelpers

private def ofPartrecCodeSep : Nat.Partrec.Code → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .pair cf cg => .pair (ofPartrecCodeSep cf) (ofPartrecCodeSep cg)
  | .comp cf cg => .comp (ofPartrecCodeSep cf) (ofPartrecCodeSep cg)
  | .prec cf cg => .prec (ofPartrecCodeSep cf) (ofPartrecCodeSep cg)
  | .rfind' cf => .rfind' (ofPartrecCodeSep cf)

private lemma ofPartrecCodeSep_isQueryFree (p : Nat.Partrec.Code) :
    IsQueryFree (ofPartrecCodeSep p) := by
  induction p <;> simp [ofPartrecCodeSep, *]

private lemma toPartrecCode?_ofPartrecCodeSep (p : Nat.Partrec.Code) :
    toPartrecCode? (ofPartrecCodeSep p) = some p := by
  induction p <;> simp [ofPartrecCodeSep, *]

private lemma eval_ofPartrecCodeSep (p : Nat.Partrec.Code) (O : ℕ →. ℕ) :
    Code.eval O (ofPartrecCodeSep p) = p.eval :=
  eval_eq_of_toPartrecCode?_eq_some (toPartrecCode?_ofPartrecCodeSep p) O

private lemma evalHalt_ofPartrecCodeSep_of_eq_some {p : Nat.Partrec.Code}
    {O : ℕ →. ℕ} {n y : ℕ} (hy : p.eval n = Part.some y) :
    evalHalt O (ofPartrecCodeSep p) n = Part.some ⟨y, 0⟩ := by
  have hy' : y ∈ Code.eval O (ofPartrecCodeSep p) n := by
    rw [eval_ofPartrecCodeSep, hy]; exact Part.mem_some y
  obtain ⟨k, d, hd, rfl⟩ :=
    (Code.mem_eval_iff_exists_evaln (O := O) (σ := partAnswers O)
      (fun _ _ ↦ partAnswers_eq_some_iff)).1 hy'
  have huse : d.use = 0 := (ofPartrecCodeSep_isQueryFree p).use_eq_zero_of_evaln hd
  have hd0 : Code.evaln (partAnswers O) k (ofPartrecCodeSep p) n = some ⟨d.output, 0⟩ := by
    rcases d with ⟨out, use⟩; simp only at huse; subst huse; exact hd
  exact Part.eq_some_iff.2 (mem_evalHalt_iff.2 ⟨k, hd0⟩)

private lemma evalHalt_ofPartrecCodeSep (p : Nat.Partrec.Code) (O : ℕ →. ℕ) (n : ℕ) :
    evalHalt O (ofPartrecCodeSep p) n = (p.eval n).map fun y ↦ ⟨y, 0⟩ := by
  ext d; simp only [Part.mem_map_iff]
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := mem_evalHalt_iff.1 hd
    have huse := (ofPartrecCodeSep_isQueryFree p).use_eq_zero_of_evaln hk
    have hy : d.output ∈ Code.eval O (ofPartrecCodeSep p) n :=
      output_mem_eval (mem_evalHalt_iff.2 ⟨k, hk⟩)
    rw [eval_ofPartrecCodeSep] at hy
    exact ⟨d.output, hy, by rcases d; simp only at huse; subst huse; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← Part.eq_some_iff] at hy
    exact evalHalt_ofPartrecCodeSep_of_eq_some hy ▸ Part.mem_some _

private lemma exists_code_of_computable_nat_sep {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ), evalHalt O c n = Part.some ⟨g n, 0⟩ := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg.partrec)
  exact ⟨ofPartrecCodeSep p, fun O n ↦
    evalHalt_ofPartrecCodeSep_of_eq_some (by simpa using congrFun hp n)⟩

private lemma evalHalt_prec_zero_sep (O : ℕ →. ℕ) (cf cg : Code) (a : ℕ) :
    evalHalt O (.prec cf cg) (Nat.pair a 0) = evalHalt O cf a := by
  ext d; simp only [mem_evalHalt_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨max (Nat.pair a 0) m + 1,
    Code.evaln_succ_prec_zero_eq_some.2 ⟨by omega, Code.evaln_mono (by omega) hm⟩⟩⟩
  cases m with
  | zero => simp at hm
  | succ m => exact ⟨m + 1, (Code.evaln_succ_prec_zero_eq_some.1 hm).2⟩

private lemma evalHalt_prec_succ_sep (O : ℕ →. ℕ) (cf cg : Code) (a k : ℕ) :
    evalHalt O (.prec cf cg) (Nat.pair a (k + 1)) =
      (evalHalt O (.prec cf cg) (Nat.pair a k)).bind fun di ↦
        (evalHalt O cg (Nat.pair a (Nat.pair k di.output))).map fun d' ↦
          ⟨d'.output, max di.use d'.use⟩ := by
  ext d; simp only [mem_evalHalt_iff, Part.mem_bind_iff, Part.mem_map_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, ?_⟩
  · cases m with
    | zero => simp at hm
    | succ m =>
      obtain ⟨-, di, d', hdi, hd', rfl⟩ := Code.evaln_succ_prec_succ_eq_some.1 hm
      exact ⟨di, ⟨m, hdi⟩, d', ⟨m + 1, hd'⟩, rfl⟩
  · rintro ⟨di, ⟨m₁, hm₁⟩, d', ⟨m₂, hm₂⟩, rfl⟩
    exact ⟨max (Nat.pair a (k + 1)) (max m₁ m₂) + 1, Code.evaln_succ_prec_succ_eq_some.2
      ⟨by omega, di, d', Code.evaln_mono (by omega) hm₁,
        Code.evaln_mono (by omega) hm₂, rfl⟩⟩

private lemma exists_code_prefix_halt_sep :
    ∃ ca : Code, ∀ (O : ℕ → ℕ) (a k : ℕ),
      evalHalt (O : ℕ →. ℕ) ca (Nat.pair a k) =
        Part.some ⟨encode ((List.range k).map O), k⟩ := by
  have hstep : Computable fun m : ℕ ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2]) :=
    Primrec.encode.to_comp.comp <| Primrec.list_append.to_comp.comp
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Primrec.fst.to_comp.comp Computable.unpair))
      (Primrec.list_cons.to_comp.comp (Primrec.snd.to_comp.comp Computable.unpair)
        (Computable.const []))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable_nat_sep hstep
  let ca : Code := .prec .zero
    (.comp cs (.pair (.comp .right .right) (.comp .oracle (.comp .left .right))))
  refine ⟨ca, fun O a k ↦ ?_⟩
  induction k with
  | zero => simp [ca, evalHalt_prec_zero_sep]
  | succ k ih => simp [ca, evalHalt_prec_succ_sep, ih, hcs, List.range_succ]

private lemma exists_code_of_partrec_prefix {M : ℕ → ℕ} {g : ℕ × List ℕ →. ℕ}
    (hM : Computable M) (hg : Partrec g) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) (x : ℕ),
      evalHalt (O : ℕ →. ℕ) c x =
        (g (x, (List.range (M x)).map O)).map fun y ↦ ⟨y, M x⟩ := by
  obtain ⟨ca, hca⟩ := exists_code_prefix_halt_sep
  obtain ⟨cM, hcM⟩ := exists_code_of_computable_nat_sep hM
  have hg' : Nat.Partrec fun m : ℕ ↦ g (m.unpair.1, ofNat (List ℕ) m.unpair.2) :=
    Partrec.nat_iff.1 <| hg.comp (Computable.pair (Primrec.fst.to_comp.comp Computable.unpair)
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Primrec.snd.to_comp.comp Computable.unpair)))
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1 hg'
  let idCode : Code := .pair .left .right
  let argCode : Code := .pair idCode (.comp ca (.pair idCode cM))
  refine ⟨.comp (ofPartrecCodeSep p) argCode, fun O x ↦ ?_⟩
  have harg : evalHalt (O : ℕ →. ℕ) argCode x =
      Part.some ⟨Nat.pair x (encode ((List.range (M x)).map O)), M x⟩ := by
    simp [argCode, idCode, hcM, hca]
  have hp_eq : p.eval (Nat.pair x (encode ((List.range (M x)).map O))) =
      g (x, (List.range (M x)).map O) := by
    simpa [Nat.unpair_pair, ofNat_encode] using
      congrFun hp (Nat.pair x (encode ((List.range (M x)).map O)))
  rw [evalHalt_comp, harg, Part.bind_some, evalHalt_ofPartrecCodeSep, hp_eq, Part.map_map]
  congr 1; funext y; simp

private def finsetUpperBoundSep (s : Finset ℕ) : ℕ :=
  (s.sort (· ≤ ·)).foldr (fun v m ↦ max (v + 1) m) 0

private lemma lt_finsetUpperBoundSep {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) :
    v < finsetUpperBoundSep s := by
  have hmem : v ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hv
  rw [finsetUpperBoundSep]; generalize s.sort (· ≤ ·) = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (le_max_left _ _)
    · exact (ih hmem).trans_le (le_max_right _ _)

private lemma limitSeq_block_eq_of_lt_sep (m : ℕ) (hm : 0 < m)
    {step : ℕ → ℕ × (ℕ → Bool) → ℕ × (ℕ → Bool)}
    (h_lt : ∀ s N P, N < (step s (N, P)).1)
    (h_agree : ∀ s N P, ∀ z < m * N, (step s (N, P)).2 z = P z) :
    let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) step
    let limit : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
    (∀ s, s ≤ (seq s).1) ∧ (∀ a b, a ≤ b → (seq a).1 ≤ (seq b).1) ∧
      ∀ s z, z < m * (seq s).1 → limit z = (seq s).2 z := by
  intro seq limit
  have hle : ∀ s, s ≤ (seq s).1 := fun s ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h_lt s _ _))
  have hmono : ∀ a b, a ≤ b → (seq a).1 ≤ (seq b).1 := fun a b hab ↦ by
    induction b with
    | zero => obtain rfl := Nat.le_zero.1 hab; exact le_rfl
    | succ b ih =>
      rcases Nat.le_succ_iff.1 hab with hab | rfl
      · exact (ih hab).trans (Nat.le_of_lt (h_lt b _ _))
      · exact le_rfl
  have hstab : ∀ a b, a ≤ b → ∀ z < m * (seq a).1, (seq b).2 z = (seq a).2 z := fun a b hab ↦ by
    induction b with
    | zero => obtain rfl := Nat.le_zero.1 hab; intro _ _; rfl
    | succ b ih =>
      intro z hz; rcases Nat.le_succ_iff.1 hab with hab | rfl
      · have hle_m : z < m * (seq b).1 := lt_of_lt_of_le hz (Nat.mul_le_mul_left m (hmono a b hab))
        exact (h_agree b _ _ z hle_m).trans (ih hab z hz)
      · rfl
  refine ⟨hle, hmono, fun s z hz ↦ ?_⟩
  have hz1 : z < m * (seq (z + 1)).1 := by
    have := hle (z + 1); exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul_left m this)
  rcases le_total s (z + 1) with hle' | hle'
  · exact hstab s (z + 1) hle' z hz
  · exact (hstab (z + 1) s hle' z hz1).symm

end PrivateHelpers

/-! ### Strict separations in Degtev's hierarchy (`\label{thm:tt-degtev-separations}`) -/

section DegtevSeparations

/-- Strict separation `(3)(a)`: `ManyOneSeqReducible` does not imply `OneOneSeqReducible`. -/
theorem exists_manyOneSeqReducible_and_not_oneOneSeqReducible :
    ∃ A B : ℕ → Bool, ManyOneSeqReducible A B ∧ ¬ OneOneSeqReducible A B := by
  refine ⟨fun _ ↦ true, fun n ↦ decide (n = 0),
    ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨f, -, hinj, hev⟩
  have h0 : f 0 = 0 := of_decide_eq_true (hev 0).symm
  have h1 : f 1 = 0 := of_decide_eq_true (hev 1).symm
  have h01 : (0 : ℕ) = 1 := hinj (h0.trans h1.symm)
  omega

private def evalPosFuel (p : Nat.Partrec.Code) (k : ℕ) : PropFormula ℕ → Bool
  | .top => true
  | .bot => false
  | .var v => (Nat.Partrec.Code.evaln k p v).isSome
  | .neg _ => false
  | .and φ ψ => evalPosFuel p k φ && evalPosFuel p k ψ
  | .or φ ψ => evalPosFuel p k φ || evalPosFuel p k ψ

private lemma evalPosFuel_mono {p : Nat.Partrec.Code} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {φ : PropFormula ℕ} (hpos : PropFormula.IsPositive φ) (h : evalPosFuel p k₁ φ = true) :
    evalPosFuel p k₂ φ = true := by
  induction hpos with
  | var v =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact Option.isSome_iff_exists.2 ⟨y, Nat.Partrec.Code.evaln_mono hk hy⟩
  | and _ _ ih₁ ih₂ =>
    simp only [evalPosFuel, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [evalPosFuel, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (ih₁ h1)) (fun h2 ↦ Or.inr (ih₂ h2))

private lemma eval_eq_true_iff_exists_evalPosFuel {A : Set ℕ} {p : Nat.Partrec.Code}
    (hp : ∀ v, (p.eval v).Dom ↔ v ∈ A) {φ : PropFormula ℕ} (hpos : PropFormula.IsPositive φ) :
    eval (setToSeq A) φ = true ↔ ∃ k, evalPosFuel p k φ = true := by
  induction hpos with
  | var v =>
    simp only [eval_var, setToSeq_apply_eq_true, ← hp v, Part.dom_iff_mem,
      evalPosFuel, Option.isSome_iff_exists]
    exact ⟨fun ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hy; ⟨k, y, hk⟩,
      fun ⟨k, y, hk⟩ ↦ ⟨y, Nat.Partrec.Code.evaln_complete.2 ⟨k, hk⟩⟩⟩
  | and _ _ ih₁ ih₂ =>
    simp only [eval_and, Bool.and_eq_true, ih₁, ih₂, evalPosFuel]
    refine ⟨fun ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩ ↦ ⟨max k₁ k₂,
      evalPosFuel_mono (le_max_left _ _) ‹_› h1,
      evalPosFuel_mono (le_max_right _ _) ‹_› h2⟩,
      fun ⟨k, h1, h2⟩ ↦ ⟨⟨k, h1⟩, ⟨k, h2⟩⟩⟩
  | or _ _ ih₁ ih₂ =>
    simp only [eval_or, Bool.or_eq_true, ih₁, ih₂, evalPosFuel]
    exact ⟨fun h ↦ h.elim (fun ⟨k, h1⟩ ↦ ⟨k, Or.inl h1⟩) (fun ⟨k, h2⟩ ↦ ⟨k, Or.inr h2⟩),
      fun ⟨k, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨k, h1⟩) (fun h2 ↦ Or.inr ⟨k, h2⟩)⟩

private lemma primrec₂_evalPosFuel (p : Nat.Partrec.Code) :
    Primrec₂ fun (k : ℕ) (φ : PropFormula ℕ) ↦ evalPosFuel p k φ := by
  have hf₁ : Primrec fun q : (ℕ × PropFormula ℕ) × PropFormula ℕ × PropFormula ℕ ×
      Bool × Bool ↦ q.2.2.2.1 :=
    Primrec.fst.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd
  have hf₂ : Primrec fun q : (ℕ × PropFormula ℕ) × PropFormula ℕ × PropFormula ℕ ×
      Bool × Bool ↦ q.2.2.2.2 :=
    Primrec.snd.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd
  refine .mk <| (primrec_propFormulaRecOn (φ := fun q : ℕ × PropFormula ℕ ↦ q.2) Primrec.snd
    (v := fun q v ↦ (Nat.Partrec.Code.evaln q.1 p v).isSome)
      (Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.const p)).pair Primrec.snd).to₂
    (Primrec.const true) (Primrec.const false)
    (n := fun _ _ _ ↦ false) (Primrec.const false)
    (a := fun _ _ _ b₁ b₂ ↦ b₁ && b₂) (Primrec.and.comp hf₁ hf₂)
    (o := fun _ _ _ b₁ b₂ ↦ b₁ || b₂) (Primrec.or.comp hf₁ hf₂)).of_eq fun q ↦ ?_
  rcases q with ⟨k, φ⟩; dsimp only
  induction φ <;> simp [evalPosFuel, *]

/-- Strict separation `(3)(b)`: `BTTKSeqReducible 1` does not imply `PositiveSeqReducible` (nor
`ConjunctiveSeqReducible`, `DisjunctiveSeqReducible`, or `ManyOneSeqReducible`). -/
theorem exists_btt1SeqReducible_and_not_positiveSeqReducible :
    ∃ A B : ℕ → Bool, BTTKSeqReducible 1 A B ∧ ¬ PositiveSeqReducible A B ∧
      ¬ ConjunctiveSeqReducible A B ∧ ¬ DisjunctiveSeqReducible A B ∧
      ¬ ManyOneSeqReducible A B := by
  classical
  obtain ⟨A₀, B₀, hRE, _, hAB, _⟩ := TauCeti.friedberg_muchnik
  let K := setToSeq A₀
  have hposNot : ¬ PositiveSeqReducible (complSeq K) K := by
    rintro ⟨f, hf, hpos, hev⟩
    obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
      (Partrec.nat_iff.1 (hRE.map (Primrec₂.const 0).to_comp))
    have hp_dom : ∀ v, (p.eval v).Dom ↔ v ∈ A₀ := fun v ↦ by
      rw [Part.dom_iff_mem, congrFun hp v]
      simp [Part.mem_map_iff]
    have hstep : Computable₂ fun (n k : ℕ) ↦ evalPosFuel p k (f n) :=
      (primrec₂_evalPosFuel p).to_comp.comp₂ Computable.snd (hf.comp Computable.fst)
    have hsearch : Partrec fun n ↦
        Nat.rfind fun k ↦ (Part.some (evalPosFuel p k (f n)) : Part Bool) :=
      Partrec.rfind hstep.partrec
    have hRE_compl : REPred fun n ↦ n ∉ A₀ := by
      refine hsearch.dom_re.of_eq fun n ↦ ?_
      have hn : n ∉ A₀ ↔ eval K (f n) = true := by
        have h1 := hev n
        simp only [complSeq_def, K] at h1
        rw [← h1, Bool.not_eq_true']
        exact setToSeq_apply_eq_false.symm
      rw [hn, eval_eq_true_iff_exists_evalPosFuel hp_dom (hpos n)]
      exact (Nat.rfind_dom (p := fun k ↦ (Part.some (evalPosFuel p k (f n)) : Part Bool))).trans
        ⟨fun ⟨k, hk, _⟩ ↦ ⟨k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦
          ⟨k, by simpa using hk, fun {m} _ ↦ Part.some_dom (evalPosFuel p m (f n))⟩⟩
    exact hAB (((Set.turingReducible_empty_iff _).2
      (ComputablePred.computable_iff_re_compl_re'.2 ⟨hRE, hRE_compl⟩)).trans
      (Set.empty_turingReducible _))
  refine ⟨complSeq K, K, ⟨fun n ↦ .neg (.var n),
    primrec_propFormulaNeg.to_comp.comp primrec_propFormulaVar.to_comp,
    fun n ↦ by simp [PropFormula.isBTT_iff], fun n ↦ by simp [complSeq_def]⟩,
    hposNot, fun h ↦ hposNot h.positiveSeqReducible,
    fun h ↦ hposNot h.positiveSeqReducible,
    fun h ↦ hposNot h.conjunctiveSeqReducible.positiveSeqReducible⟩

private lemma eval_disjunctive_four_cases {φ : PropFormula ℕ} (hφ : PropFormula.IsDisjunctive φ)
    {P : ℕ → Bool} {N : ℕ} :
    let Q := fun (b₀ b₁ : Bool) (z : ℕ) ↦
      if z = 2 * N then b₀ else if z = 2 * N + 1 then b₁ else if z < 2 * N then P z else false
    ∃ b₀ b₁ : Bool, (b₀ && b₁) ≠ eval (Q b₀ b₁) φ := by
  intro Q
  have hor : ∀ (X Y : ℕ → Bool),
      eval (fun z ↦ X z || Y z) φ = (eval X φ || eval Y φ) := by
    intro X Y
    induction hφ with
    | var v => simp
    | or _ _ ih₁ ih₂ =>
      simp only [eval_or, ih₁, ih₂]
      cases eval X _ <;> cases eval Y _ <;> simp
  by_contra h
  push Not at h
  have h10 : eval (Q true false) φ = false := (h true false).symm
  have h01 : eval (Q false true) φ = false := (h false true).symm
  have h11 : eval (Q true true) φ = true := (h true true).symm
  have hQ : Q true true = fun z ↦ Q true false z || Q false true z := by
    ext z; by_cases h1 : z = 2 * N
    · subst h1; simp [Q]
    · by_cases h2 : z = 2 * N + 1
      · subst h2; simp [Q]
      · simp [Q, h1, h2]
  rw [hQ, hor, h10, h01] at h11
  cases h11

private lemma eval_linear_four_cases {φ : PropFormula ℕ} (hφ : PropFormula.IsLinear φ)
    {P : ℕ → Bool} {N : ℕ} :
    let Q := fun (b₀ b₁ : Bool) (z : ℕ) ↦
      if z = 2 * N then b₀ else if z = 2 * N + 1 then b₁ else if z < 2 * N then P z else false
    ∃ b₀ b₁ : Bool, (b₀ && b₁) ≠ eval (Q b₀ b₁) φ := by
  intro Q
  rcases hφ with ⟨c, S, -, hSeval⟩
  have hxor : ∀ s : Finset ℕ,
      xor (xor (s.fold xor false (Q false false)) (s.fold xor false (Q true false)))
          (xor (s.fold xor false (Q false true)) (s.fold xor false (Q true true))) = false := by
    intro s; induction s using Finset.induction_on with
    | empty => rfl
    | insert v t hv ih =>
      rw [Finset.fold_insert hv, Finset.fold_insert hv, Finset.fold_insert hv,
        Finset.fold_insert hv]
      have hv4 : xor (xor (Q false false v) (Q true false v))
          (xor (Q false true v) (Q true true v)) = false := by
        dsimp only [Q]
        by_cases h1 : v = 2 * N
        · subst h1; simp
        · by_cases h2 : v = 2 * N + 1
          · subst h2; simp
          · by_cases h3 : v < 2 * N <;> simp [h1, h2, h3]
      generalize Q false false v = q00 at hv4 ⊢
      generalize Q true false v = q10 at hv4 ⊢
      generalize Q false true v = q01 at hv4 ⊢
      generalize Q true true v = q11 at hv4 ⊢
      generalize t.fold xor false (Q false false) = t00 at ih ⊢
      generalize t.fold xor false (Q true false) = t10 at ih ⊢
      generalize t.fold xor false (Q false true) = t01 at ih ⊢
      generalize t.fold xor false (Q true true) = t11 at ih ⊢
      cases q00 <;> cases q10 <;> cases q01 <;> cases q11 <;>
        (try exact absurd hv4 (by decide)) <;>
        cases t00 <;> cases t10 <;> cases t01 <;> cases t11 <;>
        first | rfl | exact absurd ih (by decide)
  have hs := hxor S
  have hS4 : xor (xor (eval (Q false false) φ) (eval (Q true false) φ))
      (xor (eval (Q false true) φ) (eval (Q true true) φ)) = false := by
    rw [hSeval, hSeval, hSeval, hSeval]
    generalize S.fold xor false (Q false false) = a at hs ⊢
    generalize S.fold xor false (Q true false) = b at hs ⊢
    generalize S.fold xor false (Q false true) = d at hs ⊢
    generalize S.fold xor false (Q true true) = e at hs ⊢
    cases a <;> cases b <;> cases d <;> cases e <;>
      (try exact absurd hs (by decide)) <;> cases c <;> rfl
  by_contra h
  push Not at h
  rw [← h false false, ← h true false, ← h false true, ← h true true] at hS4
  exact Bool.false_ne_true hS4.symm

private noncomputable def sepConjStep (s : ℕ) (st : ℕ × (ℕ → Bool)) : ℕ × (ℕ → Bool) := by
  classical
  exact
    let N := st.1
    let P := st.2
    let p : Nat.Partrec.Code := ofNat Nat.Partrec.Code s
    if hdom : ∃ m, p.eval N = Part.some m then
      let φ : PropFormula ℕ := ofNat (PropFormula ℕ) hdom.choose
      let Q := fun (b₀ b₁ : Bool) (z : ℕ) ↦
        if z = 2 * N then b₀ else if z = 2 * N + 1 then b₁ else if z < 2 * N then P z else false
      let M := max (N + 1) (finsetUpperBoundSep (PropFormula.vars φ) / 2 + 1)
      if hdisj : PropFormula.IsDisjunctive φ then
        let h4 := eval_disjunctive_four_cases hdisj (P := P) (N := N)
        (M, Q h4.choose h4.choose_spec.choose)
      else if hlin : PropFormula.IsLinear φ then
        let h4 := eval_linear_four_cases hlin (P := P) (N := N)
        (M, Q h4.choose h4.choose_spec.choose)
      else
        (N + 1, P)
    else
      (N + 1, P)

/-- Strict separation `(3)(c)` (primal): there exist `A, B : ℕ → Bool` such that
`ConjunctiveSeqReducible A B` and `BTTKSeqReducible 2 A B`, yet `¬ DisjunctiveSeqReducible A B`
and `¬ LinearSeqReducible A B`. -/
theorem exists_conjunctiveAndBTT2SeqReducible_and_not_disjunctiveOrLinearSeqReducible :
    ∃ A B : ℕ → Bool, ConjunctiveSeqReducible A B ∧ BTTKSeqReducible 2 A B ∧
      ¬ DisjunctiveSeqReducible A B ∧ ¬ LinearSeqReducible A B := by
  classical
  have h_lt : ∀ s N P, N < (sepConjStep s (N, P)).1 := by
    intro s N P; dsimp only [sepConjStep]
    by_cases hdom : ∃ m, (ofNat Nat.Partrec.Code s).eval N = Part.some m
    · rw [dite_eq_left hdom]
      by_cases hdisj : PropFormula.IsDisjunctive (ofNat (PropFormula ℕ) hdom.choose)
      · rw [dite_eq_left hdisj]; exact lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
      · rw [dite_eq_right hdisj]
        by_cases hlin : PropFormula.IsLinear (ofNat (PropFormula ℕ) hdom.choose)
        · rw [dite_eq_left hlin]; exact lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
        · rw [dite_eq_right hlin]; exact Nat.lt_succ_self N
    · rw [dite_eq_right hdom]; exact Nat.lt_succ_self N
  have h_agree : ∀ s N P, ∀ z < 2 * N, (sepConjStep s (N, P)).2 z = P z := by
    intro s N P z hz; dsimp only [sepConjStep]
    by_cases hdom : ∃ m, (ofNat Nat.Partrec.Code s).eval N = Part.some m
    · rw [dite_eq_left hdom]
      have h1 : z ≠ 2 * N := by omega
      have h2 : z ≠ 2 * N + 1 := by omega
      by_cases hdisj : PropFormula.IsDisjunctive (ofNat (PropFormula ℕ) hdom.choose)
      · rw [dite_eq_left hdisj]; dsimp only
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hz]
      · rw [dite_eq_right hdisj]
        by_cases hlin : PropFormula.IsLinear (ofNat (PropFormula ℕ) hdom.choose)
        · rw [dite_eq_left hlin]; dsimp only
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hz]
        · rw [dite_eq_right hlin]
    · rw [dite_eq_right hdom]
  let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) sepConjStep
  let B : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
  let A : ℕ → Bool := fun x ↦ B (2 * x) && B (2 * x + 1)
  have hlimB : ∀ s z, z < 2 * (seq s).1 → B z = (seq s).2 z :=
    (limitSeq_block_eq_of_lt_sep 2 (by decide) h_lt h_agree).2.2
  have hf_comp : Computable fun x ↦ PropFormula.and (.var (2 * x)) (.var (2 * x + 1)) :=
    primrec₂_propFormulaAnd.to_comp.comp
      (primrec_propFormulaVar.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      (primrec_propFormulaVar.to_comp.comp
        (Primrec.succ.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)))
  suffices hdiag : ∀ (f : ℕ → PropFormula ℕ), (∀ n, A n = eval B (f n)) →
      ∀ p : Nat.Partrec.Code, (∀ n, p.eval n = Part.some (encode (f n))) →
        ¬ PropFormula.IsDisjunctive (f (seq (encode p)).1) ∧
          ¬ PropFormula.IsLinear (f (seq (encode p)).1) from
    ⟨A, B, ⟨_, hf_comp, fun x ↦ .and (.var _) (.var _), fun _ ↦ rfl⟩,
      ⟨_, hf_comp, fun x ↦ by
        rw [PropFormula.isBTT_iff (c := 2)]
        have hvars : PropFormula.vars (.and (.var (2 * x)) (.var (2 * x + 1))) =
            {2 * x, 2 * x + 1} := by
          simp only [PropFormula.vars_and, PropFormula.vars_var]
          ext; simp
        rw [hvars]
        exact (Finset.card_insert_le _ _).trans (by simp),
        fun _ ↦ rfl⟩,
      fun ⟨f, hf, hdisj, hev⟩ ↦ by
        obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
          (Partrec.nat_iff.1 (Computable.encode.comp hf).partrec)
        exact (hdiag f hev p (fun n ↦ by simpa using congrFun hp n)).1 (hdisj _),
      fun ⟨f, hf, hlin, hev⟩ ↦ by
        obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
          (Partrec.nat_iff.1 (Computable.encode.comp hf).partrec)
        exact (hdiag f hev p (fun n ↦ by simpa using congrFun hp n)).2 (hlin _)⟩
  intro f hev p hp
  let s := encode p
  let N := (seq s).1
  let P := (seq s).2
  have hps : ofNat Nat.Partrec.Code s = p := ofNat_encode p
  have hdom : ∃ m, (ofNat Nat.Partrec.Code s).eval N = Part.some m :=
    ⟨encode (f N), by simpa [hps] using hp N⟩
  have hφ_eq : ofNat (PropFormula ℕ) hdom.choose = f N := by
    have hm : (ofNat Nat.Partrec.Code s).eval N = Part.some (encode (f N)) := by
      simpa [hps] using hp N
    have h1 : hdom.choose = encode (f N) := Part.some_inj.1 (hdom.choose_spec.symm.trans hm)
    rw [h1, ofNat_encode]
  have hstep_eq : seq (s + 1) = sepConjStep s (N, P) := rfl
  have hcheck : ∀ b₀ b₁ : Bool,
      sepConjStep s (N, P) =
        (max (N + 1) (finsetUpperBoundSep (PropFormula.vars (f N)) / 2 + 1),
          fun z ↦ if z = 2 * N then b₀ else if z = 2 * N + 1 then b₁
            else if z < 2 * N then P z else false) →
      (b₀ && b₁) = eval (fun z ↦ if z = 2 * N then b₀ else if z = 2 * N + 1 then b₁
        else if z < 2 * N then P z else false) (f N) := by
    intro b₀ b₁ hstep_val
    have hN_lt : 2 * N < 2 * (seq (s + 1)).1 := by rw [hstep_eq, hstep_val]; dsimp only; omega
    have hN1_lt : 2 * N + 1 < 2 * (seq (s + 1)).1 := by
      rw [hstep_eq, hstep_val]; dsimp only; omega
    have hB0 : B (2 * N) = b₀ := by rw [hlimB (s + 1) (2 * N) hN_lt, hstep_eq, hstep_val]; simp
    have hB1 : B (2 * N + 1) = b₁ := by
      rw [hlimB (s + 1) (2 * N + 1) hN1_lt, hstep_eq, hstep_val]; simp
    have hev_eq : eval B (f N) = eval (fun z ↦ if z = 2 * N then b₀
        else if z = 2 * N + 1 then b₁ else if z < 2 * N then P z else false) (f N) := by
      refine eval_eq_of_eqOn_vars fun v hv ↦ ?_
      have hv_lt : v < 2 * (seq (s + 1)).1 := by
        have h1 := lt_finsetUpperBoundSep hv; rw [hstep_eq, hstep_val]; dsimp only; omega
      rw [hlimB (s + 1) v hv_lt, hstep_eq, hstep_val]
    have hAN : A N = (b₀ && b₁) := by dsimp only [A]; rw [hB0, hB1]
    rw [← hAN, ← hev_eq, hev N]
  refine ⟨fun hdisj ↦ ?_, fun hlin ↦ ?_⟩
  · have hdisj' : PropFormula.IsDisjunctive (f N) := hdisj
    have h4 := eval_disjunctive_four_cases hdisj' (P := P) (N := N)
    refine h4.choose_spec.choose_spec (hcheck _ _ ?_)
    dsimp only [sepConjStep]; rw [dite_eq_left hdom]
    simp only [hφ_eq]; rw [dite_eq_left hdisj']
  · by_cases hdisj : PropFormula.IsDisjunctive (f N)
    · have h4 := eval_disjunctive_four_cases hdisj (P := P) (N := N)
      refine h4.choose_spec.choose_spec (hcheck _ _ ?_)
      dsimp only [sepConjStep]; rw [dite_eq_left hdom]
      simp only [hφ_eq]; rw [dite_eq_left hdisj]
    · have hlin' : PropFormula.IsLinear (f N) := hlin
      have h4 := eval_linear_four_cases hlin' (P := P) (N := N)
      refine h4.choose_spec.choose_spec (hcheck _ _ ?_)
      dsimp only [sepConjStep]; rw [dite_eq_left hdom]
      simp only [hφ_eq]; rw [dite_eq_right hdisj, dite_eq_left hlin']

/-- Strict separation `(3)(c)` (dual): there exist `A, B : ℕ → Bool` such that
`DisjunctiveSeqReducible A B` and `BTTKSeqReducible 2 A B`, yet `¬ ConjunctiveSeqReducible A B`
and `¬ LinearSeqReducible A B`. -/
theorem exists_disjunctiveAndBTT2SeqReducible_and_not_conjunctiveOrLinearSeqReducible :
    ∃ A B : ℕ → Bool, DisjunctiveSeqReducible A B ∧ BTTKSeqReducible 2 A B ∧
      ¬ ConjunctiveSeqReducible A B ∧ ¬ LinearSeqReducible A B := by
  obtain ⟨A, B, hconj, hbtt2, hndisj, hnlin⟩ :=
    exists_conjunctiveAndBTT2SeqReducible_and_not_disjunctiveOrLinearSeqReducible
  refine ⟨complSeq A, complSeq B,
    conjunctiveSeqReducible_complSeq_iff.1 hconj,
    bttkSeqReducible_complSeq_left_iff.2 (bttkSeqReducible_complSeq_right_iff.2 hbtt2),
    fun hc ↦ hndisj (disjunctiveSeqReducible_complSeq_iff.2 (by simpa using hc)),
    fun hl ↦ hnlin (linearSeqReducible_complSeq_left_iff.1
      (linearSeqReducible_complSeq_right_iff.1 hl))⟩

private def xorFormula (φ ψ : PropFormula ℕ) : PropFormula ℕ :=
  .or (.and φ (.neg ψ)) (.and (.neg φ) ψ)

@[simp] private lemma eval_xorFormula (X : ℕ → Bool) (φ ψ : PropFormula ℕ) :
    eval X (xorFormula φ ψ) = xor (eval X φ) (eval X ψ) := by
  simp only [xorFormula, eval_or, eval_and, eval_neg]
  cases eval X φ <;> cases eval X ψ <;> rfl

@[simp] private lemma vars_xorFormula (φ ψ : PropFormula ℕ) :
    PropFormula.vars (xorFormula φ ψ) = PropFormula.vars φ ∪ PropFormula.vars ψ := by
  simp [xorFormula]

private lemma isLinear_xorFormula {φ ψ : PropFormula ℕ}
    (hφ : PropFormula.IsLinear φ) (hψ : PropFormula.IsLinear ψ) :
    PropFormula.IsLinear (xorFormula φ ψ) := by
  classical
  rcases hφ with ⟨c₁, S₁, hS₁, hev₁⟩
  rcases hψ with ⟨c₂, S₂, hS₂, hev₂⟩
  have hsymm : ∀ A B : Finset ℕ, ∀ X : ℕ → Bool,
      ((A ∪ B) \ (A ∩ B)).fold xor false X = xor (A.fold xor false X) (B.fold xor false X) := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro B X; by_cases haB : a ∈ B
      · have hmem : a ∈ (s ∪ B) \ (s ∩ B) :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right s haB, fun h ↦ ha (Finset.mem_inter.1 h).1⟩
        have her : (((s ∪ B) \ (s ∩ B)).erase a).fold xor false X =
            xor (X a) (((s ∪ B) \ (s ∩ B)).fold xor false X) := by
          conv_rhs => rw [← Finset.insert_erase hmem, Finset.fold_insert (Finset.notMem_erase a _)]
          cases X a <;> cases (((s ∪ B) \ (s ∩ B)).erase a).fold xor false X <;> rfl
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right s haB),
          Finset.insert_inter_of_mem haB, Finset.sdiff_insert, her, ih B X, Finset.fold_insert ha]
        cases X a <;> cases s.fold xor false X <;> cases B.fold xor false X <;> rfl
      · have hnot : a ∉ (s ∪ B) \ (s ∩ B) :=
          fun h ↦ (Finset.mem_union.1 (Finset.mem_sdiff.1 h).1).elim ha haB
        rw [Finset.insert_union, Finset.insert_inter_of_notMem haB,
          Finset.insert_sdiff_of_notMem _ (fun h ↦ haB (Finset.mem_inter.1 h).2),
          Finset.fold_insert hnot, ih B X, Finset.fold_insert ha]
        cases X a <;> cases s.fold xor false X <;> cases B.fold xor false X <;> rfl
  refine ⟨xor c₁ c₂, (S₁ ∪ S₂) \ (S₁ ∩ S₂), fun v hv ↦ ?_, fun X ↦ ?_⟩
  · rw [vars_xorFormula]
    rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hv).1 with hv | hv
    · exact Finset.mem_union_left _ (hS₁ hv)
    · exact Finset.mem_union_right _ (hS₂ hv)
  · rw [eval_xorFormula, hev₁, hev₂, hsymm S₁ S₂ X]
    cases c₁ <;> cases c₂ <;> cases S₁.fold xor false X <;> cases S₂.fold xor false X <;> rfl

private def parityFormula : List ℕ → PropFormula ℕ
  | [] => .bot
  | v :: vs => xorFormula (.var v) (parityFormula vs)

@[simp] private lemma eval_parityFormula (X : ℕ → Bool) (L : List ℕ) :
    eval X (parityFormula L) = L.foldr (fun v acc ↦ xor (X v) acc) false := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [parityFormula, ih]

private lemma vars_parityFormula_subset (L : List ℕ) :
    PropFormula.vars (parityFormula L) ⊆ L.toFinset := by
  induction L with
  | nil => simp [parityFormula]
  | cons v vs ih =>
    intro u hu
    simp only [parityFormula, vars_xorFormula, Finset.mem_union, PropFormula.vars_var,
      List.toFinset_cons, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    exact hu.imp id fun h ↦ ih h

private lemma isLinear_parityFormula (L : List ℕ) : PropFormula.IsLinear (parityFormula L) := by
  induction L with
  | nil => exact ⟨false, ∅, by simp, fun _ ↦ rfl⟩
  | cons v vs ih =>
    exact isLinear_xorFormula (PropFormula.isManyOne_iff.2 ⟨v, rfl⟩).isLinear ih

private lemma primrec_parityFormula : Primrec parityFormula := by
  have hstep : Primrec fun p : ℕ × PropFormula ℕ ↦ xorFormula (.var p.1) p.2 :=
    primrec₂_propFormulaOr.comp
      (primrec₂_propFormulaAnd.comp (primrec_propFormulaVar.comp Primrec.fst)
        (primrec_propFormulaNeg.comp Primrec.snd))
      (primrec₂_propFormulaAnd.comp (primrec_propFormulaNeg.comp
        (primrec_propFormulaVar.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const (PropFormula.bot : PropFormula ℕ))
    ((hstep.comp Primrec.snd : Primrec (fun q : List ℕ × (ℕ × PropFormula ℕ) ↦
      xorFormula (.var q.2.1) q.2.2)).to₂)).of_eq fun L ↦ by
      induction L with
      | nil => rfl
      | cons v vs ih => exact congrArg (xorFormula (.var v)) ih

private lemma foldr_xor_eq_of_eqOn {X Y : ℕ → Bool} {L : List ℕ}
    (h : ∀ v ∈ L, X v = Y v) :
    L.foldr (fun v acc ↦ xor (X v) acc) false = L.foldr (fun v acc ↦ xor (Y v) acc) false := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons]
    rw [h v List.mem_cons_self, ih fun u hu ↦ h u (List.mem_cons_of_mem v hu)]

private lemma foldr_xor_flip_unique {L : List ℕ} (hnd : L.Nodup) {z₀ : ℕ} (hz₀ : z₀ ∈ L)
    (P₀ : ℕ → Bool) :
    ∀ target : Bool,
      let P' := fun z ↦ if z = z₀ then
        xor target ((L.erase z₀).foldr (fun v acc ↦ xor (P₀ v) acc) false) else P₀ z
      L.foldr (fun v acc ↦ xor (P' v) acc) false = target := by
  induction L with
  | nil => simp at hz₀
  | cons v vs ih =>
    intro target P'
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hz₀ with rfl | hvs
    · have her : (z₀ :: vs).erase z₀ = vs := by simp
      have hrest : vs.foldr (fun u acc ↦ xor (P' u) acc) false =
          vs.foldr (fun u acc ↦ xor (P₀ u) acc) false :=
        foldr_xor_eq_of_eqOn fun u hu ↦
          ite_eq_right (fun (h : u = z₀) ↦ False.elim (hnd.1 (h ▸ hu)))
      have hPv : P' z₀ = xor target (vs.foldr (fun u acc ↦ xor (P₀ u) acc) false) := by
        dsimp only [P']; rw [ite_eq_left rfl, her]
      simp only [List.foldr_cons, hrest, hPv]
      cases target <;> cases vs.foldr (fun u acc ↦ xor (P₀ u) acc) false <;> rfl
    · have hne : v ≠ z₀ := fun h ↦ hnd.1 (h ▸ hvs)
      have her : (v :: vs).erase z₀ = v :: vs.erase z₀ := by simp [hne]
      have hPv : P' v = P₀ v := ite_eq_right (fun h ↦ False.elim (hne h))
      have hP'eq : ∀ u ∈ vs, P' u = if u = z₀ then xor (xor target (P₀ v))
          ((vs.erase z₀).foldr (fun w acc ↦ xor (P₀ w) acc) false) else P₀ u := by
        intro u _; dsimp only [P']; split_ifs
        · rw [her, List.foldr_cons]
          cases target <;> cases P₀ v <;>
            cases (vs.erase z₀).foldr (fun w acc ↦ xor (P₀ w) acc) false <;> rfl
        · rfl
      have hvs_eq : vs.foldr (fun u acc ↦ xor (P' u) acc) false = xor target (P₀ v) := by
        rw [foldr_xor_eq_of_eqOn hP'eq, ih hnd.2 hvs (xor target (P₀ v))]
      simp only [List.foldr_cons, hPv, hvs_eq]
      cases target <;> cases P₀ v <;> rfl

private noncomputable def sepBttkStep (k : ℕ) (s : ℕ) (st : ℕ × (ℕ → Bool)) :
    ℕ × (ℕ → Bool) := by
  classical
  exact
    let N := st.1
    let P := st.2
    let p : Nat.Partrec.Code := ofNat Nat.Partrec.Code s
    if hdom : ∃ m, p.eval N = Part.some m then
      let φ : PropFormula ℕ := ofNat (PropFormula ℕ) hdom.choose
      if hcard : (PropFormula.vars φ).card ≤ k then
        let L : List ℕ := (List.range (k + 1)).map fun j ↦ (k + 1) * N + j
        have hLcard : (PropFormula.vars φ).card < L.toFinset.card := by
          have hnd : L.Nodup :=
            List.nodup_range.map fun a b (h : (k + 1) * N + a = (k + 1) * N + b) ↦ by omega
          rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]; omega
        have hex : ∃ z₀ ∈ L.toFinset, z₀ ∉ PropFormula.vars φ :=
          Finset.exists_mem_notMem_of_card_lt_card hLcard
        let z₀ := hex.choose
        let P₀ : ℕ → Bool := fun z ↦ if z < (k + 1) * N then P z else false
        let target : Bool := !(eval P₀ φ)
        let P' : ℕ → Bool := fun z ↦ if z = z₀ then
          xor target ((L.erase z₀).foldr (fun v acc ↦ xor (P₀ v) acc) false) else P₀ z
        let M := max (N + 1) (finsetUpperBoundSep (PropFormula.vars φ) / (k + 1) + 1)
        (M, P')
      else
        (N + 1, P)
    else
      (N + 1, P)

/-- Strict separation `(3)(d)`: for every `k ≥ 1`, there exist `A, B : ℕ → Bool` such that
`BTTKSeqReducible (k + 1) A B` and `LinearSeqReducible A B`, yet `¬ BTTKSeqReducible k A B`. -/
theorem forall_exists_bttkSuccAndLinearSeqReducible_and_not_bttkSeqReducible :
    ∀ k : ℕ, 1 ≤ k → ∃ A B : ℕ → Bool, BTTKSeqReducible (k + 1) A B ∧
      LinearSeqReducible A B ∧ ¬ BTTKSeqReducible k A B := by
  intro k hk
  classical
  have h_lt : ∀ s N P, N < (sepBttkStep k s (N, P)).1 := by
    intro s N P; dsimp only [sepBttkStep]; split_ifs <;> omega
  have h_agree : ∀ s N P, ∀ z < (k + 1) * N, (sepBttkStep k s (N, P)).2 z = P z := by
    intro s N P z hz; dsimp only [sepBttkStep]
    split_ifs with hdom hcard
    · set L : List ℕ := (List.range (k + 1)).map fun j ↦ (k + 1) * N + j
      have hLcard :
          (PropFormula.vars (ofNat (PropFormula ℕ) hdom.choose)).card < L.toFinset.card := by
        have hnd : L.Nodup := List.nodup_range.map fun a b (h : (k + 1) * N + a = (k + 1) * N + b) ↦
          by omega
        rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]; omega
      set hex := Finset.exists_mem_notMem_of_card_lt_card hLcard
      have hz₀_mem : hex.choose ∈ L := List.mem_toFinset.1 hex.choose_spec.1
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hz₀_mem
      have hne : z ≠ hex.choose := by omega
      dsimp only
      rw [ite_eq_right (fun h ↦ False.elim (hne h)), ite_eq_left hz]
    · rfl
    · rfl
  let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) (sepBttkStep k)
  let B : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
  let L : ℕ → List ℕ := fun x ↦ (List.range (k + 1)).map fun j ↦ (k + 1) * x + j
  let A : ℕ → Bool := fun x ↦ (L x).foldr (fun v acc ↦ xor (B v) acc) false
  have hlimB : ∀ s z, z < (k + 1) * (seq s).1 → B z = (seq s).2 z :=
    (limitSeq_block_eq_of_lt_sep (k + 1) (by omega) h_lt h_agree).2.2
  have hL_comp : Computable L :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.const (k + 1)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (k + 1)) Primrec.fst)
        Primrec.snd).to₂).to_comp
  refine ⟨A, B, ⟨fun x ↦ parityFormula (L x), primrec_parityFormula.to_comp.comp hL_comp,
    fun x ↦ ?_, fun x ↦ by simp [A]⟩,
    ⟨fun x ↦ parityFormula (L x), primrec_parityFormula.to_comp.comp hL_comp,
      fun x ↦ isLinear_parityFormula (L x), fun x ↦ by simp [A]⟩, ?_⟩
  · rw [PropFormula.isBTT_iff]
    exact (Finset.card_le_card (vars_parityFormula_subset (L x))).trans
      ((List.toFinset_card_le _).trans (by simp [L]))
  · rintro ⟨f, hf, hbtt, hev⟩
    obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
      (Partrec.nat_iff.1 (Computable.encode.comp hf).partrec)
    let s := encode p
    let N := (seq s).1
    let P := (seq s).2
    have hps : ofNat Nat.Partrec.Code s = p := ofNat_encode p
    have hdom : ∃ m, (ofNat Nat.Partrec.Code s).eval N = Part.some m :=
      ⟨encode (f N), by simpa [hps] using congrFun hp N⟩
    have hφ_eq : ofNat (PropFormula ℕ) hdom.choose = f N := by
      have hm : (ofNat Nat.Partrec.Code s).eval N = Part.some (encode (f N)) := by
        simpa [hps] using congrFun hp N
      have h1 : hdom.choose = encode (f N) := Part.some_inj.1 (hdom.choose_spec.symm.trans hm)
      rw [h1, ofNat_encode]
    have hcard : (PropFormula.vars (f N)).card ≤ k := PropFormula.isBTT_iff.1 (hbtt N)
    have hstep_eq : seq (s + 1) = sepBttkStep k s (N, P) := rfl
    have hLnd : (L N).Nodup := List.nodup_range.map
      fun a b (h : (k + 1) * N + a = (k + 1) * N + b) ↦ by omega
    have hLcard : (PropFormula.vars (f N)).card < (L N).toFinset.card := by
      rw [List.toFinset_card_of_nodup hLnd, List.length_map, List.length_range]; omega
    set hex := Finset.exists_mem_notMem_of_card_lt_card hLcard
    let z₀ := hex.choose
    have hz₀_mem : z₀ ∈ L N := List.mem_toFinset.1 hex.choose_spec.1
    have hz₀_not : z₀ ∉ PropFormula.vars (f N) := hex.choose_spec.2
    let P₀ : ℕ → Bool := fun z ↦ if z < (k + 1) * N then P z else false
    let target : Bool := !(eval P₀ (f N))
    let P' : ℕ → Bool := fun z ↦ if z = z₀ then
      xor target (((L N).erase z₀).foldr (fun v acc ↦ xor (P₀ v) acc) false) else P₀ z
    have hstep_val : sepBttkStep k s (N, P) =
        (max (N + 1) (finsetUpperBoundSep (PropFormula.vars (f N)) / (k + 1) + 1), P') := by
      dsimp only [sepBttkStep]
      rw [dite_eq_left hdom]
      simp only [hφ_eq, dite_eq_left hcard]
      rfl
    have hAN : A N = target := by
      have hB_eq : ∀ v ∈ L N, B v = P' v := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_range] at hj
        have hv_lt : (k + 1) * N + j < (k + 1) * (seq (s + 1)).1 := by
          rw [hstep_eq, hstep_val]; dsimp only
          have hm1 : N + 1 ≤
              max (N + 1) (finsetUpperBoundSep (PropFormula.vars (f N)) / (k + 1) + 1) :=
            le_max_left _ _
          nlinarith
        rw [hlimB (s + 1) ((k + 1) * N + j) hv_lt, hstep_eq, hstep_val]
      dsimp only [A]
      rw [foldr_xor_eq_of_eqOn hB_eq]
      exact foldr_xor_flip_unique hLnd hz₀_mem P₀ target
    have hev_eq : eval B (f N) = eval P₀ (f N) := by
      refine eval_eq_of_eqOn_vars fun v hv ↦ ?_
      have hv_lt : v < (k + 1) * (seq (s + 1)).1 := by
        have h1 := lt_finsetUpperBoundSep hv
        rw [hstep_eq, hstep_val]; dsimp only
        have hm1 : finsetUpperBoundSep (PropFormula.vars (f N)) / (k + 1) + 1 ≤
            max (N + 1) (finsetUpperBoundSep (PropFormula.vars (f N)) / (k + 1) + 1) :=
          le_max_right _ _
        have hdiv : finsetUpperBoundSep (PropFormula.vars (f N)) <
            (k + 1) * (finsetUpperBoundSep (PropFormula.vars (f N)) / (k + 1) + 1) := by
          have := Nat.div_add_mod (finsetUpperBoundSep (PropFormula.vars (f N))) (k + 1)
          have := Nat.mod_lt (finsetUpperBoundSep (PropFormula.vars (f N)))
            (by omega : 0 < k + 1)
          nlinarith
        nlinarith
      rw [hlimB (s + 1) v hv_lt, hstep_eq, hstep_val]
      exact ite_eq_right (by rintro rfl; exact hz₀_not hv)
    have hcontr := hev N
    rw [hAN, hev_eq] at hcontr
    exact (Bool.not_eq_self (eval P₀ (f N))).1 hcontr

private noncomputable def sepLinNotBttStep (s : ℕ) (st : ℕ × (ℕ → Bool)) :
    ℕ × (ℕ → Bool) := by
  classical
  exact
    let N := st.1
    let P := st.2
    let e := s.unpair.1
    let k := s.unpair.2
    let p : Nat.Partrec.Code := ofNat Nat.Partrec.Code e
    let x := N + k
    if hdom : ∃ m, p.eval x = Part.some m then
      let φ : PropFormula ℕ := ofNat (PropFormula ℕ) hdom.choose
      if hcard : (PropFormula.vars φ).card ≤ k then
        let L : List ℕ := List.range (x + 1)
        let I : Finset ℕ := ((List.range (k + 1)).map fun j ↦ N + j).toFinset
        have hIcard : (PropFormula.vars φ).card < I.card := by
          have hnd : ((List.range (k + 1)).map fun j ↦ N + j).Nodup :=
            List.nodup_range.map fun a b (h : N + a = N + b) ↦ by omega
          rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]; omega
        have hex : ∃ z₀ ∈ I, z₀ ∉ PropFormula.vars φ :=
          Finset.exists_mem_notMem_of_card_lt_card hIcard
        let z₀ := hex.choose
        let P₀ : ℕ → Bool := fun z ↦ if z < N then P z else false
        let target : Bool := !(eval P₀ φ)
        let P' : ℕ → Bool := fun z ↦ if z = z₀ then
          xor target ((L.erase z₀).foldr (fun v acc ↦ xor (P₀ v) acc) false) else P₀ z
        let M := max (x + 1) (finsetUpperBoundSep (PropFormula.vars φ) + 1)
        (M, P')
      else
        (N + 1, P)
    else
      (N + 1, P)

/-- Strict separation `(3)(e)`: `LinearSeqReducible` does not imply `BoundedTTSeqReducible`. -/
theorem exists_linearSeqReducible_and_not_boundedTTSeqReducible :
    ∃ A B : ℕ → Bool, LinearSeqReducible A B ∧ ¬ BoundedTTSeqReducible A B := by
  classical
  have h_lt : ∀ s N P, N < (sepLinNotBttStep s (N, P)).1 := by
    intro s N P; dsimp only [sepLinNotBttStep]; split_ifs <;> omega
  have h_agree : ∀ s N P, ∀ z < 1 * N, (sepLinNotBttStep s (N, P)).2 z = P z := by
    intro s N P z hz; rw [one_mul] at hz; dsimp only [sepLinNotBttStep]
    split_ifs with hdom hcard
    · set I : Finset ℕ := ((List.range (s.unpair.2 + 1)).map fun j ↦ N + j).toFinset
      have hIcard : (PropFormula.vars (ofNat (PropFormula ℕ) hdom.choose)).card < I.card := by
        have hnd : ((List.range (s.unpair.2 + 1)).map fun j ↦ N + j).Nodup :=
          List.nodup_range.map fun a b (h : N + a = N + b) ↦ by omega
        rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]; omega
      set hex := Finset.exists_mem_notMem_of_card_lt_card hIcard
      obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.mem_toFinset.1 hex.choose_spec.1)
      have hne : z ≠ hex.choose := by omega
      dsimp only
      rw [ite_eq_right (fun h ↦ False.elim (hne h)), ite_eq_left hz]
    · rfl
    · rfl
  let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) sepLinNotBttStep
  let B : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
  let A : ℕ → Bool := fun x ↦ (List.range (x + 1)).foldr (fun v acc ↦ xor (B v) acc) false
  have hlimB : ∀ s z, z < 1 * (seq s).1 → B z = (seq s).2 z :=
    (limitSeq_block_eq_of_lt_sep 1 (by decide) h_lt h_agree).2.2
  have hL_comp : Computable fun x ↦ List.range (x + 1) :=
    Primrec.list_range.to_comp.comp Primrec.succ.to_comp
  refine ⟨A, B, ⟨fun x ↦ parityFormula (List.range (x + 1)),
    primrec_parityFormula.to_comp.comp hL_comp,
    fun x ↦ isLinear_parityFormula (List.range (x + 1)), fun x ↦ by simp [A]⟩, ?_⟩
  rintro ⟨k, f, hf, hbtt, hev⟩
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
    (Partrec.nat_iff.1 (Computable.encode.comp hf).partrec)
  let s := Nat.pair (encode p) k
  let N := (seq s).1
  let P := (seq s).2
  let x := N + k
  have hps : ofNat Nat.Partrec.Code s.unpair.1 = p := by
    rw [Nat.unpair_pair, ofNat_encode]
  have hks : s.unpair.2 = k := by simp [s]
  have hdom : ∃ m, (ofNat Nat.Partrec.Code s.unpair.1).eval x = Part.some m :=
    ⟨encode (f x), by simpa [hps] using congrFun hp x⟩
  have hcard : (PropFormula.vars (f x)).card ≤ k := PropFormula.isBTT_iff.1 (hbtt x)
  have hstep_eq : seq (s + 1) = sepLinNotBttStep s (N, P) := rfl
  let L : List ℕ := List.range (x + 1)
  have hLnd : L.Nodup := List.nodup_range
  let I : Finset ℕ := ((List.range (k + 1)).map fun j ↦ N + j).toFinset
  have hIcard : (PropFormula.vars (f x)).card < I.card := by
    have hnd : ((List.range (k + 1)).map fun j ↦ N + j).Nodup :=
      List.nodup_range.map fun a b (h : N + a = N + b) ↦ by omega
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]; omega
  set hex := Finset.exists_mem_notMem_of_card_lt_card hIcard
  let z₀ := hex.choose
  have hz₀_mem : z₀ ∈ L := by
    obtain ⟨j, hj, hjz⟩ := List.mem_map.1 (List.mem_toFinset.1 hex.choose_spec.1)
    rw [List.mem_range] at hj
    exact List.mem_range.2 (by dsimp only [z₀]; omega)
  have hz₀_not : z₀ ∉ PropFormula.vars (f x) := hex.choose_spec.2
  let P₀ : ℕ → Bool := fun z ↦ if z < N then P z else false
  let target : Bool := !(eval P₀ (f x))
  let P' : ℕ → Bool := fun z ↦ if z = z₀ then
    xor target ((L.erase z₀).foldr (fun v acc ↦ xor (P₀ v) acc) false) else P₀ z
  have hstep_val : sepLinNotBttStep s (N, P) =
      (max (x + 1) (finsetUpperBoundSep (PropFormula.vars (f x)) + 1), P') := by
    have hdom' : ∃ m, (ofNat Nat.Partrec.Code s.unpair.1).eval (N + s.unpair.2) = Part.some m :=
      by simpa [hks] using hdom
    have hφ' : ofNat (PropFormula ℕ) hdom'.choose = f x := by
      have hm : (ofNat Nat.Partrec.Code s.unpair.1).eval (N + s.unpair.2) =
          Part.some (encode (f x)) := by simpa [hps, hks] using congrFun hp x
      have h1 : hdom'.choose = encode (f x) := Part.some_inj.1 (hdom'.choose_spec.symm.trans hm)
      rw [h1, ofNat_encode]
    have hcard' : (PropFormula.vars (ofNat (PropFormula ℕ) hdom'.choose)).card ≤ s.unpair.2 := by
      rw [hφ', hks]; exact hcard
    have hIcard' : (PropFormula.vars (ofNat (PropFormula ℕ) hdom'.choose)).card <
        ((List.range (s.unpair.2 + 1)).map fun j ↦ N + j).toFinset.card := by
      rw [hφ', hks]; exact hIcard
    have hhex_eq : (Finset.exists_mem_notMem_of_card_lt_card hIcard').choose = z₀ := by
      congr 2; rw [hφ', hks]
    have h1 : sepLinNotBttStep s (N, P) =
        (max (N + s.unpair.2 + 1)
          (finsetUpperBoundSep (PropFormula.vars (ofNat (PropFormula ℕ) hdom'.choose)) + 1),
          fun z ↦
            if z = (Finset.exists_mem_notMem_of_card_lt_card hIcard').choose then
              xor (!(eval P₀ (ofNat (PropFormula ℕ) hdom'.choose)))
                (((List.range (N + s.unpair.2 + 1)).erase
                  (Finset.exists_mem_notMem_of_card_lt_card hIcard').choose).foldr
                    (fun v acc ↦ xor (P₀ v) acc) false)
            else P₀ z) := by
      dsimp only [sepLinNotBttStep]
      rw [dite_eq_left hdom', dite_eq_left hcard']
    rw [h1]
    have hx_eq : N + s.unpair.2 = x := by simp [x, hks]
    refine Prod.ext ?_ (funext fun z ↦ ?_)
    · dsimp only
      rw [hφ', hx_eq]
    · dsimp only [L, P₀, target, P']
      have hc_eq : (Finset.exists_mem_notMem_of_card_lt_card hIcard').choose = z₀ := hhex_eq
      rw [hc_eq, hφ', hx_eq]
  have hAx : A x = target := by
    have hB_eq : ∀ v ∈ L, B v = P' v := by
      intro v hv
      rw [List.mem_range] at hv
      have hv_lt : v < 1 * (seq (s + 1)).1 := by
        rw [one_mul, hstep_eq, hstep_val]; dsimp only; omega
      rw [hlimB (s + 1) v hv_lt, hstep_eq, hstep_val]
    dsimp only [A]
    rw [foldr_xor_eq_of_eqOn hB_eq]
    exact foldr_xor_flip_unique hLnd hz₀_mem P₀ target
  have hev_eq : eval B (f x) = eval P₀ (f x) := by
    refine eval_eq_of_eqOn_vars fun v hv ↦ ?_
    have hv_lt : v < 1 * (seq (s + 1)).1 := by
      have h1 := lt_finsetUpperBoundSep hv
      rw [one_mul, hstep_eq, hstep_val]; dsimp only; omega
    rw [hlimB (s + 1) v hv_lt, hstep_eq, hstep_val]
    exact ite_eq_right (by rintro rfl; exact hz₀_not hv)
  have hcontr := hev x
  rw [hAx, hev_eq] at hcontr
  exact (Bool.not_eq_self (eval P₀ (f x))).1 hcontr

private def wttSepFun (q : ℕ × List ℕ) : Part ℕ :=
  if q.2.getD q.1 0 = 0 then Part.some 0
  else
    (Nat.rfindOpt fun k ↦
      Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code q.1.unpair.1) q.1).map fun m ↦
        bif eval (fun z ↦ decide (z ≤ q.1 ∧ q.2.getD z 0 ≠ 0))
          (ofNat (PropFormula ℕ) m) then 0 else 1

private lemma partrec_wttSepFun : Partrec wttSepFun := by
  have hcond : Computable fun q : ℕ × List ℕ ↦ decide (q.2.getD q.1 0 = 0) :=
    (Primrec.eq.comp ((Primrec.list_getD 0).comp Primrec.snd Primrec.fst)
      (Primrec.const 0)).decide.to_comp
  have hstep : Computable₂ fun (q : ℕ × List ℕ) (k : ℕ) ↦
      Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code q.1.unpair.1) q.1 :=
    .mk <| Nat.Partrec.Code.primrec_evaln.to_comp.comp <|
      (Computable.snd.pair ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp
        (Primrec.fst.to_comp.comp (Computable.unpair.comp
          (Computable.fst.comp Computable.fst))))).pair
        (Computable.fst.comp Computable.fst)
  have hrfind : Partrec fun q : ℕ × List ℕ ↦
      Nat.rfindOpt fun k ↦
        Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code q.1.unpair.1) q.1 :=
    Partrec.rfindOpt hstep
  have heval_m : Computable₂ fun (q : ℕ × List ℕ) (m : ℕ) ↦
      bif eval (fun z ↦ decide (z ≤ q.1 ∧ q.2.getD z 0 ≠ 0))
        (ofNat (PropFormula ℕ) m) then 0 else 1 := by
    let P : ((ℕ × List ℕ) × ℕ) × ℕ → Bool :=
      fun p ↦ decide (p.2 ≤ p.1.1.1) && !(decide (p.1.1.2.getD p.2 0 = 0))
    have hP : Primrec P :=
      Primrec.and.comp
        (Primrec.nat_le.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).decide
        (Primrec.not.comp (Primrec.eq.comp
          ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.const 0)).decide)
    have hS : Computable fun p : (ℕ × List ℕ) × ℕ ↦
        ((List.range (p.1.1 + 1)).filter
          (fun z ↦ decide (z ≤ p.1.1 ∧ p.1.2.getD z 0 ≠ 0))).toFinset := by
      have hrel : PrimrecRel fun (z : ℕ) (p : (ℕ × List ℕ) × ℕ) ↦ P (p, z) = true :=
        Primrec.eq.comp (hP.comp (Primrec.snd.pair Primrec.fst)) (Primrec.const true)
      refine (primrec_listToFinset.comp <|
        hrel.listFilter.comp (Primrec.list_range.comp
          (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))) Primrec.id).to_comp.of_eq fun p ↦ ?_
      simp [P]
    have hev : Computable fun p : (ℕ × List ℕ) × ℕ ↦
        eval (fun z ↦ decide (z ≤ p.1.1 ∧ p.1.2.getD z 0 ≠ 0))
          (ofNat (PropFormula ℕ) p.2) := by
      refine (primrec₂_propFormulaEvalFinset.to_comp.comp hS
        ((Primrec.ofNat (PropFormula ℕ)).to_comp.comp Computable.snd)).of_eq fun p ↦ ?_
      refine eval_eq_of_eqOn_vars fun v _ ↦ ?_
      by_cases hv : v < p.1.1 + 1
      · simp [hv]
      · have hle : ¬ (v ≤ p.1.1) := by omega
        simp [hv, hle]
    exact .mk <| ((Primrec.cond Primrec.id (Primrec.const 0)
      (Primrec.const 1)).to_comp.comp hev).of_eq fun p ↦ by
      cases eval (fun z ↦ decide (z ≤ p.1.1 ∧ p.1.2.getD z 0 ≠ 0))
        (ofNat (PropFormula ℕ) p.2) <;> rfl
  refine (Partrec.cond hcond (Computable.const 0).partrec (hrfind.map heval_m)).of_eq fun q ↦ ?_
  by_cases q.2.getD q.1 0 = 0 <;> simp [wttSepFun, *]

private noncomputable def sepWttStep (s : ℕ) (st : ℕ × (ℕ → Bool)) : ℕ × (ℕ → Bool) := by
  classical
  exact
    let N := st.1
    let P := st.2
    let x := Nat.pair s N
    let p := ofNat Nat.Partrec.Code s
    if hdom : ∃ m, p.eval x = Part.some m then
      let φ := ofNat (PropFormula ℕ) hdom.choose
      let M := max (x + 1) (finsetUpperBoundSep (PropFormula.vars φ) + 1)
      (M, fun z ↦ if z = x then true else if z < N then P z else false)
    else
      (x + 1, fun z ↦ if z < N then P z else false)

/-- Strict separation `(3)(f)`: `WTTSeqReducible` does not imply `TTSeqReducible`. -/
theorem exists_wttSeqReducible_and_not_ttSeqReducible :
    ∃ A B : ℕ → Bool, WTTSeqReducible A B ∧ ¬ TTSeqReducible A B := by
  classical
  have h_lt : ∀ s N P, N < (sepWttStep s (N, P)).1 := by
    intro s N P; dsimp only [sepWttStep]
    have hx : N ≤ Nat.pair s N := Nat.right_le_pair s N
    split_ifs <;> omega
  have h_agree : ∀ s N P, ∀ z < 1 * N, (sepWttStep s (N, P)).2 z = P z := by
    intro s N P z hz; rw [one_mul] at hz; dsimp only [sepWttStep]
    have hx : N ≤ Nat.pair s N := Nat.right_le_pair s N
    split_ifs <;> simp [hz, show z ≠ Nat.pair s N by omega]
  let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) sepWttStep
  let B : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
  have hlim := limitSeq_block_eq_of_lt_sep 1 (by decide) h_lt h_agree
  have hlimLe : ∀ s, s ≤ (seq s).1 := hlim.1
  have hlimB : ∀ s z, z < 1 * (seq s).1 → B z = (seq s).2 z := hlim.2.2
  have hB_true_iff : ∀ x, B x = true ↔
      ∃ m, (ofNat Nat.Partrec.Code x.unpair.1).eval x = Part.some m ∧
        x = Nat.pair x.unpair.1 (seq x.unpair.1).1 := by
    intro x
    let s := x.unpair.1
    let N := (seq s).1
    let P := (seq s).2
    constructor
    · intro hBx
      have hex_stage : ∃ t, x < (seq (t + 1)).1 :=
        ⟨x, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hlimLe (x + 1))⟩
      let t := Nat.find hex_stage
      have hx_lt : x < 1 * (seq (t + 1)).1 := by rw [one_mul]; exact Nat.find_spec hex_stage
      have hnot_lt : ¬ x < (seq t).1 := by
        cases ht : t with
        | zero => simp [seq]
        | succ t' =>
          have := Nat.find_min hex_stage (by omega : t' < t)
          simpa [ht] using this
      rw [hlimB (t + 1) x hx_lt] at hBx
      change (sepWttStep t (seq t)).2 x = true at hBx
      dsimp only [sepWttStep] at hBx
      by_cases hdom : ∃ m, (ofNat Nat.Partrec.Code t).eval (Nat.pair t (seq t).1) = Part.some m
      · rw [dite_eq_left hdom] at hBx; dsimp only at hBx
        by_cases hzx : x = Nat.pair t (seq t).1
        · have ht : t = x.unpair.1 := by simp [hzx]
          refine ⟨hdom.choose, ?_, by simp [hzx]⟩
          simpa [← hzx, ← ht] using hdom.choose_spec
        · rw [ite_eq_right hzx] at hBx
          by_cases hlt : x < (seq t).1
          · exact False.elim (hnot_lt hlt)
          · rw [ite_eq_right hlt] at hBx; cases hBx
      · rw [dite_eq_right hdom] at hBx; dsimp only at hBx
        by_cases hlt : x < (seq t).1
        · exact False.elim (hnot_lt hlt)
        · rw [ite_eq_right hlt] at hBx; cases hBx
    · rintro ⟨m, hm, hxs⟩
      have hstep_eq : seq (s + 1) = sepWttStep s (N, P) := rfl
      have hdom : ∃ m', (ofNat Nat.Partrec.Code s).eval (Nat.pair s N) = Part.some m' :=
        ⟨m, hxs ▸ hm⟩
      have hstep_val : sepWttStep s (N, P) =
          (max (Nat.pair s N + 1)
            (finsetUpperBoundSep (PropFormula.vars (ofNat (PropFormula ℕ) hdom.choose)) + 1),
            fun z ↦ if z = Nat.pair s N then true else if z < N then P z else false) := by
        dsimp only [sepWttStep]; rw [dite_eq_left hdom]
      have hx_lt : x < 1 * (seq (s + 1)).1 := by
        rw [one_mul, hstep_eq, hstep_val]; dsimp only [s, N]; omega
      rw [hlimB (s + 1) x hx_lt, hstep_eq, hstep_val]
      dsimp only
      rw [ite_eq_left hxs]
  let A : ℕ → Bool := fun x ↦
    if h : B x = true then
      !(eval (fun z ↦ decide (z ≤ x ∧ B z = true))
        (ofNat (PropFormula ℕ) ((hB_true_iff x).1 h).choose))
    else false
  obtain ⟨c₀, hc₀⟩ := exists_code_of_partrec_prefix (M := fun x : ℕ ↦ x + 1) (g := wttSepFun)
    Primrec.succ.to_comp partrec_wttSepFun
  refine ⟨A, B, ⟨c₀, fun x ↦ x + 1, Primrec.succ.to_comp, fun x ↦ ?_⟩, ?_⟩
  · have hhalt := hc₀ (fun z ↦ bif B z then 1 else 0) x
    have hseqB : ((fun z ↦ bif B z then 1 else 0 : ℕ → ℕ) : ℕ →. ℕ) = seqOracle B := by
      funext z; rw [seqOracle_apply]; cases h : B z <;> simp [h]
    rw [hseqB] at hhalt
    have hwtt : wttSepFun (x, (List.range (x + 1)).map (fun z ↦ bif B z then 1 else 0)) =
        Part.some (bif A x then 1 else 0) := by
      dsimp only [wttSepFun]
      have hgetx : ((List.range (x + 1)).map (fun z ↦ bif B z then 1 else 0)).getD x 0 =
          bif B x then 1 else 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hgetx]
      by_cases hBx : B x = true
      · have hne0 : (bif B x then 1 else 0) ≠ 0 := by simp [hBx]
        rw [ite_eq_right (fun h ↦ False.elim (hne0 h))]
        obtain ⟨m, hm, _⟩ := (hB_true_iff x).1 hBx
        have hrfind : Nat.rfindOpt (fun k ↦
            Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code x.unpair.1) x) = Part.some m := by
          rw [← Nat.Partrec.Code.eval_eq_rfindOpt, hm]
        rw [hrfind, Part.map_some]
        have hm_eq : ((hB_true_iff x).1 hBx).choose = m :=
          Part.some_inj.1 (((hB_true_iff x).1 hBx).choose_spec.1.symm.trans hm)
        have hAx : A x = !(eval (fun z ↦ decide (z ≤ x ∧ B z = true))
            (ofNat (PropFormula ℕ) m)) := by
          dsimp only [A]; rw [dite_eq_left hBx, hm_eq]
        have hev_eq : eval (fun z ↦ decide (z ≤ x ∧
            ((List.range (x + 1)).map (fun z ↦ bif B z then 1 else 0)).getD z 0 ≠ 0))
            (ofNat (PropFormula ℕ) m) =
            eval (fun z ↦ decide (z ≤ x ∧ B z = true)) (ofNat (PropFormula ℕ) m) := by
          refine eval_eq_of_eqOn_vars fun z _ ↦ ?_
          by_cases hzx : z ≤ x
          · have hzx1 : z < x + 1 := by omega
            simp [List.getD_eq_getElem?_getD, hzx, hzx1]
          · simp [hzx]
        rw [hev_eq, hAx]
        cases eval (fun z ↦ decide (z ≤ x ∧ B z = true)) (ofNat (PropFormula ℕ) m) <;> rfl
      · have hBx0 : B x = false := Bool.eq_false_iff.2 hBx
        have hAx : A x = false := by
          dsimp only [A]; rw [dite_eq_right hBx]
        simp [hBx0, hAx]
    rw [hwtt, Part.map_some] at hhalt
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [← map_output_evalHalt, hhalt]; rfl
    · rw [evalUse_def, hhalt] at hu
      simp only [Part.map_some, Part.mem_some_iff] at hu
      dsimp only; omega
  · rintro ⟨f, hf, -, hev⟩
    obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1
      (Partrec.nat_iff.1 (Computable.encode.comp hf).partrec)
    let s := encode p
    let N := (seq s).1
    let P := (seq s).2
    let x := Nat.pair s N
    have hps : ofNat Nat.Partrec.Code x.unpair.1 = p := by
      rw [Nat.unpair_pair, ofNat_encode]
    have hxs : x = Nat.pair x.unpair.1 (seq x.unpair.1).1 := by
      simp [x, s, N]
    have hm : (ofNat Nat.Partrec.Code x.unpair.1).eval x = Part.some (encode (f x)) := by
      simpa [hps] using congrFun hp x
    have hBx : B x = true := (hB_true_iff x).2 ⟨encode (f x), hm, hxs⟩
    have hm_eq : ((hB_true_iff x).1 hBx).choose = encode (f x) :=
      Part.some_inj.1 (((hB_true_iff x).1 hBx).choose_spec.1.symm.trans hm)
    have hAx : A x = !(eval (fun z ↦ decide (z ≤ x ∧ B z = true)) (f x)) := by
      dsimp only [A]; rw [dite_eq_left hBx, hm_eq, ofNat_encode]
    have hstep_eq : seq (s + 1) = sepWttStep s (N, P) := rfl
    have hdom : ∃ m', (ofNat Nat.Partrec.Code s).eval x = Part.some m' :=
      ⟨encode (f x), by rw [show s = x.unpair.1 by simp [x]]; exact hm⟩
    have hφ_eq : ofNat (PropFormula ℕ) hdom.choose = f x := by
      have hm' : (ofNat Nat.Partrec.Code s).eval x = Part.some (encode (f x)) := by
        rw [show s = x.unpair.1 by simp [x]]; exact hm
      have h1 : hdom.choose = encode (f x) := Part.some_inj.1 (hdom.choose_spec.symm.trans hm')
      rw [h1, ofNat_encode]
    have hstep_val : sepWttStep s (N, P) =
        (max (x + 1) (finsetUpperBoundSep (PropFormula.vars (f x)) + 1),
          fun w ↦ if w = x then true else if w < N then P w else false) := by
      dsimp only [sepWttStep]; rw [dite_eq_left hdom, hφ_eq]
    have hev_eq : eval (fun z ↦ decide (z ≤ x ∧ B z = true)) (f x) = eval B (f x) := by
      refine eval_eq_of_eqOn_vars fun z hz ↦ ?_
      by_cases hzx : z ≤ x
      · simp [hzx]
      · have hz_lt : z < 1 * (seq (s + 1)).1 := by
          have h1 := lt_finsetUpperBoundSep hz
          rw [one_mul, hstep_eq, hstep_val]; dsimp only
          have h2 : finsetUpperBoundSep (PropFormula.vars (f x)) + 1 ≤
              max (x + 1) (finsetUpperBoundSep (PropFormula.vars (f x)) + 1) := le_max_right _ _
          omega
        have hBz : B z = false := by
          rw [hlimB (s + 1) z hz_lt, hstep_eq, hstep_val]
          have hnx : z ≠ x := by omega
          have hnN : ¬ z < N := by have := Nat.right_le_pair s N; dsimp only [x] at hzx; omega
          simp [hnx, hnN]
        simp [hzx, hBz]
    have hcontr := hev x
    rw [hAx, hev_eq] at hcontr
    exact (Bool.not_eq_self (eval B (f x))).1 hcontr

private noncomputable def sepTuringStep (s : ℕ) (st : ℕ × (ℕ → Bool)) : ℕ × (ℕ → Bool) := by
  classical
  exact
    let N := st.1
    let P := st.2
    let c_s : Code := ofNat Code s.unpair.1
    let b_s : Nat.Partrec.Code := ofNat Nat.Partrec.Code s.unpair.2
    if hdom : ∃ u, b_s.eval s = Part.some u then
      let u := hdom.choose
      let t_hit := N + u + 1
      let t_bit := N + u + 2
      let P₀ : ℕ → Bool := fun z ↦
        if z = Nat.pair s t_hit then true else if z < N then P z else false
      let N' := Nat.pair s t_bit + 1
      if hy : ∃ y, Code.eval (seqOracle P₀) c_s s = Part.some y ∧
          ∀ v ∈ evalUse (seqOracle P₀) c_s s, v ≤ u then
        (N', fun z ↦ if z = Nat.pair s t_bit then decide (hy.choose = 0) else P₀ z)
      else
        (N', P₀)
    else
      let N' := Nat.pair s (N + 1) + 1
      (N', fun z ↦ if z = Nat.pair s N then true else if z < N then P z else false)

/-- Strict separation `(3)(g)`: `TuringSeqReducible` does not imply `WTTSeqReducible`. -/
theorem exists_turingSeqReducible_and_not_wttSeqReducible :
    ∃ A B : ℕ → Bool, TuringSeqReducible A B ∧ ¬ WTTSeqReducible A B := by
  classical
  have h_lt : ∀ s N P, N < (sepTuringStep s (N, P)).1 := by
    intro s N P; dsimp only [sepTuringStep]
    split_ifs with hdom
    · have := Nat.right_le_pair s (N + hdom.choose + 2); omega
    · have := Nat.right_le_pair s (N + hdom.choose + 2); omega
    · have := Nat.right_le_pair s (N + 1); omega
  have h_agree : ∀ s N P, ∀ z < 1 * N, (sepTuringStep s (N, P)).2 z = P z := by
    intro s N P z hz; rw [one_mul] at hz; dsimp only [sepTuringStep]
    split_ifs with hdom hy
    · have h1 := Nat.right_le_pair s (N + hdom.choose + 2)
      have h2 := Nat.right_le_pair s (N + hdom.choose + 1)
      simp [hz, show z ≠ Nat.pair s (N + hdom.choose + 2) by omega,
        show z ≠ Nat.pair s (N + hdom.choose + 1) by omega]
    · have h2 := Nat.right_le_pair s (N + hdom.choose + 1)
      simp [hz, show z ≠ Nat.pair s (N + hdom.choose + 1) by omega]
    · have h1 := Nat.right_le_pair s N
      simp [hz, show z ≠ Nat.pair s N by omega]
  let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) sepTuringStep
  let B : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
  have hlimB : ∀ s z, z < 1 * (seq s).1 → B z = (seq s).2 z :=
    (limitSeq_block_eq_of_lt_sep 1 (by decide) h_lt h_agree).2.2
  have hex : ∀ x, ∃ t, B (Nat.pair x t) = true := by
    intro x
    let N := (seq x).1
    let P := (seq x).2
    have hstep_eq : seq (x + 1) = sepTuringStep x (N, P) := rfl
    dsimp only [sepTuringStep] at hstep_eq
    split_ifs at hstep_eq with hdom hy
    · refine ⟨N + hdom.choose + 1, ?_⟩
      have hmono := Nat.pair_lt_pair_right x (by omega : N + hdom.choose + 1 < N + hdom.choose + 2)
      rw [hlimB (x + 1) _ (by rw [one_mul, hstep_eq]; omega), hstep_eq]
      simp [hmono.ne]
    · refine ⟨N + hdom.choose + 1, ?_⟩
      have hmono := Nat.pair_lt_pair_right x (by omega : N + hdom.choose + 1 < N + hdom.choose + 2)
      rw [hlimB (x + 1) _ (by rw [one_mul, hstep_eq]; omega), hstep_eq]
      simp
    · refine ⟨N, ?_⟩
      have hmono := Nat.pair_lt_pair_right x (by omega : N < N + 1)
      rw [hlimB (x + 1) _ (by rw [one_mul, hstep_eq]; omega), hstep_eq]
      simp
  let A : ℕ → Bool := fun x ↦ B (Nat.pair x (Nat.find (hex x) + 1))
  refine ⟨A, B, ?_, ?_⟩
  · have hflip_comp : Computable fun b : ℕ ↦ if b = 0 then (1 : ℕ) else 0 :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
        (Primrec.const 1) (Primrec.const 0)).to_comp
    obtain ⟨pflip, hpflip⟩ := Nat.Partrec.Code.exists_code.1
      (Partrec.nat_iff.1 hflip_comp.partrec)
    let cflip : Code := ofPartrecCodeSep pflip
    have hcflip : ∀ (O : ℕ →. ℕ) b, Code.eval O cflip b = Part.some (if b = 0 then 1 else 0) :=
      fun O b ↦ by rw [eval_ofPartrecCodeSep]; simpa using congrFun hpflip b
    let idCode : Code := ofPartrecCodeSep .id
    have hid : ∀ (O : ℕ →. ℕ) n, Code.eval O idCode n = Part.some n :=
      fun O n ↦ by rw [eval_ofPartrecCodeSep]; simp
    let cf : Code := .comp cflip .oracle
    let cfind : Code := .comp (.rfind' cf) (.pair idCode .zero)
    let cT : Code := .comp .oracle (.pair idCode (.comp .succ cfind))
    refine Code.turingReducible_iff_exists_code.2 ⟨cT, funext fun x ↦ ?_⟩
    have part_some_bind : ∀ (a : ℕ) (f : ℕ →. ℕ),
        (Part.some a >>= f) = f a := fun a f ↦ Part.bind_some a f
    have part_map_some : ∀ {α β : Type} (f : α → β) (a : α),
        (f <$> Part.some a) = Part.some (f a) := fun f a ↦ Part.map_some f a
    have hcf : ∀ t, Code.eval (seqOracle B) cf (Nat.pair x t) =
        Part.some (if (if B (Nat.pair x t) = true then 1 else 0) = 0 then 1 else 0) :=
      fun t ↦ by
        dsimp only [cf]
        rw [Code.eval_comp, Code.eval_oracle, seqOracle_apply, part_some_bind, hcflip]
        cases B (Nat.pair x t) <;> rfl
    have hcfind : Code.eval (seqOracle B) cfind x = Part.some (Nat.find (hex x)) := by
      have hrfind : Nat.rfind (fun n ↦ (fun m ↦ decide (m = 0)) <$>
          Code.eval (seqOracle B) cf (Nat.pair x (n + 0))) = Part.some (Nat.find (hex x)) := by
        refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk ↦ ?_⟩)
        · rw [hcf, part_map_some, Part.mem_some_iff]
          have hspec := Nat.find_spec (hex x)
          simp [hspec]
        · have hnot : B (Nat.pair x k) = false :=
            Bool.eq_false_iff.2 (Nat.find_min (hex x) hk)
          rw [show k + 0 = k from rfl, hcf, part_map_some, Part.mem_some_iff]
          simp [hnot]
      have hpair0 : Code.eval (seqOracle B) (.pair idCode .zero) x = Part.some (Nat.pair x 0) := by
        rw [Part.eq_some_iff, Code.mem_eval_pair]
        exact ⟨x, hid _ x ▸ Part.mem_some _, 0, Code.eval_zero x ▸ Part.mem_some _, rfl⟩
      dsimp only [cfind]
      rw [Code.eval_comp, hpair0, part_some_bind, Code.eval_rfind', hrfind, Part.map_some]
      rfl
    have hpairT : Code.eval (seqOracle B) (.pair idCode (.comp .succ cfind)) x =
        Part.some (Nat.pair x (Nat.find (hex x) + 1)) := by
      rw [Part.eq_some_iff, Code.mem_eval_pair]
      refine ⟨x, hid _ x ▸ Part.mem_some _, Nat.find (hex x) + 1, ?_, rfl⟩
      rw [Code.eval_comp, hcfind, part_some_bind, Code.eval_succ]
      exact Part.mem_some _
    dsimp only [cT]
    rw [Code.eval_comp, hpairT, part_some_bind, Code.eval_oracle, seqOracle_apply]
    dsimp only [A]
    cases h : B (Nat.pair x (Nat.find (hex x) + 1)) <;> simp [h]
  · rintro ⟨c, b, hb, hc⟩
    obtain ⟨pb, hpb⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hb.partrec)
    let s := Nat.pair (encode c) (encode pb)
    let N := (seq s).1
    let P := (seq s).2
    have hcs : ofNat Code s.unpair.1 = c := by rw [Nat.unpair_pair, ofNat_encode]
    have hpbs : ofNat Nat.Partrec.Code s.unpair.2 = pb := by
      rw [Nat.unpair_pair, ofNat_encode]
    have hdom : ∃ u, (ofNat Nat.Partrec.Code s.unpair.2).eval s = Part.some u :=
      ⟨b s, by simpa [hpbs] using congrFun hpb s⟩
    have hu_eq : hdom.choose = b s := by
      have hm : (ofNat Nat.Partrec.Code s.unpair.2).eval s = Part.some (b s) := by
        simpa [hpbs] using congrFun hpb s
      exact Part.some_inj.1 (hdom.choose_spec.symm.trans hm)
    let P₀ : ℕ → Bool := fun z ↦
      if z = Nat.pair s (N + hdom.choose + 1) then true else if z < N then P z else false
    have hstep_eq : seq (s + 1) = sepTuringStep s (N, P) := rfl
    have hB_agree_P₀ : ∀ z < Nat.pair s (N + hdom.choose + 2), B z = P₀ z := by
      intro z hz
      have hlt : z < 1 * (seq (s + 1)).1 := by
        rw [one_mul, hstep_eq]; dsimp only [sepTuringStep]
        rw [dite_eq_left hdom]
        split_ifs <;> dsimp only <;> omega
      rw [hlimB (s + 1) z hlt, hstep_eq]
      dsimp only [sepTuringStep]
      rw [dite_eq_left hdom]
      split_ifs with hy
      · exact ite_eq_right (fun h ↦ False.elim (by omega))
      · rfl
    have hcs_eval : (bif A s then 1 else 0) ∈ Code.eval (seqOracle B) c s := by
      rw [(hc s).1]; exact Part.mem_some _
    have hcs_use : ∀ v ∈ evalUse (seqOracle B) c s, v ≤ b s := (hc s).2
    obtain ⟨k, d, hk, _⟩ :=
      (Code.mem_eval_iff_exists_evaln (O := seqOracle B) (σ := partAnswers (seqOracle B))
        (fun _ _ ↦ partAnswers_eq_some_iff)).1 hcs_eval
    have hduse_mem : d.use ∈ evalUse (seqOracle B) c s :=
      use_mem_evalUse (mem_evalHalt_iff.2 ⟨k, hk⟩)
    have hduse_le : d.use ≤ Nat.pair s (N + hdom.choose + 2) := by
      have h1 : d.use ≤ b s := hcs_use d.use hduse_mem
      have h2 := Nat.right_le_pair s (N + hdom.choose + 2)
      omega
    have heqOn : Set.EqOn (partAnswers (seqOracle B)) (partAnswers (seqOracle P₀))
        (Set.Iio d.use) := by
      intro z hz
      have hlt : z < Nat.pair s (N + hdom.choose + 2) := (Set.mem_Iio.1 hz).trans_le hduse_le
      ext y
      simp only [partAnswers_eq_some_iff, seqOracle_apply, hB_agree_P₀ z hlt]
    have hkP₀ : Code.evaln (partAnswers (seqOracle P₀)) k c s = some d :=
      Code.evaln_eq_some_of_eqOn hk heqOn
    have hhaltP₀ : evalHalt (seqOracle P₀) c s = Part.some d :=
      Part.eq_some_iff.2 (mem_evalHalt_iff.2 ⟨k, hkP₀⟩)
    have hy : ∃ y, Code.eval (seqOracle P₀) (ofNat Code s.unpair.1) s = Part.some y ∧
        ∀ v ∈ evalUse (seqOracle P₀) (ofNat Code s.unpair.1) s, v ≤ hdom.choose := by
      refine ⟨d.output, ?_, fun v hv ↦ ?_⟩
      · rw [hcs, ← map_output_evalHalt, hhaltP₀, Part.map_some]
      · rw [hcs, evalUse_def, hhaltP₀, Part.map_some, Part.mem_some_iff] at hv
        subst hv; rw [hu_eq]; exact hcs_use d.use hduse_mem
    have hy_eq : hy.choose = d.output := by
      have h1 : Code.eval (seqOracle P₀) (ofNat Code s.unpair.1) s = Part.some d.output := by
        rw [hcs, ← map_output_evalHalt, hhaltP₀, Part.map_some]
      exact Part.some_inj.1 (hy.choose_spec.1.symm.trans h1)
    have hstep_val : sepTuringStep s (N, P) =
        (Nat.pair s (N + hdom.choose + 2) + 1, fun z ↦
          if z = Nat.pair s (N + hdom.choose + 2) then decide (hy.choose = 0) else P₀ z) := by
      dsimp only [sepTuringStep]
      rw [dite_eq_left hdom]
      exact dite_eq_left hy
    have hseq_unpair : ∀ r z, (seq r).2 z = true → z.unpair.1 < r := by
      intro r; induction r with
      | zero => intro z hz; cases hz
      | succ r ih =>
        intro z hz
        change (sepTuringStep r (seq r)).2 z = true at hz
        dsimp only [sepTuringStep] at hz
        split_ifs at hz with hdom hy
        · dsimp only at hz
          split_ifs at hz with h1 h2
          · subst h1; simp
          · subst h2; simp
          · exact Nat.lt_succ_of_lt (ih z hz)
        · dsimp only at hz
          split_ifs at hz with h2
          · subst h2; simp
          · exact Nat.lt_succ_of_lt (ih z hz)
        · dsimp only at hz
          split_ifs at hz with h1
          · subst h1; simp
          · exact Nat.lt_succ_of_lt (ih z hz)
    have ht_eq : Nat.find (hex s) = N + hdom.choose + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun m hm ↦ ?_⟩
      · have hlt : Nat.pair s (N + hdom.choose + 1) < 1 * (seq (s + 1)).1 := by
          rw [one_mul, hstep_eq, hstep_val]; dsimp only
          have := Nat.pair_lt_pair_right s (by omega : N + hdom.choose + 1 < N + hdom.choose + 2)
          omega
        rw [hlimB (s + 1) _ hlt, hstep_eq, hstep_val]
        have hne : Nat.pair s (N + hdom.choose + 1) ≠ Nat.pair s (N + hdom.choose + 2) :=
          fun h ↦ by have := (Nat.pair_eq_pair.1 h).2; omega
        simp [hne, P₀]
      · have hlt : Nat.pair s m < 1 * (seq (s + 1)).1 := by
          rw [one_mul, hstep_eq, hstep_val]; dsimp only
          have h1 : Nat.pair s m < Nat.pair s (N + hdom.choose + 1) := Nat.pair_lt_pair_right s hm
          have h2 : Nat.pair s (N + hdom.choose + 1) < Nat.pair s (N + hdom.choose + 2) :=
            Nat.pair_lt_pair_right s (by omega : N + hdom.choose + 1 < N + hdom.choose + 2)
          omega
        rw [hlimB (s + 1) _ hlt, hstep_eq, hstep_val]
        have hne1 : Nat.pair s m ≠ Nat.pair s (N + hdom.choose + 2) :=
          fun h ↦ by have := (Nat.pair_eq_pair.1 h).2; omega
        have hne2 : Nat.pair s m ≠ Nat.pair s (N + hdom.choose + 1) :=
          fun h ↦ by have := (Nat.pair_eq_pair.1 h).2; omega
        simp only [hne1, ↓reduceIte, P₀, hne2]
        split_ifs with hltN
        · intro hP
          have hlt_s := hseq_unpair s (Nat.pair s m) hP
          rw [Nat.unpair_pair] at hlt_s; omega
        · simp
    have hAs : A s = decide (hy.choose = 0) := by
      dsimp only [A]
      rw [ht_eq]
      have hlt : Nat.pair s (N + hdom.choose + 1 + 1) < 1 * (seq (s + 1)).1 := by
        rw [one_mul, hstep_eq, hstep_val]; dsimp only
        have : N + hdom.choose + 1 + 1 = N + hdom.choose + 2 := by omega
        rw [this]; omega
      rw [hlimB (s + 1) _ hlt, hstep_eq, hstep_val]
      have : N + hdom.choose + 1 + 1 = N + hdom.choose + 2 := by omega
      simp [this]
    have hcontr : d.output = (bif A s then 1 else 0) := by
      have h1 : d.output ∈ Code.eval (seqOracle B) c s :=
        Code.evaln_sound hk fun z _ y hy ↦ partAnswers_eq_some_iff.1 hy
      rw [(hc s).1, Part.mem_some_iff] at h1
      exact h1
    rw [hAs, ← hy_eq] at hcontr
    by_cases h0 : hy.choose = 0 <;> simp [h0] at hcontr

end DegtevSeparations

end PaperLib.Computability
