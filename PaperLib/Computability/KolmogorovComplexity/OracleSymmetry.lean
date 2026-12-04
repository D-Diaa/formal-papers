module

public import PaperLib.Computability.KolmogorovComplexity.OraclePrefixBounds

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Relativized Kraft–Chaitin Theorem and Prefix Symmetry of Information

This module proves the uniform relativized Kraft–Chaitin theorem via an online filtered dyadic
block allocator, develops uniform conditional auxiliary-input change inequalities for relativized
prefix-free Kolmogorov complexity $K^A(x \mid y)$, and establishes exact relativized prefix
Symmetry of Information (both the $O(1)$ form conditioned on $\langle u, 0^{K^A(u)} \rangle$ and
the $O(\log K^A(u))$ two-sided chain rule) with constants independent of the oracle `A : Set ℕ`.

## Main declarations

- `Computability.exists_oraclePrefixComplexityCond_le_of_primrec_kraft_local`,
  `Computability.exists_oraclePrefixComplexityCond_le_of_primrec_kraft`: uniform relativized
  Kraft–Chaitin complexity bounds (per-`(A, y)` filtered form and global Kraft-sum form).
- `Computability.oraclePrefixComplexityCond_comp_aux_le`,
  `Computability.oraclePrefixComplexityCond_le_of_pair_aux`,
  `Computability.oraclePrefixComplexityCond_le_add_cond`,
  `Computability.oraclePrefixComplexityCond_le_cond_pair_nat`: uniform conditional auxiliary-input
  change and logarithmic drop bounds.
- `Computability.oraclePairWeight`, `Computability.tsum_oraclePairWeight_le_one`,
  `Computability.two_inv_pow_le_oraclePairWeight`,
  `Computability.two_inv_pow_oraclePrefixComplexityPair_le_oraclePairWeight`,
  `Computability.exists_oraclePairWeight_le_two_inv_pow`: relativized pair-program halting weight
  and its Kraft–Chaitin upper bound $P^A(u) \le 2^{-(K^A(u) - c_1)}$.
- `Computability.add_cond_pair_nat_le_oraclePrefixComplexityPair`,
  `Computability.add_le_oraclePrefixComplexityPair_add_log2`,
  `Computability.abs_oraclePrefixComplexityPair_sub_add_le_log2`: exact relativized prefix
  Symmetry of Information and two-sided logarithmic chain rule.
-/

public section

namespace Computability

open Encodable Denumerable InformationTheory
open scoped ENNReal

section RelativizedKraftChaitin

private def cumBound (bound : List Bool → ℕ → ℕ) (y : List Bool) (s : ℕ) : ℕ :=
  ((List.range s).map (bound y)).foldr max 0

private lemma cumBound_zero (bound : List Bool → ℕ → ℕ) (y : List Bool) :
    cumBound bound y 0 = 0 := rfl

private lemma cumBound_succ (bound : List Bool → ℕ → ℕ) (y : List Bool) (s : ℕ) :
    cumBound bound y (s + 1) = max (cumBound bound y s) (bound y s) := by
  have hfold : ∀ (l : List ℕ) (a : ℕ), (l ++ [a]).foldr max 0 = max (l.foldr max 0) a := by
    intro l a
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, max_assoc]
  simp [cumBound, List.range_succ, hfold]

private lemma primrec₂_cumBound {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound) :
    Primrec₂ (cumBound bound) := by
  have hlist : Primrec (fun p : List Bool × ℕ ↦ (List.range p.2).map (bound p.1)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (hbound.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.list_foldr hlist (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma take_range_map_of_le (g : ℕ → ℕ) {k m : ℕ} (hkm : k ≤ m) :
    ((List.range m).map g).take k = (List.range k).map g := by
  rw [← List.map_take, List.take_range, min_eq_left hkm]

private def filteredReqsStep (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (L : List ℕ) (y : List Bool)
    (acc : List (ℕ × List Bool)) (t : ℕ) : List (ℕ × List Bool) :=
  match req (L.take (bound y t)) y t with
  | none => acc
  | some dx => if (kcAllocList ((acc ++ [dx]).map Prod.fst)).isSome then acc ++ [dx] else acc

private def filteredReqs (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (L : List ℕ) (y : List Bool) (s : ℕ) : List (ℕ × List Bool) :=
  (List.range s).foldl (filteredReqsStep req bound L y) []

private lemma filteredReqs_zero (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (L : List ℕ) (y : List Bool) :
    filteredReqs req bound L y 0 = [] := rfl

private lemma filteredReqs_succ (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (L : List ℕ) (y : List Bool) (s : ℕ) :
    filteredReqs req bound L y (s + 1) =
      filteredReqsStep req bound L y (filteredReqs req bound L y s) s := by
  simp [filteredReqs, List.range_succ]

private lemma primrec_filteredReqs
    {req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool)}
    (hreq : Primrec (fun q : List ℕ × List Bool × ℕ ↦ req q.1 q.2.1 q.2.2))
    {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound) :
    Primrec (fun q : List ℕ × List Bool × ℕ ↦ filteredReqs req bound q.1 q.2.1 q.2.2) := by
  have hstep : Primrec (fun p : (List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ) ↦
      filteredReqsStep req bound p.1.1 p.1.2.1 p.2.1 p.2.2) := by
    have hL : Primrec (fun p : (List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ) ↦ p.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hy : Primrec (fun p : (List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ) ↦
        p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun p : (List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ) ↦ p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have ht : Primrec (fun p : (List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ) ↦ p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hreq' := hreq.comp ((Primrec.list_take.comp (hbound.comp hy ht) hL).pair (hy.pair ht))
    have happ : Primrec (fun r : ((List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ)) ×
        (ℕ × List Bool) ↦ r.1.2.1 ++ [r.2]) :=
      Primrec.list_append.comp (hacc.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    have hcond : PrimrecPred (fun r : ((List ℕ × List Bool × ℕ) × (List (ℕ × List Bool) × ℕ)) ×
        (ℕ × List Bool) ↦ (kcAllocList ((r.1.2.1 ++ [r.2]).map Prod.fst)).isSome = true) :=
      Primrec.eq.comp (Primrec.option_isSome.comp
        (primrec_kcAllocList.comp (Primrec.list_map happ (Primrec.fst.comp Primrec.snd).to₂)))
        (Primrec.const true)
    exact (Primrec.option_casesOn hreq' hacc
      (Primrec.ite hcond happ (hacc.comp Primrec.fst)).to₂).of_eq fun p ↦ by
      simp only [filteredReqsStep]
      cases req (p.1.1.take (bound p.1.2.1 p.2.2)) p.1.2.1 p.2.2 <;> rfl
  exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const []) hstep.to₂

private noncomputable def oracleFilteredReqs
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) : ℕ → List (ℕ × List Bool)
  | 0 => []
  | s + 1 =>
    let acc := oracleFilteredReqs req bound A y s
    match req ((List.range (bound y s)).map (A.indicator 1)) y s with
    | none => acc
    | some dx => if (kcAllocList ((acc ++ [dx]).map Prod.fst)).isSome then acc ++ [dx] else acc

private lemma filteredReqs_range_map_of_le
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) {s m : ℕ}
    (hsm : cumBound bound y s ≤ m) :
    filteredReqs req bound ((List.range m).map (A.indicator 1)) y s =
      oracleFilteredReqs req bound A y s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [cumBound_succ] at hsm
    rw [filteredReqs_succ, filteredReqsStep, ih ((le_max_left _ _).trans hsm),
      take_range_map_of_le (A.indicator 1) ((le_max_right _ _).trans hsm)]
    rfl

private lemma isSome_kcAllocList_oracleFilteredReqs
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) (s : ℕ) :
    (kcAllocList ((oracleFilteredReqs req bound A y s).map Prod.fst)).isSome = true := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [oracleFilteredReqs]
    cases req ((List.range (bound y s)).map (A.indicator 1)) y s with
    | none => exact ih
    | some dx => dsimp only; split_ifs with h <;> assumption

private lemma oracleFilteredReqs_prefix
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    oracleFilteredReqs req bound A y s₁ <+: oracleFilteredReqs req bound A y s₂ := by
  induction s₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ s _ ih =>
    refine ih.trans ?_
    simp only [oracleFilteredReqs]
    cases req ((List.range (bound y s)).map (A.indicator 1)) y s with
    | none => exact List.prefix_rfl
    | some dx => dsimp only; split_ifs <;> [exact List.prefix_append _ _; exact List.prefix_rfl]

private def kcOracleStage
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (L : List ℕ) (p y : List Bool) (s : ℕ) : Option (List Bool) :=
  let reqs := filteredReqs req bound L y s.unpair.1
  let alloc := ((kcAllocList (reqs.map Prod.fst)).getD ([], [])).1
  match reqs[s.unpair.2]?, alloc[s.unpair.2]? with
  | some dx, some q => if q = p then some dx.2 else none
  | _, _ => none

private def kcOracleBound (bound : List Bool → ℕ → ℕ) (py : List Bool × List Bool) (s : ℕ) : ℕ :=
  cumBound bound py.2 s.unpair.1

private lemma primrec_kcOracleStage
    {req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool)}
    (hreq : Primrec (fun q : List ℕ × List Bool × ℕ ↦ req q.1 q.2.1 q.2.2))
    {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound) :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      kcOracleStage req bound q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hreqs : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      filteredReqs req bound q.1 q.2.1.2 q.2.2.unpair.1) :=
    (primrec_filteredReqs hreq hbound).comp <|
      Primrec.fst.pair <| (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  have halloc := Primrec.fst.comp <| Primrec.option_getD.comp
    (primrec_kcAllocList.comp (Primrec.list_map hreqs (Primrec.fst.comp Primrec.snd).to₂))
    (Primrec.const ([], []))
  have hidx : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hgetR := Primrec.list_getElem?.comp hreqs hidx
  have hgetA := Primrec.list_getElem?.comp halloc hidx
  have hinner : Primrec₂ (fun (a : (List ℕ × (List Bool × List Bool) × ℕ) × (ℕ × List Bool))
      (q : List Bool) ↦ if q = a.1.2.1.1 then some a.2.2 else none) :=
    Primrec.ite
      (Primrec.eq.comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  exact (Primrec.option_bind hgetR
    (Primrec.option_bind (hgetA.comp Primrec.fst) hinner).to₂).of_eq fun a ↦ by
      simp only [kcOracleStage]
      cases (filteredReqs req bound a.1 a.2.1.2 a.2.2.unpair.1)[a.2.2.unpair.2]? with
      | none => rfl
      | some dx =>
        dsimp only [Option.bind_some]
        cases (((kcAllocList
          ((filteredReqs req bound a.1 a.2.1.2 a.2.2.unpair.1).map Prod.fst)).getD
            ([], [])).1)[a.2.2.unpair.2]? <;> rfl

private lemma primrec₂_kcOracleBound {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound) :
    Primrec₂ (kcOracleBound bound) :=
  ((primrec₂_cumBound hbound).comp (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to₂

private noncomputable def oracleAllocList
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) (s : ℕ) : List (List Bool) :=
  ((kcAllocList ((oracleFilteredReqs req bound A y s).map Prod.fst)).getD ([], [])).1

private lemma oracleAllocList_spec
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) (s : ℕ) :
    ∃ free : List (List Bool),
      kcAllocList ((oracleFilteredReqs req bound A y s).map Prod.fst) =
        some (oracleAllocList req bound A y s, free) := by
  rcases Option.isSome_iff_exists.mp (isSome_kcAllocList_oracleFilteredReqs req bound A y s) with
    ⟨⟨alloc, free⟩, h⟩
  exact ⟨free, by simp [oracleAllocList, h]⟩

private lemma kcOracleStage_at
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (p y x : List Bool) {s T : ℕ}
    (hs : x ∈ kcOracleStage req bound
      ((List.range (kcOracleBound bound (p, y) s)).map (A.indicator 1)) p y s)
    (hle : s.unpair.1 ≤ T) :
    ∃ hi : s.unpair.2 < (oracleFilteredReqs req bound A y T).length,
      ∃ ha : s.unpair.2 < (oracleAllocList req bound A y T).length,
        ((oracleFilteredReqs req bound A y T)[s.unpair.2]'hi).2 = x ∧
          (oracleAllocList req bound A y T)[s.unpair.2]'ha = p := by
  rw [Option.mem_def] at hs
  simp only [kcOracleStage, kcOracleBound,
    filteredReqs_range_map_of_le req bound A y le_rfl] at hs
  change (match (oracleFilteredReqs req bound A y s.unpair.1)[s.unpair.2]?,
      (oracleAllocList req bound A y s.unpair.1)[s.unpair.2]? with
    | some dx, some q => if q = p then some dx.2 else none
    | _, _ => none) = some x at hs
  cases hR : (oracleFilteredReqs req bound A y s.unpair.1)[s.unpair.2]? with
  | none => simp [hR] at hs
  | some dx =>
    cases hA : (oracleAllocList req bound A y s.unpair.1)[s.unpair.2]? with
    | none => simp [hR, hA] at hs
    | some q =>
      simp only [hR, hA] at hs
      split_ifs at hs with hqp; subst hqp
      have hx : dx.2 = x := Option.some.inj hs
      rcases List.getElem?_eq_some_iff.mp hR with ⟨hi₀, hgetR₀⟩
      rcases List.getElem?_eq_some_iff.mp hA with ⟨ha₀, hgetA₀⟩
      rcases oracleFilteredReqs_prefix req bound A y hle with ⟨rtail, hrtail⟩
      rcases oracleAllocList_spec req bound A y s.unpair.1 with ⟨free₀, hs₀⟩
      rcases oracleAllocList_spec req bound A y T with ⟨freeT, hsT⟩
      have hsT' : kcAllocList (((oracleFilteredReqs req bound A y s.unpair.1).map Prod.fst) ++
          rtail.map Prod.fst) = some (oracleAllocList req bound A y T, freeT) := by
        simpa [← hrtail] using hsT
      rcases prefix_of_kcAllocList_append hsT' hs₀ with ⟨atail, hatail⟩
      have hiT : s.unpair.2 < (oracleFilteredReqs req bound A y T).length := by
        rw [← hrtail, List.length_append]; omega
      have haT : s.unpair.2 < (oracleAllocList req bound A y T).length := by
        rw [← hatail, List.length_append]; omega
      refine ⟨hiT, haT, ?_, ?_⟩
      · have hget : (oracleFilteredReqs req bound A y T)[s.unpair.2]'hiT = dx := by
          simpa [← hrtail, hgetR₀] using List.getElem_append_left (bs := rtail) hi₀
        rw [hget, hx]
      · simpa [← hatail, hgetA₀] using List.getElem_append_left (bs := atail) ha₀

private noncomputable def emittedReqs
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) (s : ℕ) : List (ℕ × List Bool) :=
  (List.range s).filterMap fun t ↦ req ((List.range (bound y t)).map (A.indicator 1)) y t

private lemma sum_emittedReqs_le_tsum
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool) (s : ℕ) :
    (((emittedReqs req bound A y s).map Prod.fst).map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤
      ∑' t : ℕ, match req ((List.range (bound y t)).map (A.indicator 1)) y t with
        | none => (0 : ℝ≥0∞)
        | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d := by
  have hsum : (((emittedReqs req bound A y s).map Prod.fst).map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum =
      ∑ t ∈ Finset.range s,
        match req ((List.range (bound y t)).map (A.indicator 1)) y t with
        | none => (0 : ℝ≥0∞)
        | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d := by
    induction s with
    | zero => simp [emittedReqs]
    | succ s ih =>
      simp only [emittedReqs, List.range_succ, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, Finset.sum_range_succ] at ih ⊢
      cases req ((List.range (bound y s)).map (A.indicator 1)) y s with
      | none => simp only [List.append_nil, add_zero]; exact ih
      | some dx =>
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [ih]
  rw [hsum]
  exact sum_le_tsum (Finset.range s)

private lemma oracleFilteredReqs_eq_emittedReqs
    (req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool))
    (bound : List Bool → ℕ → ℕ) (A : Set ℕ) (y : List Bool)
    (hkraft : (∑' t : ℕ, match req ((List.range (bound y t)).map (A.indicator 1)) y t with
      | none => (0 : ℝ≥0∞)
      | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) ≤ 1)
    (s : ℕ) :
    oracleFilteredReqs req bound A y s = emittedReqs req bound A y s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [oracleFilteredReqs, ih]
    have hem : emittedReqs req bound A y (s + 1) =
        match req ((List.range (bound y s)).map (A.indicator 1)) y s with
        | none => emittedReqs req bound A y s
        | some dx => emittedReqs req bound A y s ++ [dx] := by
      simp only [emittedReqs, List.range_succ, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil]
      cases req ((List.range (bound y s)).map (A.indicator 1)) y s <;> simp
    rw [hem]
    cases h : req ((List.range (bound y s)).map (A.indicator 1)) y s with
    | none => rfl
    | some dx =>
      have hsum : (((emittedReqs req bound A y s ++ [dx]).map Prod.fst).map
          (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum ≤ 1 := by
        have heq : emittedReqs req bound A y (s + 1) = emittedReqs req bound A y s ++ [dx] := by
          rw [hem, h]
        rw [← heq]
        exact (sum_emittedReqs_le_tsum req bound A y (s + 1)).trans hkraft
      have hisSome : (kcAllocList ((emittedReqs req bound A y s ++ [dx]).map Prod.fst)).isSome =
          true := isSome_kcAllocList_of_sum_le_one hsum
      dsimp only
      rw [hisSome]
      rfl

/-- **Filtered Relativized Kraft–Chaitin Theorem**: given a primitive-recursive oracle-prefix
request generator `req` and oracle-prefix length bound `bound`, there exists a single constant
`c : ℕ` independent of `A` and `y` such that for every oracle `A : Set ℕ` and auxiliary input
`y : List Bool` whose emitted requests have total Kraft weight at most `1`, every emitted request
`(d, x)` satisfies $K^A(x \mid y) \le d + c$. -/
theorem exists_oraclePrefixComplexityCond_le_of_primrec_kraft_local
    {req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool)}
    (hreq : Primrec (fun q : List ℕ × List Bool × ℕ ↦ req q.1 q.2.1 q.2.2))
    {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (y : List Bool),
      (∑' t : ℕ, match req ((List.range (bound y t)).map (A.indicator 1)) y t with
        | none => (0 : ℝ≥0∞)
        | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) ≤ 1 →
      ∀ (t d : ℕ) (x : List Bool),
        req ((List.range (bound y t)).map (A.indicator 1)) y t = some (d, x) →
          oraclePrefixComplexityCond A x y ≤ d + c := by
  obtain ⟨cKC, hcKC⟩ := exists_code_machine_of_primrec_stage
    (stage := kcOracleStage req bound) (primrec_kcOracleStage hreq hbound)
    (bound := kcOracleBound bound) (primrec₂_kcOracleBound hbound) .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cKC + 1, fun A y hkraft t d x htx ↦ ?_⟩
  have hA : ∀ z, TauCeti.Oracle.Single.Code.eval A.oracle .oracle z =
      Part.some (A.indicator 1 z) := fun z ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  have hpf : IsPrefixFree {p : List Bool | (evalOraclePlainCode A cKC p y).Dom} := by
    intro p₁ hp₁ p₂ hp₂ hpref
    change (evalOraclePlainCode A cKC p₁ y).Dom at hp₁
    change (evalOraclePlainCode A cKC p₂ y).Dom at hp₂
    rw [evalOraclePlainCode_def, hcKC A (A.indicator 1) hA p₁ y] at hp₁
    rw [evalOraclePlainCode_def, hcKC A (A.indicator 1) hA p₂ y] at hp₂
    rcases Nat.rfindOpt_dom.mp hp₁ with ⟨s₁, x₁, hs₁⟩
    rcases Nat.rfindOpt_dom.mp hp₂ with ⟨s₂, x₂, hs₂⟩
    let T := max s₁.unpair.1 s₂.unpair.1
    rcases kcOracleStage_at req bound A p₁ y x₁ hs₁ (le_max_left _ _) with ⟨_, ha₁, _, hp₁_eq⟩
    rcases kcOracleStage_at req bound A p₂ y x₂ hs₂ (le_max_right _ _) with ⟨_, ha₂, _, hp₂_eq⟩
    rcases oracleAllocList_spec req bound A y T with ⟨_, hsT⟩
    exact isPrefixFree_fst_of_kcAllocList_eq_some hsT
      p₁ (hp₁_eq ▸ List.getElem_mem ha₁) p₂ (hp₂_eq ▸ List.getElem_mem ha₂) hpref
  have hmem_req : (d, x) ∈ oracleFilteredReqs req bound A y (t + 1) := by
    rw [oracleFilteredReqs_eq_emittedReqs req bound A y hkraft (t + 1)]
    simp only [emittedReqs, List.mem_filterMap, List.mem_range]
    exact ⟨t, Nat.lt_succ_self t, htx⟩
  rcases List.getElem_of_mem hmem_req with ⟨i, hi, hget⟩
  rcases oracleAllocList_spec req bound A y (t + 1) with ⟨free, hsAlloc⟩
  have ha : i < (oracleAllocList req bound A y (t + 1)).length := by
    rw [length_fst_of_kcAllocList_eq_some hsAlloc, List.length_map]; exact hi
  let p : List Bool := (oracleAllocList req bound A y (t + 1))[i]'ha
  have hp_len : p.length = d := by
    have hds : i < ((oracleFilteredReqs req bound A y (t + 1)).map Prod.fst).length := by simp [hi]
    simpa [p, hget] using getElem_length_of_kcAllocList_eq_some hsAlloc i hds
  let s0 : ℕ := Nat.pair (t + 1) i
  have hs0 : x ∈ kcOracleStage req bound
      ((List.range (kcOracleBound bound (p, y) s0)).map (A.indicator 1)) p y s0 := by
    rw [Option.mem_def]
    simp only [kcOracleStage, kcOracleBound, s0, Nat.unpair_pair,
      filteredReqs_range_map_of_le req bound A y le_rfl]
    change (match (oracleFilteredReqs req bound A y (t + 1))[i]?,
        (oracleAllocList req bound A y (t + 1))[i]? with
      | some dx, some q => if q = p then some dx.2 else none
      | _, _ => none) = some x
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha, hget, p]
  have hdom : (evalOraclePlainCode A cKC p y).Dom := by
    rw [evalOraclePlainCode_def, hcKC A (A.indicator 1) hA p y]
    exact Nat.rfindOpt_dom.mpr ⟨s0, x, hs0⟩
  have hmem_plain : x ∈ evalOraclePlainCode A cKC p y := by
    rcases Part.dom_iff_mem.mp hdom with ⟨x', hx'⟩
    have hx'' := hx'
    rw [evalOraclePlainCode_def, hcKC A (A.indicator 1) hA p y] at hx''
    rcases Nat.rfindOpt_spec hx'' with ⟨s', hs'⟩
    let T := max s0.unpair.1 s'.unpair.1
    rcases kcOracleStage_at req bound A p y x hs0 (le_max_left _ _) with ⟨hi₁, ha₁, hx₁, hp₁⟩
    rcases kcOracleStage_at req bound A p y x' hs' (le_max_right _ _) with ⟨hi₂, ha₂, hx₂, hp₂⟩
    rcases oracleAllocList_spec req bound A y T with ⟨_, hsT⟩
    have hidx_eq : s0.unpair.2 = s'.unpair.2 :=
      (nodup_fst_of_kcAllocList_eq_some hsT).getElem_inj_iff.mp (hp₁.trans hp₂.symm)
    have hxeq : x = x' := by rw [← hx₁, ← hx₂]; simp [hidx_eq]
    rwa [hxeq]
  have hmem : x ∈ evalOraclePrefixCode A cKC p y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf]
    exact hmem_plain
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem
  rwa [hp_len] at hle

/-- **Uniform Relativized Kraft–Chaitin Theorem**: given a primitive-recursive oracle-prefix
request generator `req` and length bound `bound` whose Kraft weight sum is at most `1` for every
oracle `A : Set ℕ` and auxiliary input `y : List Bool`, there exists a uniform constant `c : ℕ`
such that every emitted request `(d, x)` satisfies $K^A(x \mid y) \le d + c$. -/
theorem exists_oraclePrefixComplexityCond_le_of_primrec_kraft
    {req : List ℕ → List Bool → ℕ → Option (ℕ × List Bool)}
    (hreq : Primrec (fun q : List ℕ × List Bool × ℕ ↦ req q.1 q.2.1 q.2.2))
    {bound : List Bool → ℕ → ℕ} (hbound : Primrec₂ bound)
    (hkraft : ∀ (A : Set ℕ) (y : List Bool),
      (∑' t : ℕ, match req ((List.range (bound y t)).map (A.indicator 1)) y t with
        | none => (0 : ℝ≥0∞)
        | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) ≤ 1) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (y : List Bool) (t d : ℕ) (x : List Bool),
      req ((List.range (bound y t)).map (A.indicator 1)) y t = some (d, x) →
        oraclePrefixComplexityCond A x y ≤ d + c := by
  obtain ⟨c, hc⟩ := exists_oraclePrefixComplexityCond_le_of_primrec_kraft_local hreq hbound
  exact ⟨c, fun A y ↦ hc A y (hkraft A y)⟩

end RelativizedKraftChaitin

section ConditionalChangeBounds

/-- Computable auxiliary-input substitution bound, uniform in the oracle `A`: for any computable
`f : List Bool → List Bool`, $K^A(x \mid y) \le K^A(x \mid f(y)) + c$. -/
theorem oraclePrefixComplexityCond_comp_aux_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond A x y ≤ oraclePrefixComplexityCond A x (f y) + c := by
  obtain ⟨cU, hcU⟩ := exists_code_univOraclePrefixMachine
  have hpy : Computable (fun n : ℕ ↦ (decode (α := List Bool × List Bool) n).getD ([], [])) :=
    (Primrec.option_getD_default.comp Primrec.decode).to_comp
  obtain ⟨cPre, hcPre⟩ := exists_code_of_computable_nat <|
    Computable.encode.comp <| (Computable.fst.comp hpy).pair (hf.comp (Computable.snd.comp hpy))
  let cComp : TauCeti.Oracle.Single.Code := .comp cU cPre
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cComp + 1, fun A x y ↦ ?_⟩
  have hEq : ∀ p y' : List Bool,
      evalOraclePlainCode A cComp p y' = univOraclePrefixMachine A p (f y') := fun p y' ↦ by
    rw [hcU A p (f y'), evalOraclePlainCode_def, evalOraclePlainCode_def]
    congr 1
    rw [TauCeti.Oracle.Single.Code.eval_comp, hcPre A.oracle (encode (p, y'))]
    simp only [encodek, Option.getD_some]
    exact Part.bind_some _ (TauCeti.Oracle.Single.Code.eval A.oracle cU)
  have hpf : IsPrefixFree {p : List Bool | (evalOraclePlainCode A cComp p y).Dom} := by
    have hset : {p : List Bool | (evalOraclePlainCode A cComp p y).Dom} =
        {p : List Bool | (univOraclePrefixMachine A p (f y)).Dom} := by
      ext p; simp [hEq p y]
    rw [hset]
    exact isPrefixFree_dom_univOraclePrefixMachine A (f y)
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A x (f y)
  have hmem : x ∈ evalOraclePrefixCode A cComp p y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf, hEq p y]
    exact hp
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem
  rwa [hlen] at hle

private def condPairListStage (cf : Nat.Partrec.Code) (L : List ℕ) (w y : List Bool) (s : ℕ) :
    Option (List Bool) :=
  let k := s.unpair.1
  let s₁ := s.unpair.2.unpair.1
  let s₂ := s.unpair.2.unpair.2.unpair.1
  let s₃ := s.unpair.2.unpair.2.unpair.2
  if k ≤ w.length then
    (univListPrefixStage L (w.take k) y s₁).bind fun z ↦
      (cf.evaln s₂ (encode (y, z))).bind fun n ↦
        univListPrefixStage L (w.drop k) ((decode (α := List Bool) n).getD []) s₃
  else none

private lemma primrec_condPairListStage (cf : Nat.Partrec.Code) :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      condPairListStage cf q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hs : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hk := Primrec.fst.comp (Primrec.unpair.comp hs)
  have hr₁ := Primrec.snd.comp (Primrec.unpair.comp hs)
  have hs₁ := Primrec.fst.comp (Primrec.unpair.comp hr₁)
  have hr₂ := Primrec.snd.comp (Primrec.unpair.comp hr₁)
  have hs₂ := Primrec.fst.comp (Primrec.unpair.comp hr₂)
  have hs₃ := Primrec.snd.comp (Primrec.unpair.comp hr₂)
  have hw : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hy : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ho₁ := primrec_univListPrefixStage.comp <|
    Primrec.fst.pair (((Primrec.list_take.comp hk hw).pair hy).pair hs₁)
  have hevaln : Primrec (fun r : (List ℕ × (List Bool × List Bool) × ℕ) × List Bool ↦
      cf.evaln r.1.2.2.unpair.2.unpair.2.unpair.1 (encode (r.1.2.1.2, r.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((hs₂.comp Primrec.fst).pair (Primrec.const cf)).pair
        (Primrec.encode.comp ((hy.comp Primrec.fst).pair Primrec.snd))
  have hdec : Primrec (fun n : ℕ ↦ (decode (α := List Bool) n).getD []) :=
    Primrec.option_getD_default.comp Primrec.decode
  have hinner : Primrec₂ (fun (r : (List ℕ × (List Bool × List Bool) × ℕ) × List Bool) (n : ℕ) ↦
      univListPrefixStage r.1.1 (r.1.2.1.1.drop r.1.2.2.unpair.1)
        ((decode (α := List Bool) n).getD []) r.1.2.2.unpair.2.unpair.2.unpair.2) :=
    primrec_univListPrefixStage.comp <|
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((((Primrec.list_drop.comp hk hw).comp (Primrec.fst.comp Primrec.fst)).pair
          (hdec.comp Primrec.snd)).pair (hs₃.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.ite (Primrec.nat_le.comp hk (Primrec.list_length.comp hw))
    (Primrec.option_bind ho₁ (Primrec.option_bind hevaln hinner)) (Primrec.const none)

private lemma eq_left_of_append_prefix_univ_cond {A : Set ℕ} {y q₁ q₂ q₁' q₂' : List Bool}
    (hq₁ : (univOraclePrefixMachine A q₁ y).Dom)
    (hq₁' : (univOraclePrefixMachine A q₁' y).Dom)
    (hpref : q₁ ++ q₂ <+: q₁' ++ q₂') : q₁ = q₁' := by
  have hpf := isPrefixFree_dom_univOraclePrefixMachine A y
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append q₁ q₂ |>.trans hpref)
      (List.prefix_append q₁' q₂') with h1 | h2
  · exact hpf q₁ hq₁ q₁' hq₁' h1
  · exact (hpf q₁' hq₁' q₁ hq₁ h2).symm

/-- Conditional auxiliary-pairing triangle inequality, uniform in the oracle `A`: for any
computable `f : List Bool → List Bool → List Bool`,
$K^A(x \mid y) \le K^A(x \mid f(y, z)) + K^A(z \mid y) + c$. -/
theorem oraclePrefixComplexityCond_le_of_pair_aux {f : List Bool → List Bool → List Bool}
    (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y z : List Bool),
      oraclePrefixComplexityCond A x y ≤
        oraclePrefixComplexityCond A x (f y z) + oraclePrefixComplexityCond A z y + c := by
  have hyz : Computable (fun n : ℕ ↦ (decode (α := List Bool × List Bool) n).getD ([], [])) :=
    (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have hfn : Computable (fun n : ℕ ↦
      encode (f ((decode (α := List Bool × List Bool) n).getD ([], [])).1
        ((decode (α := List Bool × List Bool) n).getD ([], [])).2)) :=
    Computable.encode.comp <| hf.comp (Computable.fst.comp hyz) (Computable.snd.comp hyz)
  obtain ⟨cf, hcf_fun⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hfn.partrec)
  have hcf : ∀ y z : List Bool, cf.eval (encode (y, z)) = Part.some (encode (f y z)) := fun y z ↦ by
    simpa [encodek] using congr_fun hcf_fun (encode (y, z))
  obtain ⟨cM, hcM⟩ := exists_code_machine_of_primrec_stage
    (stage := condPairListStage cf) (primrec_condPairListStage cf)
    (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cM + 1, fun A x y z ↦ ?_⟩
  have hA : ∀ z', TauCeti.Oracle.Single.Code.eval A.oracle .oracle z' =
      Part.some (A.indicator 1 z') := fun z' ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  have hdecomp : ∀ {w y' x' : List Bool} {s : ℕ},
      x' ∈ condPairListStage cf ((List.range s).map (A.indicator 1)) w y' s →
      ∃ q₁ q₂ z' : List Bool, q₁ ++ q₂ = w ∧
        z' ∈ univOraclePrefixMachine A q₁ y' ∧
        x' ∈ univOraclePrefixMachine A q₂ (f y' z') := by
    intro w y' x' s hx'
    have hs₁ : s.unpair.2.unpair.1 ≤ s :=
      (Nat.unpair_left_le s.unpair.2).trans (Nat.unpair_right_le s)
    have hs₃ : s.unpair.2.unpair.2.unpair.2 ≤ s :=
      (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le s))
    rw [condPairListStage, Option.mem_def] at hx'
    split_ifs at hx' with hk
    rcases Option.bind_eq_some_iff.mp hx' with ⟨z', hz', hrest⟩
    rcases Option.bind_eq_some_iff.mp hrest with ⟨n, hn, hx₃⟩
    rw [univListPrefixStage_range_map_of_le A (w.take s.unpair.1) y' hs₁] at hz'
    rw [univListPrefixStage_range_map_of_le A (w.drop s.unpair.1) _ hs₃] at hx₃
    have hne : n ∈ cf.eval (encode (y', z')) := Nat.Partrec.Code.evaln_sound hn
    rw [hcf y' z', Part.mem_some_iff] at hne; subst hne
    simp only [encodek, Option.getD_some] at hx₃
    exact ⟨w.take s.unpair.1, w.drop s.unpair.1, z', List.take_append_drop _ _,
      mem_univOraclePrefixMachine_of_stage hz', mem_univOraclePrefixMachine_of_stage hx₃⟩
  have hpf : IsPrefixFree {w : List Bool | (evalOraclePlainCode A cM w y).Dom} := by
    intro w₁ hw₁ w₂ hw₂ hpref
    change (evalOraclePlainCode A cM w₁ y).Dom at hw₁
    change (evalOraclePlainCode A cM w₂ y).Dom at hw₂
    rw [evalOraclePlainCode_def, hcM A (A.indicator 1) hA w₁ y] at hw₁
    rw [evalOraclePlainCode_def, hcM A (A.indicator 1) hA w₂ y] at hw₂
    rcases Nat.rfindOpt_dom.mp hw₁ with ⟨s₁, x₁, hx₁⟩
    rcases Nat.rfindOpt_dom.mp hw₂ with ⟨s₂, x₂, hx₂⟩
    rcases hdecomp hx₁ with ⟨q₁, q₂, z₁, rfl, hz₁, hx₁'⟩
    rcases hdecomp hx₂ with ⟨q₁', q₂', z₂, rfl, hz₂, hx₂'⟩
    have hq₁ : q₁ = q₁' := eq_left_of_append_prefix_univ_cond hz₁.fst hz₂.fst hpref
    subst hq₁
    have hz_eq : z₁ = z₂ := Part.mem_unique hz₁ hz₂
    subst hz_eq
    have hq₂ : q₂ = q₂' := isPrefixFree_dom_univOraclePrefixMachine A (f y z₁)
      q₂ hx₁'.fst q₂' hx₂'.fst ((List.prefix_append_right_inj q₁).mp hpref)
    rw [hq₂]
  obtain ⟨p₁, hlen₁, hp₁⟩ := exists_mem_univOraclePrefixMachine_length_eq A z y
  obtain ⟨p₂, hlen₂, hp₂⟩ := exists_mem_univOraclePrefixMachine_length_eq A x (f y z)
  obtain ⟨s₁, hs₁⟩ := mem_univOraclePrefixMachine_iff.mp hp₁
  obtain ⟨s₂, hs₂⟩ := Nat.Partrec.Code.evaln_complete.mp
    (hcf y z ▸ Part.mem_some (encode (f y z)))
  obtain ⟨s₃, hs₃⟩ := mem_univOraclePrefixMachine_iff.mp hp₂
  let s0 : ℕ := Nat.pair p₁.length (Nat.pair s₁ (Nat.pair s₂ s₃))
  have hs0 : x ∈ condPairListStage cf ((List.range s0).map (A.indicator 1)) (p₁ ++ p₂) y s0 := by
    have h1 : s₁ ≤ s0 := by
      have h := (Nat.unpair_left_le s0.unpair.2).trans (Nat.unpair_right_le s0)
      simpa [s0] using h
    have h3 : s₃ ≤ s0 := by
      have h := (Nat.unpair_right_le s0.unpair.2.unpair.2).trans
        ((Nat.unpair_right_le s0.unpair.2).trans (Nat.unpair_right_le s0))
      simpa [s0] using h
    rw [condPairListStage, Option.mem_def]
    simp only [s0, Nat.unpair_pair, List.length_append, Nat.le_add_right, ↓reduceIte,
      List.take_left, List.drop_left]
    rw [univListPrefixStage_range_map_of_le A p₁ y h1, Option.mem_def.mp hs₁, Option.bind_some,
      Option.mem_def.mp hs₂, Option.bind_some, encodek, Option.getD_some,
      univListPrefixStage_range_map_of_le A p₂ (f y z) h3, Option.mem_def.mp hs₃]
  have hdom : (evalOraclePlainCode A cM (p₁ ++ p₂) y).Dom := by
    rw [evalOraclePlainCode_def, hcM A (A.indicator 1) hA (p₁ ++ p₂) y]
    exact Nat.rfindOpt_dom.mpr ⟨s0, x, hs0⟩
  have hmem_plain : x ∈ evalOraclePlainCode A cM (p₁ ++ p₂) y := by
    rcases Part.dom_iff_mem.mp hdom with ⟨x', hx'⟩
    have hx'' := hx'
    rw [evalOraclePlainCode_def, hcM A (A.indicator 1) hA (p₁ ++ p₂) y] at hx''
    rcases Nat.rfindOpt_spec hx'' with ⟨s', hs'⟩
    rcases hdecomp hs' with ⟨q₁, q₂, z', hcat, hz', hx'm⟩
    have hq₁ : q₁ = p₁ := eq_left_of_append_prefix_univ_cond hz'.fst hp₁.fst (by rw [hcat])
    subst hq₁
    have hq₂ : q₂ = p₂ := List.append_cancel_left hcat
    subst hq₂
    have hz_eq : z' = z := Part.mem_unique hz' hp₁
    subst hz_eq
    rwa [← Part.mem_unique hx'm hp₂]
  have hmem : x ∈ evalOraclePrefixCode A cM (p₁ ++ p₂) y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf]
    exact hmem_plain
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem
  rw [List.length_append, hlen₁, hlen₂] at hle
  omega

/-- Triangle inequality for conditional relativized prefix-free Kolmogorov complexity, uniform in
the oracle `A`: $K^A(x \mid y) \le K^A(x \mid z) + K^A(z \mid y) + c$. -/
theorem oraclePrefixComplexityCond_le_add_cond :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y z : List Bool),
      oraclePrefixComplexityCond A x y ≤
        oraclePrefixComplexityCond A x z + oraclePrefixComplexityCond A z y + c :=
  oraclePrefixComplexityCond_le_of_pair_aux (f := fun _ z ↦ z) Computable.snd.to₂

/-- Dropping a unary natural-number parameter `k` from a paired auxiliary condition costs at most
$2 \lfloor \log_2(k + 2) \rfloor + c$, uniformly in the oracle `A`:
$K^A(v \mid u) \le K^A(v \mid \langle u, 0^k \rangle_{\mathrm{sd}}) + 2\lfloor\log_2(k+2)\rfloor
+ c$. -/
theorem oraclePrefixComplexityCond_le_cond_pair_nat :
    ∃ c : ℕ, ∀ (A : Set ℕ) (v u : List Bool) (k : ℕ),
      oraclePrefixComplexityCond A v u ≤
        oraclePrefixComplexityCond A v (pairStrings u (natAsString k)) +
          2 * Nat.log2 (k + 2) + c := by
  obtain ⟨c₁, hc₁⟩ := oraclePrefixComplexityCond_le_of_pair_aux (f := pairStrings)
    primrec_pairStrings.to_comp.to₂
  obtain ⟨c₂, hc₂⟩ := oraclePrefixComplexityCond_map_le
    (f := fun s ↦ natAsString (ofBits s)) (primrec_natAsString.comp primrec_ofBits).to_comp
  obtain ⟨c₃, hc₃⟩ := oraclePrefixComplexity_nat_bits_le
  refine ⟨c₁ + c₂ + c₃, fun A v u k ↦ ?_⟩
  have h1 := hc₁ A v u (natAsString k)
  have h2 := hc₂ A k.bits u; rw [ofBits_bits] at h2
  have h3 := hc₃ A k u
  have hlog : Nat.log2 k ≤ Nat.log2 (k + 2) := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.le_log2 (by omega)]
      exact (Nat.log2_self_le (by omega)).trans (by omega)
  omega

end ConditionalChangeBounds

section RelativizedSymmetryOfInformation

/-- Relativized pair-program halting weight $P^A(u) := \sum_{p : \exists v,\, U^A(p, \varepsilon) =
\langle u, v \rangle_{\mathrm{sd}}} 2^{-|p|}$ in `ℝ≥0∞`. -/
noncomputable def oraclePairWeight (A : Set ℕ) (u : List Bool) : ℝ≥0∞ :=
  ∑' p : List Bool,
    Set.indicator
      {q : List Bool | ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []}
      (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p

/-- Definitional equality unfolding `Computability.oraclePairWeight`. -/
lemma oraclePairWeight_def (A : Set ℕ) (u : List Bool) :
    oraclePairWeight A u =
      ∑' p : List Bool,
        Set.indicator
          {q : List Bool | ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []}
          (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p := by
  rfl

/-- Total pair-program halting weight across all first coordinates `u : List Bool` is at most `1`:
$\sum_u P^A(u) \le 1$. -/
theorem tsum_oraclePairWeight_le_one (A : Set ℕ) :
    (∑' u : List Bool, oraclePairWeight A u) ≤ 1 := by
  simp_rw [oraclePairWeight_def]
  rw [tsum_comm]
  have hpoint : ∀ p : List Bool,
      (∑' u : List Bool,
        Set.indicator
          {q : List Bool | ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []}
          (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p) ≤
      Set.indicator {q : List Bool | (univOraclePrefixMachine A q []).Dom}
        (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p := by
    intro p
    by_cases hdom : (univOraclePrefixMachine A p []).Dom
    · rw [Set.indicator_of_mem hdom]
      set w := (univOraclePrefixMachine A p []).get hdom
      have hw : w ∈ univOraclePrefixMachine A p [] := Part.get_mem hdom
      cases hu : unpairStrings w with
      | none =>
        have hzero : ∀ u : List Bool,
            p ∉ {q : List Bool |
              ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []} := by
          rintro u ⟨v, hv⟩
          have heq : w = pairStrings u v := Part.mem_unique hw hv
          rw [heq, unpairStrings_pairStrings] at hu; simp at hu
        simp [Set.indicator_of_notMem (hzero _)]
      | some uv =>
        have hw_eq : w = pairStrings uv.1 uv.2 := unpairStrings_eq_some_iff.mp hu
        have honly : ∀ u : List Bool, u ≠ uv.1 →
            Set.indicator
              {q : List Bool | ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []}
              (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length) p = 0 := by
          intro u hne
          refine Set.indicator_of_notMem ?_ _
          rintro ⟨v, hv⟩
          exact hne (eq_left_of_pairStrings_eq (hw_eq ▸ Part.mem_unique hw hv)).symm
        rw [tsum_eq_single uv.1 honly]
        by_cases hmem : p ∈ {q : List Bool |
            ∃ v : List Bool, pairStrings uv.1 v ∈ univOraclePrefixMachine A q []}
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
    · rw [Set.indicator_of_notMem hdom]
      have hzero : ∀ u : List Bool,
          p ∉ {q : List Bool |
            ∃ v : List Bool, pairStrings u v ∈ univOraclePrefixMachine A q []} := by
        rintro u ⟨v, hv⟩; exact hdom hv.fst
      simp [Set.indicator_of_notMem (hzero _)]
  refine (tsum_le_tsum hpoint).trans ?_
  rw [← tsum_subtype {q : List Bool | (univOraclePrefixMachine A q []).Dom}
    (fun q : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length)]
  exact (isPrefixFree_dom_univOraclePrefixMachine A []).tsum_ennreal_two_inv_pow_length_le_one

/-- Every halting program `p` outputting `pairStrings u v` contributes at most
`oraclePairWeight A u`: $2^{-|p|} \le P^A(u)$. -/
theorem two_inv_pow_le_oraclePairWeight {A : Set ℕ} {u v p : List Bool}
    (hp : pairStrings u v ∈ univOraclePrefixMachine A p []) :
    (2 : ℝ≥0∞)⁻¹ ^ p.length ≤ oraclePairWeight A u := by
  have hmem : p ∈ {q : List Bool |
      ∃ v' : List Bool, pairStrings u v' ∈ univOraclePrefixMachine A q []} := ⟨v, hp⟩
  rw [oraclePairWeight_def, ← Set.indicator_of_mem hmem (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length)]
  exact le_tsum _ p

/-- The pair complexity $K^A(u, v)$ satisfies $2^{-K^A(u, v)} \le P^A(u)$. -/
theorem two_inv_pow_oraclePrefixComplexityPair_le_oraclePairWeight (A : Set ℕ)
    (u v : List Bool) :
    (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityPair A u v ≤ oraclePairWeight A u := by
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A (pairStrings u v) []
  rw [oraclePrefixComplexityPair_def, oraclePrefixComplexity_def, ← hlen]
  exact two_inv_pow_le_oraclePairWeight hp

private def univFirstStage (L : List ℕ) (p y : List Bool) (s : ℕ) : Option (List Bool) :=
  if ∀ s' < s, univListPrefixStage L p y s' = none then univListPrefixStage L p y s else none

private lemma primrec_univFirstStage :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      univFirstStage q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hR : PrimrecRel (fun (s' : ℕ) (b : List ℕ × List Bool × List Bool) ↦
      univListPrefixStage b.1 b.2.1 b.2.2 s' = none) :=
    Primrec.eq.comp (primrec_univListPrefixStage.comp <|
      (Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
      (Primrec.const none)
  have hprev : PrimrecPred (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      ∀ s' < q.2.2, univListPrefixStage q.1 q.2.1.1 q.2.1.2 s' = none) :=
    ((PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).of_eq fun _ ↦ by simp
  exact Primrec.ite hprev primrec_univListPrefixStage (Primrec.const none)

private def enumUnivPair (L : List ℕ) (t : ℕ) : Option (List Bool × List Bool × List Bool) :=
  let p := encodeWithIndex t.unpair.1 (stageProg t.unpair.2)
  (univFirstStage L p [] t.unpair.2).bind fun w ↦ (unpairStrings w).map fun uv ↦ (p, uv)

private lemma primrec_enumUnivPair : Primrec₂ enumUnivPair := by
  have hp : Primrec (fun q : List ℕ × ℕ ↦
      encodeWithIndex q.2.unpair.1 (stageProg q.2.unpair.2)) :=
    primrec_encodeWithIndex.comp <|
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
        (primrec_stageProg.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hfirst := primrec_univFirstStage.comp <|
    Primrec.fst.pair ((hp.pair (Primrec.const [])).pair
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hbody : Primrec₂ (fun (q : List ℕ × ℕ) (w : List Bool) ↦
      (unpairStrings w).map fun uv ↦
        (encodeWithIndex q.2.unpair.1 (stageProg q.2.unpair.2), uv)) :=
    (Primrec.option_map (primrec_unpairStrings.comp Primrec.snd)
      ((hp.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to₂).to₂
  exact (Primrec.option_bind hfirst hbody).to₂

private noncomputable def oracleUnivFirstStage (A : Set ℕ) (p y : List Bool) (s : ℕ) :
    Option (List Bool) :=
  @ite _ (∀ s' < s, univOraclePrefixStage A p y s' = none) (Classical.propDecidable _)
    (univOraclePrefixStage A p y s) none

private noncomputable def oracleEnumUnivPair (A : Set ℕ) (t : ℕ) :
    Option (List Bool × List Bool × List Bool) :=
  let p := encodeWithIndex t.unpair.1 (stageProg t.unpair.2)
  (oracleUnivFirstStage A p [] t.unpair.2).bind fun w ↦ (unpairStrings w).map fun uv ↦ (p, uv)

private lemma univFirstStage_range_map_of_le (A : Set ℕ) (p y : List Bool) {s m : ℕ}
    (hsm : s ≤ m) :
    univFirstStage ((List.range m).map (A.indicator 1)) p y s =
      oracleUnivFirstStage A p y s := by
  have hcond :
      (∀ s' < s, univListPrefixStage ((List.range m).map (A.indicator 1)) p y s' = none) ↔
      (∀ s' < s, univOraclePrefixStage A p y s' = none) :=
    forall₂_congr fun s' hs' ↦ by
      rw [univListPrefixStage_range_map_of_le A p y ((le_of_lt hs').trans hsm)]
  simp only [univFirstStage, oracleUnivFirstStage, univListPrefixStage_range_map_of_le A p y hsm]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h3)).elim
  · rfl

private lemma enumUnivPair_range_map_of_le (A : Set ℕ) {t m : ℕ} (htm : t ≤ m) :
    enumUnivPair ((List.range m).map (A.indicator 1)) t = oracleEnumUnivPair A t := by
  simp only [enumUnivPair, oracleEnumUnivPair,
    univFirstStage_range_map_of_le A _ [] ((Nat.unpair_right_le t).trans htm)]

private lemma oracleEnumUnivPair_sound {A : Set ℕ} {t : ℕ} {p u v : List Bool}
    (h : oracleEnumUnivPair A t = some (p, u, v)) :
    pairStrings u v ∈ univOraclePrefixMachine A p [] := by
  simp only [oracleEnumUnivPair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨w, hw, ⟨u', v'⟩, huv, heq⟩
  rcases Prod.mk.inj heq with ⟨hp, huv_eq⟩
  rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩; subst hp
  have hw_eq : w = pairStrings u' v' := unpairStrings_eq_some_iff.mp huv; subst hw_eq
  simp only [oracleUnivFirstStage] at hw; split_ifs at hw with hmin
  exact mem_univOraclePrefixMachine_of_stage (Option.mem_def.mpr hw)

private lemma oracleEnumUnivPair_inj {A : Set ℕ} {t₁ t₂ : ℕ} {p u₁ v₁ u₂ v₂ : List Bool}
    (h₁ : oracleEnumUnivPair A t₁ = some (p, u₁, v₁))
    (h₂ : oracleEnumUnivPair A t₂ = some (p, u₂, v₂)) : t₁ = t₂ := by
  simp only [oracleEnumUnivPair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
  rcases h₁ with ⟨w₁, hw₁, _, _, heq₁⟩; rcases h₂ with ⟨w₂, hw₂, _, _, heq₂⟩
  have hp₁ : encodeWithIndex t₁.unpair.1 (stageProg t₁.unpair.2) = p := (Prod.mk.inj heq₁).1
  have hp₂ : encodeWithIndex t₂.unpair.1 (stageProg t₂.unpair.2) = p := (Prod.mk.inj heq₂).1
  have hdec := congr_arg decodeWithIndex (hp₁.trans hp₂.symm)
  simp only [decodeWithIndex_encodeWithIndex, Option.some.injEq, Prod.mk.injEq] at hdec
  simp only [oracleUnivFirstStage] at hw₁ hw₂
  split_ifs at hw₁ with hmin₁; split_ifs at hw₂ with hmin₂
  rw [hp₁] at hw₁ hmin₁; rw [hp₂] at hw₂ hmin₂
  have hs_eq : t₁.unpair.2 = t₂.unpair.2 := by
    rcases lt_trichotomy t₁.unpair.2 t₂.unpair.2 with hlt | heq | hgt
    · rw [hmin₂ _ hlt] at hw₁; simp at hw₁
    · exact heq
    · rw [hmin₁ _ hgt] at hw₂; simp at hw₂
  rw [← Nat.pair_unpair t₁, ← Nat.pair_unpair t₂, hdec.1, hs_eq]

private lemma exists_oracleEnumUnivPair_of_mem {A : Set ℕ} {p u v : List Bool}
    (hp : pairStrings u v ∈ univOraclePrefixMachine A p []) :
    ∃ t : ℕ, oracleEnumUnivPair A t = some (p, u, v) := by
  have hex : ∃ s, (univOraclePrefixStage A p [] s).isSome = true := by
    rcases mem_univOraclePrefixMachine_iff.mp hp with ⟨s, hs⟩
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨pairStrings u v, hs⟩⟩
  classical
  set s₀ := Nat.find hex
  rcases Option.isSome_iff_exists.mp (Nat.find_spec hex) with ⟨w, hw⟩
  change univOraclePrefixStage A p [] s₀ = some w at hw
  have hw_eq : w = pairStrings u v :=
    Part.mem_unique (mem_univOraclePrefixMachine_of_stage (Option.mem_def.mpr hw)) hp
  subst hw_eq
  rcases exists_eq_encodeWithIndex_stageProg_of_mem_univOraclePrefixStage
    (Option.mem_def.mpr hw) with ⟨e, hpe⟩
  refine ⟨Nat.pair e s₀, ?_⟩
  have hmin : ∀ s' < s₀, univOraclePrefixStage A p [] s' = none := by
    intro s' hs'
    have hnot := Nat.find_min hex hs'
    cases h : univOraclePrefixStage A p [] s' with
    | none => rfl
    | some _ => simp [h] at hnot
  have hfirst : oracleUnivFirstStage A p [] s₀ = some (pairStrings u v) := by
    unfold oracleUnivFirstStage
    split_ifs
    exact hw
  rw [oracleEnumUnivPair, Nat.unpair_pair, ← hpe, hfirst]
  simp

private noncomputable def enumPairTerm (A : Set ℕ) (u : List Bool) (t : ℕ) : ℝ≥0∞ :=
  match oracleEnumUnivPair A t with
  | some (p, u', _) => if u' = u then (2 : ℝ≥0∞)⁻¹ ^ p.length else 0
  | none => 0

private lemma tsum_enumPairTerm_eq_oraclePairWeight (A : Set ℕ) (u : List Bool) :
    (∑' t : ℕ, enumPairTerm A u t) = oraclePairWeight A u := by
  let S : Set ℕ := {t | ∃ p v, oracleEnumUnivPair A t = some (p, u, v)}
  let P : Set (List Bool) := {p | ∃ v, pairStrings u v ∈ univOraclePrefixMachine A p []}
  let toP : S → P := fun t ↦
    ⟨Classical.choose t.2, ⟨Classical.choose (Classical.choose_spec t.2),
      oracleEnumUnivPair_sound (Classical.choose_spec (Classical.choose_spec t.2))⟩⟩
  have htoP_spec : ∀ t : S, ∃ v, oracleEnumUnivPair A t.1 = some ((toP t).1, u, v) := fun t ↦
    ⟨Classical.choose (Classical.choose_spec t.2),
      Classical.choose_spec (Classical.choose_spec t.2)⟩
  have htoP_bij : Function.Bijective toP := by
    refine ⟨fun t₁ t₂ h ↦ ?_, fun p ↦ ?_⟩
    · rcases htoP_spec t₁ with ⟨_, hv₁⟩; rcases htoP_spec t₂ with ⟨_, hv₂⟩
      rw [congr_arg Subtype.val h] at hv₁
      exact Subtype.ext (oracleEnumUnivPair_inj hv₁ hv₂)
    · rcases p.2 with ⟨v, hv⟩
      rcases exists_oracleEnumUnivPair_of_mem hv with ⟨t, ht⟩
      refine ⟨⟨t, ⟨p.1, v, ht⟩⟩, Subtype.ext ?_⟩
      rcases htoP_spec ⟨t, ⟨p.1, v, ht⟩⟩ with ⟨_, hv'⟩
      exact (Prod.mk.inj (Option.some.inj (hv'.symm.trans ht))).1
  have hsupp₁ : Function.support (enumPairTerm A u) ⊆ S := by
    intro t ht
    rw [Function.mem_support] at ht
    simp only [enumPairTerm] at ht
    cases h : oracleEnumUnivPair A t with
    | none => simp [h] at ht
    | some puv =>
      rcases puv with ⟨p, u', v⟩
      simp only [h] at ht
      by_cases hu : u' = u
      · subst hu; exact ⟨p, v, h⟩
      · simp [hu] at ht
  rw [oraclePairWeight_def, ← tsum_subtype_eq_of_support_subset hsupp₁,
    ← tsum_subtype P (fun p : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ p.length),
    ← (Equiv.ofBijective toP htoP_bij).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  rcases htoP_spec t with ⟨v, hv⟩
  simp [enumPairTerm, hv]

private def maxLenUpTo (L : List ℕ) (N j : ℕ) : ℕ :=
  ((List.range N).map fun t ↦
    match enumUnivPair L t with | some puv => puv.1.length | none => 0).foldr max (j + 1)

private def scaledPairSum (L : List ℕ) (u : List Bool) (N M : ℕ) : ℕ :=
  ((List.range N).map fun t ↦
    match enumUnivPair L t with
    | some puv => if puv.2.1 = u then 2 ^ (M - puv.1.length) else 0
    | none => 0).foldr (· + ·) 0

private def weightGe (L : List ℕ) (u : List Bool) (j N : ℕ) : Bool :=
  let M := maxLenUpTo L N j
  decide (2 ^ (M - (j + 1)) ≤ scaledPairSum L u N M)

private lemma primrec_pow_two : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  have h := Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  exact h.of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 2 * Nat.rec 1 (fun _ b ↦ 2 * b) n = 2 ^ (n + 1)
      rw [ih, Nat.pow_succ, mul_comm]

private lemma primrec_maxLenUpTo :
    Primrec (fun q : List ℕ × ℕ × ℕ ↦ maxLenUpTo q.1 q.2.1 q.2.2) := by
  have hitem : Primrec₂ (fun (q : List ℕ × ℕ × ℕ) (t : ℕ) ↦
      match enumUnivPair q.1 t with | some puv => puv.1.length | none => 0) :=
    (Primrec.option_casesOn (primrec_enumUnivPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0) (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).to₂).to₂.of_eq
      fun q t ↦ by cases enumUnivPair q.1 t <;> rfl
  exact Primrec.list_foldr
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) hitem)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma primrec_scaledPairSum :
    Primrec (fun q : List ℕ × List Bool × ℕ × ℕ ↦ scaledPairSum q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hsome : Primrec₂ (fun (a : (List ℕ × List Bool × ℕ × ℕ) × ℕ)
      (puv : List Bool × List Bool × List Bool) ↦
      if puv.2.1 = a.1.2.1 then 2 ^ (a.1.2.2.2 - puv.1.length) else 0) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (primrec_pow_two.comp <| Primrec.nat_sub.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const 0)
  have hitem : Primrec₂ (fun (q : List ℕ × List Bool × ℕ × ℕ) (t : ℕ) ↦
      match enumUnivPair q.1 t with
      | some puv => if puv.2.1 = q.2.1 then 2 ^ (q.2.2.2 - puv.1.length) else 0
      | none => 0) :=
    (Primrec.option_casesOn (primrec_enumUnivPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0) hsome).to₂.of_eq fun q t ↦ by cases enumUnivPair q.1 t <;> rfl
  exact Primrec.list_foldr
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      hitem)
    (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma primrecPred_weightGe :
    PrimrecPred (fun q : List ℕ × List Bool × ℕ × ℕ ↦
      weightGe q.1 q.2.1 q.2.2.1 q.2.2.2 = true) := by
  have hL : Primrec (fun q : List ℕ × List Bool × ℕ × ℕ ↦ q.1) := Primrec.fst
  have hu : Primrec (fun q : List ℕ × List Bool × ℕ × ℕ ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : List ℕ × List Bool × ℕ × ℕ ↦ q.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec (fun q : List ℕ × List Bool × ℕ × ℕ ↦ q.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hM := primrec_maxLenUpTo.comp (hL.pair (hN.pair hj))
  have hlhs := primrec_pow_two.comp <|
    Primrec.nat_sub.comp hM (Primrec.nat_add.comp hj (Primrec.const 1))
  have hrhs := primrec_scaledPairSum.comp (hL.pair (hu.pair (hN.pair hM)))
  exact (Primrec.nat_le.comp hlhs hrhs).of_eq fun q ↦ by simp [weightGe]

private lemma nat_two_pow_sub_mul_two_inv_pow {k M : ℕ} (hkM : k ≤ M) :
    ((2 ^ (M - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M = (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hM : (2 : ℝ≥0∞)⁻¹ ^ M = (2 : ℝ≥0∞)⁻¹ ^ (M - k) * (2 : ℝ≥0∞)⁻¹ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkM]
  rw [hM, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

private lemma foldr_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldr max a := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma le_foldr_max_of_mem {l : List ℕ} {x a : ℕ} (hx : x ∈ l) : x ≤ l.foldr max a := by
  induction l with
  | nil => cases hx
  | cons _ _ ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma foldr_add_eq_sum (l : List ℕ) : l.foldr (· + ·) 0 = l.sum := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private lemma list_sum_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ t ∈ Finset.range N, f t := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma weightGe_range_map_iff (A : Set ℕ) (u : List Bool) (j N m : ℕ) (hNm : N ≤ m) :
    weightGe ((List.range m).map (A.indicator 1)) u j N = true ↔
      (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ ∑ t ∈ Finset.range N, enumPairTerm A u t := by
  let L : List ℕ := (List.range m).map (A.indicator 1)
  let M := maxLenUpTo L N j
  have hjM : j + 1 ≤ M := foldr_max_ge_init _ (j + 1)
  have hsum_eq :
      (scaledPairSum L u N M : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M =
        ∑ t ∈ Finset.range N, enumPairTerm A u t := by
    have hfold : scaledPairSum L u N M =
        ∑ t ∈ Finset.range N,
          match oracleEnumUnivPair A t with
          | some puv => if puv.2.1 = u then 2 ^ (M - puv.1.length) else 0
          | none => 0 := by
      rw [scaledPairSum, foldr_add_eq_sum, list_sum_map_range]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [enumUnivPair_range_map_of_le A ((le_of_lt (Finset.mem_range.mp ht)).trans hNm)]
    rw [hfold, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    simp only [enumPairTerm]
    cases h : oracleEnumUnivPair A t with
    | none => simp
    | some puv =>
      rcases puv with ⟨p, u', v'⟩
      dsimp only
      split_ifs with hu
      · have hlen : p.length ≤ M := le_foldr_max_of_mem <| List.mem_map.mpr
          ⟨t, List.mem_range.mpr htN, by
            rw [enumUnivPair_range_map_of_le A ((le_of_lt htN).trans hNm), h]⟩
        exact nat_two_pow_sub_mul_two_inv_pow hlen
      · simp
  rw [weightGe, decide_eq_true_eq, ← nat_two_pow_sub_mul_two_inv_pow hjM, ← hsum_eq]
  constructor
  · intro hle; gcongr
  · intro hle
    have hmul : (((2 ^ (M - (j + 1)) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M) * (2 : ℝ≥0∞) ^ M ≤
        ((scaledPairSum L u N M : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ M) * (2 : ℝ≥0∞) ^ M := by gcongr
    have hcancel : (2 : ℝ≥0∞)⁻¹ ^ M * (2 : ℝ≥0∞) ^ M = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    rw [mul_assoc, hcancel, mul_one, mul_assoc, hcancel, mul_one] at hmul
    exact Nat.cast_le.mp hmul

private def reqWeightA (L : List ℕ) (_ : List Bool) (r : ℕ) : Option (ℕ × List Bool) :=
  let N := r.unpair.1
  let j := r.unpair.2.unpair.1
  let code_u := r.unpair.2.unpair.2
  (decode (α := List Bool) code_u).bind fun u ↦
    if encode u = code_u ∧ 0 < N ∧ weightGe L u j N = true ∧ ¬ weightGe L u j (N - 1) = true then
      some (j + 2, u)
    else none

private lemma primrec_reqWeightA :
    Primrec (fun q : List ℕ × List Bool × ℕ ↦ reqWeightA q.1 q.2.1 q.2.2) := by
  have hr : Primrec (fun q : List ℕ × List Bool × ℕ ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hN := Primrec.fst.comp (Primrec.unpair.comp hr)
  have hr₂ := Primrec.snd.comp (Primrec.unpair.comp hr)
  have hj := Primrec.fst.comp (Primrec.unpair.comp hr₂)
  have hcu := Primrec.snd.comp (Primrec.unpair.comp hr₂)
  have hq : Primrec (fun a : (List ℕ × List Bool × ℕ) × List Bool ↦ a.1) := Primrec.fst
  have hL : Primrec (fun a : (List ℕ × List Bool × ℕ) × List Bool ↦ a.1.1) := Primrec.fst.comp hq
  have hu : Primrec (fun a : (List ℕ × List Bool × ℕ) × List Bool ↦ a.2) := Primrec.snd
  have hc1 := Primrec.eq.comp (Primrec.encode.comp hu) (hcu.comp hq)
  have hc2 := Primrec.nat_lt.comp (Primrec.const 0) (hN.comp hq)
  have hc3 := primrecPred_weightGe.comp <| hL.pair (hu.pair ((hj.comp hq).pair (hN.comp hq)))
  have hc4 := (primrecPred_weightGe.comp <|
    hL.pair (hu.pair ((hj.comp hq).pair
      (Primrec.nat_sub.comp (hN.comp hq) (Primrec.const 1))))).not
  have hbody : Primrec₂ (fun (q : List ℕ × List Bool × ℕ) (u : List Bool) ↦
      if encode u = q.2.2.unpair.2.unpair.2 ∧ 0 < q.2.2.unpair.1 ∧
          weightGe q.1 u q.2.2.unpair.2.unpair.1 q.2.2.unpair.1 = true ∧
          ¬ weightGe q.1 u q.2.2.unpair.2.unpair.1 (q.2.2.unpair.1 - 1) = true then
        some (q.2.2.unpair.2.unpair.1 + 2, u)
      else none) :=
    Primrec.ite (hc1.and (hc2.and (hc3.and hc4)))
      (Primrec.option_some.comp
        ((Primrec.nat_add.comp (hj.comp hq) (Primrec.const 2)).pair hu))
      (Primrec.const none)
  exact Primrec.option_bind (Primrec.decode.comp hcu) hbody

private lemma tsum_two_inv_pow_ge_le (w : ℝ≥0∞) :
    (∑' j : ℕ, if (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ w then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0) ≤ w := by
  by_cases hex : ∃ j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ w
  · classical
    let j₀ := Nat.find hex
    have hj₀ : (2 : ℝ≥0∞)⁻¹ ^ (j₀ + 1) ≤ w := Nat.find_spec hex
    have hsplit :
        (∑' j : ℕ, if (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ w then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0) ≤
        ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j₀ + m + 2) := by
      have h1 : ∀ j : ℕ,
          (if (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ w then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0) ≤
          if j₀ ≤ j then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0 := fun j ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact (Nat.find_min hex (Nat.lt_of_not_ge h2) h1).elim
        · exact zero_le
        · exact le_rfl
      refine (tsum_le_tsum h1).trans_eq ?_
      have hsub : Function.support
          (fun j : ℕ ↦ if j₀ ≤ j then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0) ⊆
          Set.range (fun m : ℕ ↦ j₀ + m) := by
        intro j hj
        rw [Function.mem_support] at hj
        have hle : j₀ ≤ j := by by_contra hnot; simp [hnot] at hj
        exact ⟨j - j₀, Nat.add_sub_cancel' hle⟩
      rw [← (add_right_injective j₀).tsum_eq hsub]
      exact tsum_congr fun m ↦ by simp
    have hgeom : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j₀ + m + 2)) = (2 : ℝ≥0∞)⁻¹ ^ (j₀ + 1) := by
      have hrew : (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j₀ + m + 2)) =
          fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j₀ + 2) * (2 : ℝ≥0∞)⁻¹ ^ m := funext fun m ↦ by
        rw [← pow_add, show j₀ + 2 + m = j₀ + m + 2 by omega]
      rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_succ, mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    exact hsplit.trans (hgeom.trans_le hj₀)
  · have hzero : ∀ j : ℕ,
        (if (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ w then (2 : ℝ≥0∞)⁻¹ ^ (j + 2) else 0) = 0 := fun j ↦
      ite_eq_right_iff.mpr fun h ↦ (hex ⟨j, h⟩).elim
    simp [hzero]

/-- **Relativized Pair-Weight Upper Bound**: there exists a uniform constant `c₁ : ℕ` independent
of `A` and `u` such that $P^A(u) \le 2^{-(K^A(u) - c_1)}$. -/
theorem exists_oraclePairWeight_le_two_inv_pow :
    ∃ c₁ : ℕ, ∀ (A : Set ℕ) (u : List Bool),
      oraclePairWeight A u ≤ (2 : ℝ≥0∞)⁻¹ ^ (oraclePrefixComplexity A u - c₁) := by
  have hbound : Primrec₂ (fun (_ : List Bool) (r : ℕ) ↦ r.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂
  obtain ⟨c₀, hc₀⟩ := exists_oraclePrefixComplexityCond_le_of_primrec_kraft_local
    primrec_reqWeightA hbound
  refine ⟨c₀ + 2, fun A u ↦ ?_⟩
  have hkraft : (∑' r : ℕ, match reqWeightA ((List.range r.unpair.1).map (A.indicator 1)) [] r with
      | none => (0 : ℝ≥0∞)
      | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) ≤ 1 := by
    let term : ℕ → ℝ≥0∞ := fun r ↦
      match reqWeightA ((List.range r.unpair.1).map (A.indicator 1)) [] r with
      | none => 0
      | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d
    let g : ℕ → List Bool × ℕ := fun r ↦
      ((decode (α := List Bool) r.unpair.2.unpair.2).getD [], r.unpair.2.unpair.1)
    let f : List Bool × ℕ → ℝ≥0∞ := fun uj ↦
      if (2 : ℝ≥0∞)⁻¹ ^ (uj.2 + 1) ≤ oraclePairWeight A uj.1 then
        (2 : ℝ≥0∞)⁻¹ ^ (uj.2 + 2) else 0
    have hterm_spec : ∀ {r : ℕ}, term r ≠ 0 →
        ∃ u' : List Bool, encode u' = r.unpair.2.unpair.2 ∧ g r = (u', r.unpair.2.unpair.1) ∧
          0 < r.unpair.1 ∧
          (2 : ℝ≥0∞)⁻¹ ^ (r.unpair.2.unpair.1 + 1) ≤
            ∑ t ∈ Finset.range r.unpair.1, enumPairTerm A u' t ∧
          ¬ ((2 : ℝ≥0∞)⁻¹ ^ (r.unpair.2.unpair.1 + 1) ≤
            ∑ t ∈ Finset.range (r.unpair.1 - 1), enumPairTerm A u' t) ∧
          term r = (2 : ℝ≥0∞)⁻¹ ^ (r.unpair.2.unpair.1 + 2) := by
      intro r hr
      simp only [term, reqWeightA] at hr ⊢
      cases hd : decode (α := List Bool) r.unpair.2.unpair.2 with
      | none => simp [hd] at hr
      | some u' =>
        simp only [hd, Option.bind_some] at hr ⊢
        by_cases hcond : encode u' = r.unpair.2.unpair.2 ∧ 0 < r.unpair.1 ∧
            weightGe ((List.range r.unpair.1).map (A.indicator 1)) u'
              r.unpair.2.unpair.1 r.unpair.1 = true ∧
            ¬ weightGe ((List.range r.unpair.1).map (A.indicator 1)) u'
              r.unpair.2.unpair.1 (r.unpair.1 - 1) = true
        · rcases hcond with ⟨henc, hpos, hge, hlt⟩
          refine ⟨u', henc, by simp [g, hd], hpos,
            (weightGe_range_map_iff A u' _ _ _ le_rfl).mp hge,
            fun h ↦ hlt ((weightGe_range_map_iff A u' _ _ _ (Nat.sub_le _ _)).mpr h),
            by simp [henc, hpos, hge, hlt]⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim] at hr
          exact (hr rfl).elim
    have hinj : Set.InjOn g (Function.support term) := by
      intro r₁ hr₁ r₂ hr₂ hgeq
      rcases hterm_spec (Function.mem_support.mp hr₁) with ⟨u₁, henc₁, hg₁, _, hge₁, hlt₁, _⟩
      rcases hterm_spec (Function.mem_support.mp hr₂) with ⟨u₂, henc₂, hg₂, _, hge₂, hlt₂, _⟩
      rw [hg₁, hg₂, Prod.mk.injEq] at hgeq
      rcases hgeq with ⟨rfl, hj⟩
      have hN : r₁.unpair.1 = r₂.unpair.1 := by
        rcases lt_trichotomy r₁.unpair.1 r₂.unpair.1 with h12 | heq | h21
        · exact (hlt₂ (hj ▸ hge₁.trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))).elim
        · exact heq
        · exact (hlt₁ (hj.symm ▸ hge₂.trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))).elim
      have h2 : r₁.unpair.2 = r₂.unpair.2 := by
        rw [← Nat.pair_unpair r₁.unpair.2, ← Nat.pair_unpair r₂.unpair.2, hj, ← henc₁, ← henc₂]
      rw [← Nat.pair_unpair r₁, ← Nat.pair_unpair r₂, hN, h2]
    have hle_f : ∀ r ∈ Function.support term, term r ≤ f (g r) := by
      intro r hr
      rcases hterm_spec (Function.mem_support.mp hr) with ⟨u', _, hg, _, hge, _, ht_eq⟩
      have hw : (2 : ℝ≥0∞)⁻¹ ^ (r.unpair.2.unpair.1 + 1) ≤ oraclePairWeight A u' := by
        rw [← tsum_enumPairTerm_eq_oraclePairWeight]
        exact hge.trans (sum_le_tsum _)
      simp [f, hg, hw, ht_eq]
    have hstep1 : (∑' r : ℕ, term r) ≤ ∑' uj : List Bool × ℕ, f uj := by
      rw [← tsum_subtype_eq_of_support_subset (s := Function.support term) subset_rfl]
      refine (tsum_le_tsum fun r : Function.support term ↦ hle_f r.1 r.2).trans ?_
      exact tsum_comp_le_tsum_of_injective (fun a b h ↦ Subtype.ext (hinj a.2 b.2 h)) f
    have hstep2 : (∑' uj : List Bool × ℕ, f uj) ≤ ∑' u' : List Bool, oraclePairWeight A u' := by
      rw [tsum_prod']
      exact tsum_le_tsum fun u' ↦ tsum_two_inv_pow_ge_le (oraclePairWeight A u')
    exact hstep1.trans (hstep2.trans (tsum_oraclePairWeight_le_one A))
  by_cases hsmall : oraclePrefixComplexity A u ≤ c₀ + 2
  · rw [Nat.sub_eq_zero_of_le hsmall, pow_zero]
    exact (le_tsum _ u).trans (tsum_oraclePairWeight_le_one A)
  · push Not at hsmall
    let j := oraclePrefixComplexity A u - (c₀ + 3)
    have hj_succ : j + 1 = oraclePrefixComplexity A u - (c₀ + 2) := by omega
    rw [← hj_succ]
    by_contra hgt
    push Not at hgt
    rw [← tsum_enumPairTerm_eq_oraclePairWeight, ENNReal.tsum_eq_iSup_nat] at hgt
    rcases lt_iSup_iff.mp hgt with ⟨N₀, hN₀⟩
    have hexN : ∃ N, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ ∑ t ∈ Finset.range N, enumPairTerm A u t :=
      ⟨N₀, hN₀.le⟩
    classical
    let N := Nat.find hexN
    have hN_ge : (2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤ ∑ t ∈ Finset.range N, enumPairTerm A u t :=
      Nat.find_spec hexN
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Finset.range_zero, Finset.sum_empty] at hN_ge
      exact not_le_of_gt (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _) hN_ge
    have hN_prev : ¬ ((2 : ℝ≥0∞)⁻¹ ^ (j + 1) ≤
        ∑ t ∈ Finset.range (N - 1), enumPairTerm A u t) := Nat.find_min hexN (by omega)
    let r := Nat.pair N (Nat.pair j (encode u))
    have hreq_r : reqWeightA ((List.range r.unpair.1).map (A.indicator 1)) [] r =
        some (j + 2, u) := by
      have hge_b : weightGe ((List.range N).map (A.indicator 1)) u j N = true :=
        (weightGe_range_map_iff A u j N N le_rfl).mpr hN_ge
      have hlt_b : ¬ weightGe ((List.range N).map (A.indicator 1)) u j (N - 1) = true :=
        fun hb ↦ hN_prev ((weightGe_range_map_iff A u j (N - 1) N (Nat.sub_le _ _)).mp hb)
      simp [r, reqWeightA, hN_pos, hge_b, hlt_b]
    have hle := hc₀ A [] hkraft r (j + 2) u hreq_r
    rw [oraclePrefixComplexityCond_nil] at hle
    omega

private def reqCondB (c₁ : ℕ) (L : List ℕ) (y : List Bool) (t : ℕ) : Option (ℕ × List Bool) :=
  (unpairStrings y).bind fun uk ↦
    (enumUnivPair L t).bind fun puv ↦
      if puv.2.1 = uk.1 then some (puv.1.length + c₁ - uk.2.length, puv.2.2) else none

private lemma primrec_reqCondB (c₁ : ℕ) :
    Primrec (fun q : List ℕ × List Bool × ℕ ↦ reqCondB c₁ q.1 q.2.1 q.2.2) := by
  have hunp : Primrec (fun q : List ℕ × List Bool × ℕ ↦ unpairStrings q.2.1) :=
    primrec_unpairStrings.comp (Primrec.fst.comp Primrec.snd)
  have henum : Primrec (fun a : (List ℕ × List Bool × ℕ) × (List Bool × List Bool) ↦
      enumUnivPair a.1.1 a.1.2.2) :=
    primrec_enumUnivPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hinner : Primrec₂ (fun (a : (List ℕ × List Bool × ℕ) × (List Bool × List Bool))
      (puv : List Bool × List Bool × List Bool) ↦
      if puv.2.1 = a.2.1 then some (puv.1.length + c₁ - a.2.2.length, puv.2.2) else none) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp <|
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.const c₁))
          (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none)
  exact Primrec.option_bind hunp (Primrec.option_bind henum hinner)

private lemma two_inv_pow_le_iff_le {a b : ℕ} :
    (2 : ℝ≥0∞)⁻¹ ^ a ≤ (2 : ℝ≥0∞)⁻¹ ^ b ↔ b ≤ a := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le,
    Nat.pow_le_pow_iff_right (by omega : 1 < 2)]

/-- **Exact Relativized Prefix Symmetry of Information (Conditioned on $K^A(u)$)**:
there exists a uniform constant `c : ℕ` independent of `A`, `u`, and `v` such that
$K^A(u) + K^A(v \mid \langle u, 0^{K^A(u)} \rangle_{\mathrm{sd}})
  \le K^A(\langle u, v \rangle_{\mathrm{sd}}) + c$. -/
theorem add_cond_pair_nat_le_oraclePrefixComplexityPair :
    ∃ c : ℕ, ∀ (A : Set ℕ) (u v : List Bool),
      oraclePrefixComplexity A u +
          oraclePrefixComplexityCond A v
            (pairStrings u (natAsString (oraclePrefixComplexity A u))) ≤
        oraclePrefixComplexityPair A u v + c := by
  obtain ⟨c₁, hc₁⟩ := exists_oraclePairWeight_le_two_inv_pow
  obtain ⟨c₂, hc₂⟩ := exists_oraclePrefixComplexityCond_le_of_primrec_kraft_local
    (primrec_reqCondB c₁) (bound := fun _ t ↦ t) Primrec.snd.to₂
  refine ⟨c₁ + c₂, fun A u v ↦ ?_⟩
  let k := oraclePrefixComplexity A u
  let y := pairStrings u (natAsString k)
  have hle_len : ∀ p v', pairStrings u v' ∈ univOraclePrefixMachine A p [] → k ≤ p.length + c₁ := by
    intro p v' hp
    have h2 : k - c₁ ≤ p.length :=
      two_inv_pow_le_iff_le.mp ((two_inv_pow_le_oraclePairWeight hp).trans (hc₁ A u))
    omega
  have hkraft : (∑' t : ℕ, match reqCondB c₁ ((List.range t).map (A.indicator 1)) y t with
      | none => (0 : ℝ≥0∞)
      | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) ≤ 1 := by
    have hrew : ∀ t : ℕ,
        (match reqCondB c₁ ((List.range t).map (A.indicator 1)) y t with
          | none => (0 : ℝ≥0∞)
          | some (d, _) => (2 : ℝ≥0∞)⁻¹ ^ d) =
        (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ c₁ * enumPairTerm A u t := fun t ↦ by
      simp only [reqCondB, y, unpairStrings_pairStrings, Option.bind_some, length_natAsString,
        enumUnivPair_range_map_of_le A le_rfl, enumPairTerm]
      cases h : oracleEnumUnivPair A t with
      | none => simp
      | some puv =>
        rcases puv with ⟨p, u', v'⟩
        simp only [Option.bind_some]
        by_cases hu : u' = u
        · subst hu
          simp only [↓reduceIte]
          have hk_le : k ≤ p.length + c₁ := hle_len p v' (oracleEnumUnivPair_sound h)
          have hadd : p.length + c₁ - k + k = p.length + c₁ := by omega
          symm
          calc (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ c₁ * (2 : ℝ≥0∞)⁻¹ ^ p.length
              = (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ (p.length + c₁) := by
                rw [mul_assoc, ← pow_add, add_comm c₁ p.length]
            _ = (2 : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞)⁻¹ ^ (p.length + c₁ - k) * (2 : ℝ≥0∞)⁻¹ ^ k) := by
                rw [← pow_add, hadd]
            _ = (2 : ℝ≥0∞)⁻¹ ^ (p.length + c₁ - k) := by
                rw [mul_left_comm, ← mul_pow,
                  ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
        · simp [hu]
    simp_rw [hrew, ENNReal.tsum_mul_left, tsum_enumPairTerm_eq_oraclePairWeight]
    have hpw := hc₁ A u
    by_cases hkc : k ≤ c₁
    · have hpow : (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ c₁ ≤ 1 := by
        have hsplit : (2 : ℝ≥0∞)⁻¹ ^ c₁ = (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ (c₁ - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hkc]
        rw [hsplit, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
        exact (pow_le_pow_left' (ENNReal.inv_le_one.mpr one_le_two) _).trans_eq (one_pow _)
      have hpw1 : oraclePairWeight A u ≤ 1 :=
        (le_tsum _ u).trans (tsum_oraclePairWeight_le_one A)
      exact (mul_le_mul' hpow hpw1).trans_eq (mul_one _)
    · push Not at hkc
      have hsplit : (2 : ℝ≥0∞) ^ k = (2 : ℝ≥0∞) ^ c₁ * (2 : ℝ≥0∞) ^ (k - c₁) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hkc)]
      have hpow : (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ c₁ = (2 : ℝ≥0∞) ^ (k - c₁) := by
        rw [hsplit, mul_right_comm, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      rw [hpow]
      calc (2 : ℝ≥0∞) ^ (k - c₁) * oraclePairWeight A u
          ≤ (2 : ℝ≥0∞) ^ (k - c₁) * (2 : ℝ≥0∞)⁻¹ ^ (k - c₁) := mul_le_mul_right hpw _
        _ = 1 := by
            rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A (pairStrings u v) []
  obtain ⟨t, ht⟩ := exists_oracleEnumUnivPair_of_mem hp
  have hreq_t : reqCondB c₁ ((List.range t).map (A.indicator 1)) y t =
      some (p.length + c₁ - k, v) := by
    simp [reqCondB, y, enumUnivPair_range_map_of_le A le_rfl, ht]
  have hcond := hc₂ A y hkraft t (p.length + c₁ - k) v hreq_t
  have hk_le : k ≤ p.length + c₁ := hle_len p v hp
  dsimp only [k, y] at hcond hk_le
  rw [hlen, oraclePrefixComplexityCond_nil, ← oraclePrefixComplexityPair_def] at hcond hk_le
  omega

/-- **Relativized Prefix Symmetry of Information (Lower Chain-Rule Bound)**:
there exist uniform constants `c₁ c₀ : ℕ` independent of `A`, `u`, and `v` such that
$K^A(u) + K^A(v \mid u) \le K^A(\langle u, v \rangle_{\mathrm{sd}})
  + c_1 \lfloor \log_2(K^A(u) + 2) \rfloor + c_0$. -/
theorem add_le_oraclePrefixComplexityPair_add_log2 :
    ∃ c₁ c₀ : ℕ, ∀ (A : Set ℕ) (u v : List Bool),
      oraclePrefixComplexity A u + oraclePrefixComplexityCond A v u ≤
        oraclePrefixComplexityPair A u v +
          c₁ * Nat.log2 (oraclePrefixComplexity A u + 2) + c₀ := by
  obtain ⟨c_sym, hsym⟩ := add_cond_pair_nat_le_oraclePrefixComplexityPair
  obtain ⟨c_drop, hdrop⟩ := oraclePrefixComplexityCond_le_cond_pair_nat
  refine ⟨2, c_sym + c_drop, fun A u v ↦ ?_⟩
  have h1 := hsym A u v
  have h2 := hdrop A v u (oraclePrefixComplexity A u)
  omega

/-- **Two-Sided Relativized Prefix Symmetry of Information**:
there exist uniform constants `c₁ c₀ : ℕ` independent of `A`, `u`, and `v` such that
$\bigl|K^A(\langle u, v \rangle_{\mathrm{sd}}) - (K^A(u) + K^A(v \mid u))\bigr|
  \le c_1 \lfloor \log_2(K^A(u) + 2) \rfloor + c_0$. -/
theorem abs_oraclePrefixComplexityPair_sub_add_le_log2 :
    ∃ c₁ c₀ : ℕ, ∀ (A : Set ℕ) (u v : List Bool),
      |(oraclePrefixComplexityPair A u v : ℤ) -
          ((oraclePrefixComplexity A u : ℤ) + (oraclePrefixComplexityCond A v u : ℤ))| ≤
        (c₁ : ℤ) * (Nat.log2 (oraclePrefixComplexity A u + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c_up, hup⟩ := oraclePrefixComplexityPair_le_add
  obtain ⟨c₁, c₀, hlow⟩ := add_le_oraclePrefixComplexityPair_add_log2
  refine ⟨c₁, max c_up c₀, fun A u v ↦ ?_⟩
  have h1 := hup A u v
  have h2 := hlow A u v
  have hle_up : c_up ≤ max c_up c₀ := le_max_left _ _
  have hle_low : c₀ ≤ max c_up c₀ := le_max_right _ _
  rw [abs_le]
  constructor <;> omega

end RelativizedSymmetryOfInformation

end Computability
