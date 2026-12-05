module

public import PaperLib.Computability.Complexity.ExactThreeCover.Reduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness of X3C

Establishes deterministic polynomial-time computability of the Garey–Johnson reduction
`Computability.threeSATToExactThreeCover` under `(encodeThreeSAT, encodeExactThreeCover)`, and
derives unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness for both
`Computability.canonicalExactThreeCoverLanguage` and `Computability.exactThreeCoverLanguage`.

## Main declarations

- `Computability.computableInPolyTime_threeSATToExactThreeCover`
- `Computability.polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover`
- `Computability.polyTimeManyOneReducible_threeSAT_exactThreeCover`
- `Computability.isNPHard_canonicalExactThreeCover`
- `Computability.isNPHard_exactThreeCover`
- `Computability.canonicalExactThreeCoverLanguage_isNPComplete`
- `Computability.exactThreeCoverLanguage_isNPComplete`
-/

@[expose] public section

namespace Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

private def encTriple (a b c : ℕ) : List Bool :=
  encodeUnaryNat a ++ (encodeUnaryNat b ++ encodeUnaryNat c)

private lemma pencTriple {α αΓ : Type} {ea : α → List αΓ} {a b c : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b)
    (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encTriple (a x) (b x) (c x)) :=
  papp (ha.comp computableInPolyTime_encodeUnaryNat)
    (papp (hb.comp computableInPolyTime_encodeUnaryNat)
      (hc.comp computableInPolyTime_encodeUnaryNat))

private lemma encodeExactThreeCover_nonEmptyReduction (Φ : ThreeSATInstance) :
    encodeExactThreeCover ⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ =
      encodeUnaryNat (18 * (Φ.numVars * Φ.clauses.length)) ++
        ((List.range Φ.clauses.length).flatMap fun j ↦
          encTriple (clIdx j 0) (clIdx j 1)
            (litIdx Φ.numVars Φ.clauses.length (clauseLit1Var Φ j) (3 * j)
              (if clauseLit1Pol Φ j then 1 else 0)) ++
          encTriple (clIdx j 0) (clIdx j 1)
            (litIdx Φ.numVars Φ.clauses.length (clauseLit2Var Φ j) (3 * j + 1)
              (if clauseLit2Pol Φ j then 1 else 0)) ++
          encTriple (clIdx j 0) (clIdx j 1)
            (litIdx Φ.numVars Φ.clauses.length (clauseLit3Var Φ j) (3 * j + 2)
              (if clauseLit3Pol Φ j then 1 else 0))) ++
        ((List.range (3 * (Φ.numVars * Φ.clauses.length))).flatMap fun idx ↦
          let i := idx / (3 * Φ.clauses.length)
          let k := idx % (3 * Φ.clauses.length)
          let t1 := encTriple (hubIdx Φ.clauses.length i k)
            (linkIdx Φ.numVars Φ.clauses.length i k)
            (litIdx Φ.numVars Φ.clauses.length i k 0)
          let t2 := encTriple (hubIdx Φ.clauses.length i k)
            (linkIdx Φ.numVars Φ.clauses.length i ((k + 1) % (3 * Φ.clauses.length)))
            (litIdx Φ.numVars Φ.clauses.length i k 1)
          if k + 1 < 3 * Φ.clauses.length then t1 ++ t2 else t2 ++ t1) ++
        ((List.range (6 * (Φ.numVars * Φ.clauses.length))).flatMap fun u ↦
          (List.range ((3 * Φ.numVars - 1) * Φ.clauses.length)).flatMap fun s ↦
            encTriple (2 * Φ.clauses.length + 6 * (Φ.numVars * Φ.clauses.length) + u)
              (gbIdx Φ.numVars Φ.clauses.length s 0)
              (gbIdx Φ.numVars Φ.clauses.length s 1)) := by
  rw [encodeExactThreeCover_def, threeSATReductionTriples_def]
  simp only [List.flatMap_append, List.append_assoc]
  congr 1; congr 1
  · rw [List.flatMap_assoc]
    refine List.flatMap_congr fun j _ ↦ ?_
    simp only [clauseTriple_def, clauseSlotVar_def, clauseSlotPol_def, encTriple,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      Nat.add_zero, Nat.reduceEqDiff, ↓reduceIte]
  · congr 1
    · rw [List.flatMap_assoc]
      refine List.flatMap_congr fun idx _ ↦ ?_
      rw [varPairTriples_def]
      split_ifs <;>
        simp only [varTrueTriple_def, varFalseTriple_def, encTriple,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    · rw [List.flatMap_assoc]
      refine List.flatMap_congr fun u _ ↦ ?_
      rw [List.flatMap_map]
      refine List.flatMap_congr fun s _ ↦ ?_
      simp only [garbageTriple_def, encTriple]

/-- `threeSATToExactThreeCover` is computable in polynomial time under
`(encodeThreeSAT, encodeExactThreeCover)`. -/
theorem computableInPolyTime_threeSATToExactThreeCover :
    ComputableInPolyTime encodeThreeSAT encodeExactThreeCover threeSATToExactThreeCover := by
  let encP := encodeProdList encodeThreeSAT unaryUnit
  let encU := encodeProdList encP unaryUnit
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hnm := pmul hn hm
  have hhdr := (pmul (pnat 18) hnm).comp computableInPolyTime_encodeUnaryNat
  have hnP : ComputableInPolyTime encP unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.1.numVars) :=
    pfst.comp hn
  have hmP : ComputableInPolyTime encP unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ p.1.clauses.length) := pfst.comp hm
  have hnmP := pmul hnP hmP
  have psndP := computableInPolyTime_snd encodeThreeSAT unaryUnit
  have psndU := computableInPolyTime_snd encP unaryUnit
  have litExpr {v k b : ThreeSATInstance × ℕ → ℕ}
      (hv : ComputableInPolyTime encP unaryUnit v)
      (hk : ComputableInPolyTime encP unaryUnit k)
      (hb : ComputableInPolyTime encP unaryUnit b) :
      ComputableInPolyTime encP unaryUnit
        (fun p ↦ litIdx p.1.numVars p.1.clauses.length (v p) (k p) (b p)) :=
    padd (padd (padd (pmul (pnat 2) hmP) (pmul (pnat 6) hnmP))
      (pmul (pnat 2) (padd (pmul hnP hk) hv))) hb
  have hcl0 := pmul (pnat 2) psndP
  have hcl1 := padd hcl0 (pnat 1)
  have hb1 := ComputableInPolyTime.ite computableInPolyTime_clauseLit1Pol (pnat 1) (pnat 0)
  have hb2 := ComputableInPolyTime.ite computableInPolyTime_clauseLit2Pol (pnat 1) (pnat 0)
  have hb3 := ComputableInPolyTime.ite computableInPolyTime_clauseLit3Pol (pnat 1) (pnat 0)
  have hc0 := pencTriple hcl0 hcl1
    (litExpr computableInPolyTime_clauseLit1Var (pmul (pnat 3) psndP) hb1)
  have hc1 := pencTriple hcl0 hcl1
    (litExpr computableInPolyTime_clauseLit2Var (padd (pmul (pnat 3) psndP) (pnat 1)) hb2)
  have hc2 := pencTriple hcl0 hcl1
    (litExpr computableInPolyTime_clauseLit3Var (padd (pmul (pnat 3) psndP) (pnat 2)) hb3)
  have hclauses := hm.build_flatMap_bool (papp (papp hc0 hc1) hc2)
  have h3mP := pmul (pnat 3) hmP
  have hi := pdiv psndP h3mP
  have hk := pmod psndP h3mP
  have hhub := padd (pmul (pnat 2) hmP) (padd (pmul h3mP hi) hk)
  have hlink1 := padd (padd (pmul (pnat 2) hmP) (pmul (pnat 3) hnmP)) (padd (pmul h3mP hi) hk)
  have hkNext := pmod (padd hk (pnat 1)) h3mP
  have hlink2 := padd (padd (pmul (pnat 2) hmP) (pmul (pnat 3) hnmP)) (padd (pmul h3mP hi) hkNext)
  have ht1 := pencTriple hhub hlink1 (litExpr hi hk (pnat 0))
  have ht2 := pencTriple hhub hlink2 (litExpr hi hk (pnat 1))
  have hvars := (pmul (pnat 3) hnm).build_flatMap_bool
    (ComputableInPolyTime.ite (plt (padd hk (pnat 1)) h3mP) (papp ht1 ht2) (papp ht2 ht1))
  have hmU : ComputableInPolyTime encU unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1.clauses.length) := pfst.comp hmP
  have hnmU : ComputableInPolyTime encU unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1.numVars * q.1.1.clauses.length) :=
    pfst.comp hnmP
  have huU : ComputableInPolyTime encU unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psndP
  have hga1 := padd (padd (pmul (pnat 2) hmU) (pmul (pnat 6) hnmU)) huU
  have hgbBase := padd (padd (pmul (pnat 2) hmU) (pmul (pnat 12) hnmU)) (pmul (pnat 2) psndU)
  have hinner := (pmul (psub (pmul (pnat 3) hnP) (pnat 1)) hmP).build_flatMap_bool
    (pencTriple hga1 hgbBase (padd hgbBase (pnat 1)))
  have hgarbage := (pmul (pnat 6) hnm).build_flatMap_bool hinner
  have hnonempty := papp (papp (papp hhdr hclauses) hvars) hgarbage
  have hisZero := peq hm (pnat 0)
  refine (ComputableInPolyTime.ite hisZero
    (pconst (eb := id) (encodeExactThreeCover ⟨0, []⟩)) hnonempty).of_encode_eq fun Φ ↦ ?_
  by_cases hm0 : Φ.clauses.length = 0
  · simp [hm0]
  · rw [threeSATToExactThreeCover_of_clauses_pos hm0, encodeExactThreeCover_nonEmptyReduction]
    simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, clIdx_def, hubIdx_def,
      linkIdx_def, litIdx_def, gbIdx_def, List.append_assoc, Nat.add_zero,
      decide_eq_true_eq, Function.comp_apply]

/-- `threeSATLanguage` is polynomial-time many-one reducible to
`canonicalExactThreeCoverLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover :
    PolyTimeManyOneReducible encodeThreeSAT encodeExactThreeCover
      threeSATLanguage canonicalExactThreeCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToExactThreeCover, computableInPolyTime_threeSATToExactThreeCover,
      fun Φ ↦ (threeSATToExactThreeCover_mem_iff Φ).symm⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to `exactThreeCoverLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_exactThreeCover :
    PolyTimeManyOneReducible encodeThreeSAT encodeExactThreeCover
      threeSATLanguage exactThreeCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToExactThreeCover, computableInPolyTime_threeSATToExactThreeCover,
      fun Φ ↦ (threeSATToExactThreeCover_mem_exact_iff Φ).symm⟩

/-- `canonicalExactThreeCoverLanguage` is $\mathrm{NP}$-hard. -/
theorem isNPHard_canonicalExactThreeCover :
    IsNPHard encodeExactThreeCover canonicalExactThreeCoverLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover

/-- `exactThreeCoverLanguage` is $\mathrm{NP}$-hard. -/
theorem isNPHard_exactThreeCover :
    IsNPHard encodeExactThreeCover exactThreeCoverLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_exactThreeCover

/-- `canonicalExactThreeCoverLanguage` is $\mathrm{NP}$-complete. -/
theorem canonicalExactThreeCoverLanguage_isNPComplete :
    IsNPComplete encodeExactThreeCover canonicalExactThreeCoverLanguage :=
  IsNPComplete.of_threeSAT_reducible canonicalExactThreeCoverLanguage_inNP
    polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover

/-- `exactThreeCoverLanguage` is $\mathrm{NP}$-complete. -/
theorem exactThreeCoverLanguage_isNPComplete :
    IsNPComplete encodeExactThreeCover exactThreeCoverLanguage :=
  IsNPComplete.of_threeSAT_reducible exactThreeCoverLanguage_inNP
    polyTimeManyOneReducible_threeSAT_exactThreeCover

end Computability
