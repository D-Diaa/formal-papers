module

public import PaperLib.Combinatorics.MixedMetricDimension.GadgetCompleteness
public import PaperLib.Combinatorics.MixedMetricDimension.PolyTimeVerification

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Completeness and Search Hardness of Mixed Metric Dimension

This module establishes linear-size 3-SAT regularization (`Computability.normalizeThreeSAT`), the
polynomial-time Karp reduction `Computability.threeSATToMixedMetricDim`, unconditional
$\mathrm{NP}$-completeness of `Computability.mixedMetricDimLanguage` and
`Computability.connectedMixedMetricDimLanguage`, the $\mathrm{P} = \mathrm{NP}$ collapse
equivalence, and the polynomial-time Turing equivalence between computing `mixedMetricDim` on
connected graphs and deciding `mixedMetricDimLanguage`.

## Main declarations

* `Computability.normalizeThreeSAT`, `Computability.isSatisfiable_normalizeThreeSAT_iff`,
  `Computability.mdimEveryVarOccurs_normalizeThreeSAT`,
  `Computability.mdimClauseConsistent_normalizeThreeSAT`.
* `Computability.threeSATToMixedMetricDim`, `Computability.threeSATToMixedMetricDim_mem_iff`,
  `Computability.computableInPolyTime_threeSATToMixedMetricDim`,
  `Computability.polyTimeManyOneReducible_threeSAT_mixedMetricDim`,
  `Computability.mixedMetricDimLanguage_isNPHard`,
  `Computability.mixedMetricDimLanguage_isNPComplete`,
  `Computability.connectedMixedMetricDimLanguage_isNPHard`,
  `Computability.connectedMixedMetricDimLanguage_isNPComplete`,
  `Computability.inP_mixedMetricDimLanguage_iff_eq`.
* `Computability.inP_mixedMetricDimLanguage_of_computableInPolyTime_search`,
  `Computability.exists_computableInPolyTime_mixedMetricDim_connected_iff_inP`.
-/

public section

namespace Computability

section LocalCombinators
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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma count_range_lt_of_le : ∀ (n d : ℕ), d ≤ n →
    ((List.range n).filter (fun k ↦ decide (k < d))).length = d
  | 0, d, hd => by simp [Nat.eq_zero_of_le_zero hd]
  | n + 1, d, hd => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.of_le_succ hd with hle | rfl
    · have hfalse : decide (n < d) = false := decide_eq_false (by omega)
      simp [hfalse, count_range_lt_of_le n d hle]
    · have hall : (List.range n).filter (fun k ↦ decide (k < n + 1)) = List.range n :=
        List.filter_eq_self.mpr fun k hk ↦
          decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hk))
      rw [hall]
      simp

/-! ### 3. Linear-Size 3-SAT Regularization and Polynomial-Time Karp Reduction -/

section NormalizationAndReduction

private def clauseIsTaut {n : ℕ} (c : ThreeSATClause n) : Bool :=
  (decide (c.1.1.1 = c.2.1.1.1) && !(c.1.2 == c.2.1.2)) ||
  (decide (c.1.1.1 = c.2.2.1.1) && !(c.1.2 == c.2.2.2)) ||
  (decide (c.2.1.1.1 = c.2.2.1.1) && !(c.2.1.2 == c.2.2.2))

private def normalizeClauses (Φ : ThreeSATInstance) : List (ThreeSATClause (Φ.numVars + 1)) :=
  let z : Fin (Φ.numVars + 1) := ⟨Φ.numVars, Nat.lt_succ_self Φ.numVars⟩
  ((z, false), (z, false), (z, false)) ::
    (((List.finRange Φ.numVars).map fun i ↦
        ((i.castSucc, true), (z, false), (z, false))) ++
      (Φ.clauses.map fun c ↦
        if clauseIsTaut c then
          ((z, false), (z, false), (z, false))
        else
          ((c.1.1.castSucc, c.1.2), (c.2.1.1.castSucc, c.2.1.2),
            (c.2.2.1.castSucc, c.2.2.2))))

@[simp]
private lemma length_normalizeClauses (Φ : ThreeSATInstance) :
    (normalizeClauses Φ).length = 1 + Φ.numVars + Φ.clauses.length := by
  simp only [normalizeClauses, List.length_cons, List.length_append, List.length_map,
    List.length_finRange]
  omega

private lemma getElem_normalizeClauses (Φ : ThreeSATInstance) {k : ℕ}
    (hk : k < (normalizeClauses Φ).length) :
    (normalizeClauses Φ)[k]'hk =
      let z : Fin (Φ.numVars + 1) := ⟨Φ.numVars, Nat.lt_succ_self Φ.numVars⟩
      if hk0 : k = 0 then
        ((z, false), (z, false), (z, false))
      else if hkn : k < 1 + Φ.numVars then
        let i : Fin Φ.numVars := ⟨k - 1, by
          have := hk.trans_eq (length_normalizeClauses Φ); omega⟩
        ((i.castSucc, true), (z, false), (z, false))
      else
        let c := Φ.clauses[k - (1 + Φ.numVars)]'(by
          have := hk.trans_eq (length_normalizeClauses Φ); omega)
        if clauseIsTaut c then
          ((z, false), (z, false), (z, false))
        else
          ((c.1.1.castSucc, c.1.2), (c.2.1.1.castSucc, c.2.1.2),
            (c.2.2.1.castSucc, c.2.2.2)) := by
  have hk_len : k < 1 + Φ.numVars + Φ.clauses.length :=
    hk.trans_eq (length_normalizeClauses Φ)
  cases k with
  | zero => rfl
  | succ m =>
    have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [normalizeClauses, List.getElem_cons_succ, hm0, ↓reduceDIte]
    by_cases hmn : m + 1 < 1 + Φ.numVars
    · simp only [hmn, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    · simp only [hmn, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.length_map, List.length_finRange,
        show m - Φ.numVars = m + 1 - (1 + Φ.numVars) by omega]

private lemma pair_beq_eq_true_iff {α : Type*} [DecidableEq α] (a c : α) (b d : Bool) :
    ((a, b) == (c, d)) = true ↔ a = c ∧ b = d := by
  change (a == c && b == d) = true ↔ a = c ∧ b = d
  simp

private lemma bool_eq_or_eq_of_ne {x b₁ b₂ : Bool} (hne : b₁ ≠ b₂) : x = b₁ ∨ x = b₂ := by
  cases x <;> cases b₁ <;> cases b₂ <;> simp_all

/-- Linear-size 3-SAT normalization introducing one fresh false-pinned variable `z = n` and
producing `1 + n + m` clauses so that `1 ≤ clauses.length`, `SimpleGraph.mdimEveryVarOccurs`, and
`SimpleGraph.mdimClauseConsistent` all hold unconditionally while preserving `IsSatisfiable`. -/
def normalizeThreeSAT (Φ : ThreeSATInstance) : ThreeSATInstance :=
  ⟨Φ.numVars + 1, normalizeClauses Φ⟩

/-- `(normalizeThreeSAT Φ).numVars = Φ.numVars + 1`. -/
@[simp]
theorem normalizeThreeSAT_numVars (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).numVars = Φ.numVars + 1 := by
  rfl

/-- `(normalizeThreeSAT Φ).clauses.length = 1 + Φ.numVars + Φ.clauses.length`. -/
@[simp]
theorem normalizeThreeSAT_clauses_length (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).clauses.length = 1 + Φ.numVars + Φ.clauses.length := by
  exact length_normalizeClauses Φ

/-- `Computability.normalizeThreeSAT` preserves satisfiability unconditionally. -/
theorem isSatisfiable_normalizeThreeSAT_iff (Φ : ThreeSATInstance) :
    (normalizeThreeSAT Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  change (⟨Φ.numVars + 1, normalizeClauses Φ⟩ : ThreeSATInstance).IsSatisfiable ↔
    Φ.IsSatisfiable
  rw [ThreeSATInstance.isSatisfiable_iff, ThreeSATInstance.isSatisfiable_iff]
  dsimp only
  refine ⟨fun ⟨τ', hτ'⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ τ' i.castSucc, fun c hc ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    cases ht : clauseIsTaut (Φ.clauses[k]'hk)
    · have hj_lt : 1 + Φ.numVars + k < (normalizeClauses Φ).length := by
        rw [length_normalizeClauses]; omega
      have hmem := hτ' ((normalizeClauses Φ)[1 + Φ.numVars + k]'hj_lt) (List.getElem_mem _)
      rw [getElem_normalizeClauses Φ hj_lt] at hmem
      have h0 : 1 + Φ.numVars + k ≠ 0 := by omega
      have hn : ¬ (1 + Φ.numVars + k < 1 + Φ.numVars) := by omega
      have hsub : 1 + Φ.numVars + k - (1 + Φ.numVars) = k := by omega
      dsimp only at hmem
      simp only [h0, hn, ↓reduceDIte, hsub, ht, Bool.false_eq_true, ↓reduceIte] at hmem
      rw [ThreeSATClause.satisfies_iff] at hmem ⊢
      exact hmem
    · simp only [clauseIsTaut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne] at ht
      rw [ThreeSATClause.satisfies_iff]
      rcases ht with (⟨hv, hp⟩ | ⟨hv, hp⟩) | ⟨hv, hp⟩
      · rcases bool_eq_or_eq_of_ne hp with h | h
        · exact Or.inl ((congrArg (fun v : Fin Φ.numVars ↦ τ' v.castSucc) (Fin.ext hv)).trans h)
        · exact Or.inr (Or.inl h)
      · rcases bool_eq_or_eq_of_ne hp with h | h
        · exact Or.inl ((congrArg (fun v : Fin Φ.numVars ↦ τ' v.castSucc) (Fin.ext hv)).trans h)
        · exact Or.inr (Or.inr h)
      · rcases bool_eq_or_eq_of_ne hp with h | h
        · exact Or.inr (Or.inl
            ((congrArg (fun v : Fin Φ.numVars ↦ τ' v.castSucc) (Fin.ext hv)).trans h))
        · exact Or.inr (Or.inr h)
  · let τ' : Fin (Φ.numVars + 1) → Bool :=
      fun u ↦ if hu : u.1 < Φ.numVars then τ ⟨u.1, hu⟩ else false
    refine ⟨τ', fun c' hc' ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc'
    rw [getElem_normalizeClauses Φ hidx]
    dsimp only
    have hz_false : τ' ⟨Φ.numVars, Nat.lt_succ_self Φ.numVars⟩ = false := by simp [τ']
    by_cases hj0 : idx = 0
    · simp [hj0, ThreeSATClause.satisfies_iff, hz_false]
    · by_cases hjn : idx < 1 + Φ.numVars
      · simp [hj0, hjn, ThreeSATClause.satisfies_iff, hz_false]
      · simp only [hj0, hjn, ↓reduceDIte]
        split_ifs
        · simp [ThreeSATClause.satisfies_iff, hz_false]
        · have hsub_lt : idx - (1 + Φ.numVars) < Φ.clauses.length := by
            have := hidx.trans_eq (length_normalizeClauses Φ); omega
          have horig := ThreeSATClause.satisfies_iff.mp (hτ _ (List.getElem_mem hsub_lt))
          rw [ThreeSATClause.satisfies_iff]
          simpa [τ', Fin.castSucc_lt_last] using horig

/-- Every variable occurs in `Computability.normalizeThreeSAT Φ`. -/
theorem mdimEveryVarOccurs_normalizeThreeSAT (Φ : ThreeSATInstance) :
    SimpleGraph.mdimEveryVarOccurs (normalizeThreeSAT Φ) := by
  change SimpleGraph.mdimEveryVarOccurs ⟨Φ.numVars + 1, normalizeClauses Φ⟩
  rw [SimpleGraph.mdimEveryVarOccurs_def]
  dsimp only
  intro u
  have hu2 : u.1 < Φ.numVars + 1 := u.2
  by_cases hun : u.1 < Φ.numVars
  · have hj_lt : 1 + u.1 < (normalizeClauses Φ).length := by
      rw [length_normalizeClauses]; omega
    refine ⟨⟨1 + u.1, hj_lt⟩, Or.inl ?_⟩
    rw [SimpleGraph.mdimClauseHasLit_def]
    dsimp only
    rw [getElem_normalizeClauses Φ hj_lt]
    dsimp only
    have h0 : 1 + u.1 ≠ 0 := by omega
    have hn : 1 + u.1 < 1 + Φ.numVars := by omega
    simp only [h0, hn, ↓reduceDIte, Bool.or_eq_true, pair_beq_eq_true_iff]
    exact Or.inl (Or.inl ⟨Fin.ext (by dsimp; omega), trivial⟩)
  · have hueq : u = ⟨Φ.numVars, Nat.lt_succ_self Φ.numVars⟩ := Fin.ext (by dsimp; omega)
    have h0_lt : 0 < (normalizeClauses Φ).length := by
      rw [length_normalizeClauses]; omega
    refine ⟨⟨0, h0_lt⟩, Or.inr ?_⟩
    rw [SimpleGraph.mdimClauseHasLit_def]
    dsimp only
    rw [getElem_normalizeClauses Φ h0_lt]
    simp [hueq]

/-- No clause of `Computability.normalizeThreeSAT Φ` contains complementary literals. -/
theorem mdimClauseConsistent_normalizeThreeSAT (Φ : ThreeSATInstance) :
    SimpleGraph.mdimClauseConsistent (normalizeThreeSAT Φ) := by
  change SimpleGraph.mdimClauseConsistent ⟨Φ.numVars + 1, normalizeClauses Φ⟩
  rw [SimpleGraph.mdimClauseConsistent_def]
  dsimp only
  rintro j u ⟨ht, hf⟩
  rw [SimpleGraph.mdimClauseHasLit_def] at ht hf
  dsimp only at ht hf
  rw [getElem_normalizeClauses Φ j.2] at ht hf
  dsimp only at ht hf
  by_cases hj0 : j.1 = 0
  · simp [hj0] at ht
  · by_cases hjn : j.1 < 1 + Φ.numVars
    · simp only [hj0, hjn, ↓reduceDIte, Bool.or_eq_true, pair_beq_eq_true_iff, Fin.ext_iff,
        Fin.val_castSucc] at ht hf
      rcases ht with (⟨h1, _⟩ | ⟨_, hb⟩) | ⟨_, hb⟩
      · rcases hf with (⟨_, hb⟩ | ⟨h2, _⟩) | ⟨h2, _⟩
        · exact Bool.noConfusion hb
        · omega
        · omega
      · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
    · simp only [hj0, hjn, ↓reduceDIte] at ht hf
      have hj_sub : j.1 - (1 + Φ.numVars) < Φ.clauses.length := by
        have hlt := j.2.trans_eq (length_normalizeClauses Φ); omega
      cases hc_taut : clauseIsTaut (Φ.clauses[j.1 - (1 + Φ.numVars)]'hj_sub)
      · rw [show clauseIsTaut (Φ.clauses[j.1 - (1 + Φ.numVars)]'_) = false from hc_taut] at ht hf
        simp only [Bool.false_eq_true, ↓reduceIte] at ht hf
        simp only [Bool.or_eq_true, pair_beq_eq_true_iff, Fin.ext_iff, Fin.val_castSucc] at ht hf
        simp only [clauseIsTaut, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.not_eq_false', beq_iff_eq] at hc_taut
        rcases hc_taut with ⟨⟨hc12, hc13⟩, hc23⟩
        rcases ht with (⟨hv, hp⟩ | ⟨hv, hp⟩) | ⟨hv, hp⟩ <;>
          rcases hf with (⟨gw, gp⟩ | ⟨gw, gp⟩) | ⟨gw, gp⟩
        · exact Bool.noConfusion (hp.symm.trans gp)
        · exact hc12.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (hp.symm.trans (h.trans gp))
        · exact hc13.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (hp.symm.trans (h.trans gp))
        · exact hc12.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (gp.symm.trans (h.trans hp))
        · exact Bool.noConfusion (hp.symm.trans gp)
        · exact hc23.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (hp.symm.trans (h.trans gp))
        · exact hc13.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (gp.symm.trans (h.trans hp))
        · exact hc23.elim (fun _ ↦ by omega) fun h ↦ Bool.noConfusion (gp.symm.trans (h.trans hp))
        · exact Bool.noConfusion (hp.symm.trans gp)
      · rw [show clauseIsTaut (Φ.clauses[j.1 - (1 + Φ.numVars)]'_) = true from hc_taut] at ht
        simp at ht

private def normHasLitNat (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  if decide (j = 0) then
    decide (i = Φ.numVars) && !pol
  else if decide (j < 1 + Φ.numVars) then
    (decide (i = j - 1) && pol) || (decide (i = Φ.numVars) && !pol)
  else
    let j₀ := j - (1 + Φ.numVars)
    let v1 := clauseLit1Var Φ j₀
    let p1 := clauseLit1Pol Φ j₀
    let v2 := clauseLit2Var Φ j₀
    let p2 := clauseLit2Pol Φ j₀
    let v3 := clauseLit3Var Φ j₀
    let p3 := clauseLit3Pol Φ j₀
    let taut :=
      (decide (v1 = v2) && !(p1 == p2)) ||
      (decide (v1 = v3) && !(p1 == p3)) ||
      (decide (v2 = v3) && !(p2 == p3))
    if taut then
      decide (i = Φ.numVars) && !pol
    else
      (decide (v1 = i) && (p1 == pol)) ||
      (decide (v2 = i) && (p2 == pol)) ||
      (decide (v3 = i) && (p3 == pol))

private lemma normHasLitNat_eq_mdimClauseHasLit (Φ : ThreeSATInstance)
    (j : Fin (normalizeThreeSAT Φ).clauses.length)
    (i : Fin (normalizeThreeSAT Φ).numVars) (pol : Bool) :
    normHasLitNat Φ j.1 i.1 pol =
      SimpleGraph.mdimClauseHasLit (normalizeThreeSAT Φ) j i pol := by
  let j' : Fin (normalizeClauses Φ).length := j
  let i' : Fin (Φ.numVars + 1) := i
  change normHasLitNat Φ j'.1 i'.1 pol =
    SimpleGraph.mdimClauseHasLit ⟨Φ.numVars + 1, normalizeClauses Φ⟩ j' i' pol
  rw [SimpleGraph.mdimClauseHasLit_def]
  dsimp only [normHasLitNat]
  rw [getElem_normalizeClauses Φ j'.2]
  dsimp only
  by_cases hj0 : j'.1 = 0
  · simp only [hj0, decide_true, ↓reduceIte, ↓reduceDIte]
    cases pol
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq, Bool.or_self,
        pair_beq_eq_true_iff, Fin.ext_iff, and_true]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp
  · by_cases hjn : j'.1 < 1 + Φ.numVars
    · simp only [hj0, hjn, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      cases pol
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or, decide_eq_true_eq,
          Bool.or_eq_true, pair_beq_eq_true_iff, Fin.ext_iff, reduceCtorEq, and_false, and_true,
          or_self, false_or]
        exact ⟨Eq.symm, Eq.symm⟩
      · apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false, decide_eq_true_eq,
          Bool.or_eq_true, pair_beq_eq_true_iff, Fin.ext_iff, Fin.val_castSucc, reduceCtorEq,
          and_true, and_false, or_false]
        exact ⟨Eq.symm, Eq.symm⟩
    · simp only [hj0, hjn, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      have hj_sub : j'.1 - (1 + Φ.numVars) < Φ.clauses.length := by
        have hlt := j'.2.trans_eq (length_normalizeClauses Φ); omega
      simp only [clauseLit1Var_of_lt hj_sub, clauseLit1Pol_of_lt hj_sub,
        clauseLit2Var_of_lt hj_sub, clauseLit2Pol_of_lt hj_sub,
        clauseLit3Var_of_lt hj_sub, clauseLit3Pol_of_lt hj_sub]
      change (if clauseIsTaut (Φ.clauses[j'.1 - (1 + Φ.numVars)]'hj_sub) then _ else _) = _
      split_ifs
      · cases pol
        · apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq, Bool.or_self,
            pair_beq_eq_true_iff, Fin.ext_iff, and_true]
          exact ⟨Eq.symm, Eq.symm⟩
        · simp
      · dsimp only
        apply Bool.eq_iff_iff.mpr
        cases pol <;> simp [Fin.ext_iff]

/-- Polynomial-time Karp reduction from `ThreeSATInstance` to `MixedMetricDimInstance` via
`Computability.normalizeThreeSAT` and `SimpleGraph.mdimSATFinGraph`. -/
def threeSATToMixedMetricDim (Φ : ThreeSATInstance) : MixedMetricDimInstance :=
  let Φ' := normalizeThreeSAT Φ
  (⟨6 * Φ'.numVars + 6 * Φ'.clauses.length, SimpleGraph.mdimSATFinGraph Φ'⟩,
    2 * Φ'.clauses.length + Φ'.numVars)

/-- Exact correctness of `Computability.threeSATToMixedMetricDim` for `mixedMetricDimLanguage`. -/
theorem threeSATToMixedMetricDim_mem_iff (Φ : ThreeSATInstance) :
    threeSATToMixedMetricDim Φ ∈ mixedMetricDimLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_mixedMetricDimLanguage_iff, mem_threeSATLanguage_iff]
  dsimp only [threeSATToMixedMetricDim]
  set Φ' := normalizeThreeSAT Φ
  have hn' : Φ'.numVars = Φ.numVars + 1 := normalizeThreeSAT_numVars Φ
  have hm' : Φ'.clauses.length = 1 + Φ.numVars + Φ.clauses.length :=
    normalizeThreeSAT_clauses_length Φ
  have hm1 : 1 ≤ Φ'.clauses.length := by omega
  have hconn : (SimpleGraph.mdimSATFinGraph Φ').Connected :=
    SimpleGraph.connected_mdimSATFinGraph hm1
  have hiff := SimpleGraph.mixedMetricDim_mdimSATFinGraph_le_iff_isSatisfiable hm1
    (mdimEveryVarOccurs_normalizeThreeSAT Φ) (mdimClauseConsistent_normalizeThreeSAT Φ)
  rw [hiff, isSatisfiable_normalizeThreeSAT_iff]
  exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨by omega, by omega, by omega, hconn, h⟩⟩

/-- Exact correctness of `Computability.threeSATToMixedMetricDim` for
`connectedMixedMetricDimLanguage`. -/
theorem threeSATToMixedMetricDim_mem_connected_iff (Φ : ThreeSATInstance) :
    threeSATToMixedMetricDim Φ ∈ connectedMixedMetricDimLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_connectedMixedMetricDimLanguage_iff, ← threeSATToMixedMetricDim_mem_iff,
    mem_mixedMetricDimLanguage_iff]
  dsimp only [threeSATToMixedMetricDim]
  have hn' := normalizeThreeSAT_numVars Φ
  have hm' := normalizeThreeSAT_clauses_length Φ
  exact ⟨fun ⟨hc, hm⟩ ↦ ⟨by omega, by omega, by omega, hc, hm⟩, fun ⟨_, _, _, hc, hm⟩ ↦ ⟨hc, hm⟩⟩

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma flatMap_finRange_eq_range' {β : Type*} {n m : ℕ} (hnm : n = m)
    (f : Fin n → List β) (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range m).flatMap g := by
  subst hnm; exact flatMap_finRange_eq_range n f g h

private lemma map_finRange_eq_range' {β : Type*} {n m : ℕ} (hnm : n = m)
    (f : Fin n → β) (g : ℕ → β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range m).map g := by
  subst hnm; exact map_finRange_eq_range n f g h

private lemma poly_normHasLitNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fi : α → ℕ} (pol : Bool)
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ normHasLitNat (fΦ x) (fj x) (fi x) pol) := by
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hp := pconst (ea := ea) (eb := encodeBool) pol
  have hzLit := (peq hi hn).and hp.not
  have hj0 := peq hj (pconst 0)
  have hjn := plt hj (padd (pconst 1) hn)
  have hj_sub := psub hj (padd (pconst 1) hn)
  have hv1 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit1Var
  have hp1 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit1Pol
  have hv2 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit2Var
  have hp2 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit2Pol
  have hv3 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit3Var
  have hp3 := (hΦ.prodMk hj_sub).comp computableInPolyTime_clauseLit3Pol
  have htaut :=
    (((peq hv1 hv2).and (hp1.beq_bool hp2).not).or
      ((peq hv1 hv3).and (hp1.beq_bool hp3).not)).or
      ((peq hv2 hv3).and (hp2.beq_bool hp3).not)
  have horig :=
    (((peq hv1 hi).and (hp1.beq_bool hp)).or
      ((peq hv2 hi).and (hp2.beq_bool hp))).or
      ((peq hv3 hi).and (hp3.beq_bool hp))
  exact (ComputableInPolyTime.ite hj0 hzLit
    (ComputableInPolyTime.ite hjn
      (((peq hi (psub hj (pconst 1))).and hp).or hzLit)
      (ComputableInPolyTime.ite htaut hzLit horig))).of_eq fun _ ↦ rfl

private lemma poly_mdimXAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fr1 fr2 : α → ℕ}
    (hr1 : ComputableInPolyTime ea unaryUnit fr1)
    (hr2 : ComputableInPolyTime ea unaryUnit fr2) :
    ComputableInPolyTime ea encodeBool (fun x ↦ SimpleGraph.mdimXAdjNat (fr1 x) (fr2 x)) := by
  have p := fun a b : ℕ ↦ (peq hr1 (pconst a)).and (peq hr2 (pconst b))
  exact ((((((((((((p 0 4).or (p 4 0)).or (p 2 4)).or (p 4 2)).or (p 2 3)).or (p 3 2)).or
    (p 3 5)).or (p 5 3)).or (p 4 5)).or (p 5 4)).or (p 5 1)).or (p 1 5)).of_eq fun x ↦ by
    rw [SimpleGraph.mdimXAdjNat_def]

private lemma poly_mdimYAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs1 fs2 : α → ℕ}
    (hs1 : ComputableInPolyTime ea unaryUnit fs1)
    (hs2 : ComputableInPolyTime ea unaryUnit fs2) :
    ComputableInPolyTime ea encodeBool (fun x ↦ SimpleGraph.mdimYAdjNat (fs1 x) (fs2 x)) := by
  have p := fun a b : ℕ ↦ (peq hs1 (pconst a)).and (peq hs2 (pconst b))
  exact ((((((((((((p 0 1).or (p 1 0)).or (p 1 4)).or (p 4 1)).or (p 0 2)).or (p 2 0)).or
    (p 1 3)).or (p 3 1)).or (p 2 5)).or (p 5 2)).or (p 2 3)).or (p 3 2)).of_eq fun x ↦ by
    rw [SimpleGraph.mdimYAdjNat_def]

/-- `Computability.threeSATToMixedMetricDim` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToMixedMetricDim :
    ComputableInPolyTime encodeThreeSAT encodeMixedMetricDim threeSATToMixedMetricDim := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVars_threeSAT
  have hm0 := computableInPolyTime_numClauses_threeSAT
  have hn'0 := padd hn0 (pconst 1)
  have hm'0 := padd (padd (pconst 1) hn0) hm0
  have hB0 := pmul (pconst 6) hn'0
  have hN'0 := padd hB0 (pmul (pconst 6) hm'0)
  have hr'0 := padd (pmul (pconst 2) hm'0) hn'0
  have hΦ2 : ComputableInPolyTime enc2 encodeThreeSAT
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hB2 := hΦ2.comp hB0
  have crossPoly : ∀ {fi fr fj fs : (ThreeSATInstance × ℕ) × ℕ → ℕ},
      ComputableInPolyTime enc2 unaryUnit fi →
      ComputableInPolyTime enc2 unaryUnit fr →
      ComputableInPolyTime enc2 unaryUnit fj →
      ComputableInPolyTime enc2 unaryUnit fs →
      ComputableInPolyTime enc2 encodeBool _ := fun hi hr hj hs ↦
    let hp := poly_normHasLitNat true hΦ2 hj hi
    let hn := poly_normHasLitNat false hΦ2 hj hi
    ((hp.and (((peq hr (pconst 0)).and (peq hs (pconst 0))).or
        ((peq hr (pconst 1)).and (peq hs (pconst 1))))).or
      (hn.and (((peq hr (pconst 0)).and (peq hs (pconst 1))).or
        ((peq hr (pconst 1)).and (peq hs (pconst 0)))))).or
      (((hp.not.and hn.not).and (peq hr (pconst 0))).and (peq hs (pconst 1)))
  have huVar := pdiv hu2 (pconst 6)
  have huSub := pmod hu2 (pconst 6)
  have hvVar := pdiv hv2 (pconst 6)
  have hvSub := pmod hv2 (pconst 6)
  have huCls := pdiv (psub hu2 hB2) (pconst 6)
  have huCSub := pmod (psub hu2 hB2) (pconst 6)
  have hvCls := pdiv (psub hv2 hB2) (pconst 6)
  have hvCSub := pmod (psub hv2 hB2) (pconst 6)
  have hedge :=
    ComputableInPolyTime.ite (plt hu2 hB2)
      (ComputableInPolyTime.ite (plt hv2 hB2)
        ((peq huVar hvVar).and (poly_mdimXAdjNat huSub hvSub))
        (crossPoly huVar huSub hvCls hvCSub))
      (ComputableInPolyTime.ite (plt hv2 hB2)
        (crossPoly hvVar hvSub huCls huCSub)
        (ComputableInPolyTime.ite (peq huCls hvCls)
          (poly_mdimYAdjNat huCSub hvCSub)
          ((peq huCSub (pconst 1)).and (peq hvCSub (pconst 1)))))
  have hrow := (pfst.comp hN'0).build_bool_list hedge
  have hbits := hN'0.build_flatMap_bool hrow
  have hpair := hbits.prodMk hr'0
  rcases computableInPolyTime_iff.mp hpair with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun Φ ↦ ?_ }⟩
  have hout := M.outputsFun Φ
  suffices heq :
      encodeProdList (id : List Bool → List Bool) unaryUnit
        ((List.range (6 * (Φ.numVars + 1) + 6 * (1 + Φ.numVars + Φ.clauses.length))).flatMap
          (fun u ↦
            (List.range (6 * (Φ.numVars + 1) + 6 * (1 + Φ.numVars + Φ.clauses.length))).map
              (fun v ↦
                if decide (u < 6 * (Φ.numVars + 1)) then
                  if decide (v < 6 * (Φ.numVars + 1)) then
                    decide (u / 6 = v / 6) && SimpleGraph.mdimXAdjNat (u % 6) (v % 6)
                  else
                    let i := u / 6
                    let r := u % 6
                    let j := (v - 6 * (Φ.numVars + 1)) / 6
                    let s := (v - 6 * (Φ.numVars + 1)) % 6
                    let hp := normHasLitNat Φ j i true
                    let hn := normHasLitNat Φ j i false
                    (hp && ((decide (r = 0) && decide (s = 0)) ||
                        (decide (r = 1) && decide (s = 1)))) ||
                      (hn && ((decide (r = 0) && decide (s = 1)) ||
                        (decide (r = 1) && decide (s = 0)))) ||
                      (!hp && !hn && decide (r = 0) && decide (s = 1))
                else
                  if decide (v < 6 * (Φ.numVars + 1)) then
                    let i := v / 6
                    let r := v % 6
                    let j := (u - 6 * (Φ.numVars + 1)) / 6
                    let s := (u - 6 * (Φ.numVars + 1)) % 6
                    let hp := normHasLitNat Φ j i true
                    let hn := normHasLitNat Φ j i false
                    (hp && ((decide (r = 0) && decide (s = 0)) ||
                        (decide (r = 1) && decide (s = 1)))) ||
                      (hn && ((decide (r = 0) && decide (s = 1)) ||
                        (decide (r = 1) && decide (s = 0)))) ||
                      (!hp && !hn && decide (r = 0) && decide (s = 1))
                  else
                    let j₁ := (u - 6 * (Φ.numVars + 1)) / 6
                    let s₁ := (u - 6 * (Φ.numVars + 1)) % 6
                    let j₂ := (v - 6 * (Φ.numVars + 1)) / 6
                    let s₂ := (v - 6 * (Φ.numVars + 1)) % 6
                    if decide (j₁ = j₂) then SimpleGraph.mdimYAdjNat s₁ s₂
                    else decide (s₁ = 1) && decide (s₂ = 1))),
          2 * (1 + Φ.numVars + Φ.clauses.length) + (Φ.numVars + 1)) =
        encodeMixedMetricDim (threeSATToMixedMetricDim Φ) by
    rw [← heq]
    exact hout
  dsimp only [threeSATToMixedMetricDim]
  rw [encodeMixedMetricDim_apply, encodeProdList_apply, id_eq]
  have hn' := normalizeThreeSAT_numVars Φ
  have hm' := normalizeThreeSAT_clauses_length Φ
  have hN_eq : 6 * (normalizeThreeSAT Φ).numVars + 6 * (normalizeThreeSAT Φ).clauses.length =
      6 * (Φ.numVars + 1) + 6 * (1 + Φ.numVars + Φ.clauses.length) := by omega
  congr 1
  · congr 1
    rw [SimpleGraph.encodeFinGraph_def]
    dsimp only
    refine (flatMap_finRange_eq_range' hN_eq _ _ fun u ↦ ?_).symm
    refine map_finRange_eq_range' hN_eq _ _ fun v ↦ ?_
    rw [SimpleGraph.mdimSATFinGraph_adj_decide_eq (normalizeThreeSAT Φ) (normHasLitNat Φ)
      (normHasLitNat_eq_mdimClauseHasLit Φ) u v]
    rfl
  · congr 2
    omega

end NormalizationAndReduction

/-! ### 4. Unconditional $\mathrm{NP}$-Completeness and Search Hardness -/

section MainTheorems

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `mixedMetricDimLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_mixedMetricDim :
    PolyTimeManyOneReducible encodeThreeSAT encodeMixedMetricDim
      threeSATLanguage mixedMetricDimLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToMixedMetricDim, computableInPolyTime_threeSATToMixedMetricDim,
      fun Φ ↦ (threeSATToMixedMetricDim_mem_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`connectedMixedMetricDimLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_connectedMixedMetricDim :
    PolyTimeManyOneReducible encodeThreeSAT encodeMixedMetricDim
      threeSATLanguage connectedMixedMetricDimLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToMixedMetricDim, computableInPolyTime_threeSATToMixedMetricDim,
      fun Φ ↦ (threeSATToMixedMetricDim_mem_connected_iff Φ).symm⟩

/-- `mixedMetricDimLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMixedMetricDim`. -/
theorem mixedMetricDimLanguage_isNPHard :
    IsNPHard encodeMixedMetricDim mixedMetricDimLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_mixedMetricDim

/-- **Main $\mathrm{NP}$-Completeness Theorem**: `mixedMetricDimLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeMixedMetricDim`. -/
theorem mixedMetricDimLanguage_isNPComplete :
    IsNPComplete encodeMixedMetricDim mixedMetricDimLanguage :=
  IsNPComplete.of_threeSAT_reducible mixedMetricDimLanguage_inNP
    polyTimeManyOneReducible_threeSAT_mixedMetricDim

/-- `connectedMixedMetricDimLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMixedMetricDim`. -/
theorem connectedMixedMetricDimLanguage_isNPHard :
    IsNPHard encodeMixedMetricDim connectedMixedMetricDimLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_connectedMixedMetricDim

/-- `connectedMixedMetricDimLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeMixedMetricDim`. -/
theorem connectedMixedMetricDimLanguage_isNPComplete :
    IsNPComplete encodeMixedMetricDim connectedMixedMetricDimLanguage :=
  IsNPComplete.of_threeSAT_reducible connectedMixedMetricDimLanguage_inNP
    polyTimeManyOneReducible_threeSAT_connectedMixedMetricDim

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Mixed Metric Dimension**:
`mixedMetricDimLanguage` belongs to `InP encodeMixedMetricDim` if and only if
`InP encodeMixedMetricDim` and `InNP encodeMixedMetricDim` coincide on all decision languages over
`MixedMetricDimInstance`. -/
theorem inP_mixedMetricDimLanguage_iff_eq :
    InP encodeMixedMetricDim mixedMetricDimLanguage ↔
      {S : Set MixedMetricDimInstance | InP encodeMixedMetricDim S} =
        {S : Set MixedMetricDimInstance | InNP encodeMixedMetricDim S} :=
  mixedMetricDimLanguage_isNPComplete.inP_iff_eq

/-- **Functional Search Hardness (Oracle Elimination)**: if a polynomial-time function
`f : SimpleGraph.FinGraph → ℕ` computes `G.2.mixedMetricDim` on every connected graph with at least
`3` vertices, then `mixedMetricDimLanguage` belongs to `InP encodeMixedMetricDim` (collapsing
`InNP` to `InP`). -/
theorem inP_mixedMetricDimLanguage_of_computableInPolyTime_search
    {f : SimpleGraph.FinGraph → ℕ}
    (hf : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit f)
    (hspec : ∀ G : SimpleGraph.FinGraph, 3 ≤ G.1 → G.2.Connected → f G = G.2.mixedMetricDim) :
    InP encodeMixedMetricDim mixedMetricDimLanguage := by
  have hn := computableInPolyTime_numVertices_mixedMetricDim
  have hr := computableInPolyTime_target_mixedMetricDim
  have hG := computableInPolyTime_graph_mixedMetricDim
  have hd :=
    ((((ple (pconst 3) hn).and (ple (pconst 2) hr)).and (ple hr hn)).and
      (hG.comp computableInPolyTime_isConnectedFinGraphBool)).and
      (ple (hG.comp hf) hr)
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hd⟩
  simp only [Function.comp_apply, mem_mixedMetricDimLanguage_iff, Bool.and_eq_true,
    decide_eq_true_eq, isConnectedFinGraphBool_eq_true_iff]
  refine ⟨fun ⟨h3, h2, hrn, hc, hm⟩ ↦ ⟨⟨⟨⟨h3, h2⟩, hrn⟩, hc⟩, (hspec I.1 h3 hc).trans_le hm⟩,
    fun ⟨⟨⟨⟨h3, h2⟩, hrn⟩, hc⟩, hle⟩ ↦ ⟨h3, h2, hrn, hc, (hspec I.1 h3 hc) ▸ hle⟩⟩

/-- **Exact Search-to-Decision Polynomial-Time Turing Equivalence**: computing `G.2.mixedMetricDim`
in polynomial time on connected graphs with `3 ≤ G.1` is equivalent to deciding
`mixedMetricDimLanguage` in polynomial time (and hence to $\mathrm{P} = \mathrm{NP}$). -/
theorem exists_computableInPolyTime_mixedMetricDim_connected_iff_inP :
    (∃ f : SimpleGraph.FinGraph → ℕ,
      ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit f ∧
      ∀ G : SimpleGraph.FinGraph, 3 ≤ G.1 → G.2.Connected → f G = G.2.mixedMetricDim) ↔
      InP encodeMixedMetricDim mixedMetricDimLanguage := by
  refine ⟨fun ⟨f, hf, hspec⟩ ↦ inP_mixedMetricDimLanguage_of_computableInPolyTime_search hf hspec,
    fun hinP ↦ ?_⟩
  obtain ⟨d, hd_spec, hd_poly⟩ := inP_iff.mp hinP
  let encGT := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hcall : ComputableInPolyTime encGT encodeBool (fun p : SimpleGraph.FinGraph × ℕ ↦
      !d (p.1, p.2 + 2)) := by
    have hpair : ComputableInPolyTime encGT encodeMixedMetricDim
        (fun p : SimpleGraph.FinGraph × ℕ ↦ (p.1, p.2 + 2)) := by
      have hp0 : ComputableInPolyTime encGT
          (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
          (fun p : SimpleGraph.FinGraph × ℕ ↦ (p.1, p.2 + 2)) :=
        (pfst (ea := SimpleGraph.encodeFinGraph) (eb := unaryUnit)).prodMk
          (padd (psnd (ea := SimpleGraph.encodeFinGraph) (eb := unaryUnit)) (pconst 2))
      rcases computableInPolyTime_iff.mp hp0 with ⟨M⟩
      exact computableInPolyTime_iff.mpr
        ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
           time := M.time, outputsFun := fun p ↦ by
             rw [encodeMixedMetricDim_def]; exact M.outputsFun p }⟩
    exact (hpair.comp hd_poly).not
  have hbound := psub computableInPolyTime_numVertices_finGraph (pconst 2)
  have hf_poly := padd (pconst 2) (hbound.count_lt hcall)
  refine ⟨_, hf_poly, fun G h3 hconn ↦ ?_⟩
  obtain ⟨h2, hle_card⟩ :=
    @SimpleGraph.Connected.two_le_and_mixedMetricDim_le_card (Fin G.1) inferInstance
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩ G.2 hconn
  rw [Fintype.card_fin] at hle_card
  have hflt : (List.range (G.1 - 2)).filter (fun t ↦ !d (G, t + 2)) =
      (List.range (G.1 - 2)).filter (fun t ↦ decide (t < G.2.mixedMetricDim - 2)) := by
    refine List.filter_congr fun t ht ↦ ?_
    have ht_lt : t < G.1 - 2 := List.mem_range.mp ht
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← hd_spec,
      mem_mixedMetricDimLanguage_iff, decide_eq_true_eq]
    refine ⟨fun hnot ↦ ?_, fun hlt ⟨_, _, _, _, hm⟩ ↦ by omega⟩
    by_contra hge
    exact hnot ⟨h3, by omega, by omega, hconn, by omega⟩
  dsimp only
  rw [hflt, count_range_lt_of_le (G.1 - 2) (G.2.mixedMetricDim - 2) (by omega)]
  omega

/-- Concrete positive image witness under `threeSATToMixedMetricDim`. -/
theorem threeSATToMixedMetricDim_satWitness_mem :
    threeSATToMixedMetricDim satWitnessThreeSAT ∈ mixedMetricDimLanguage :=
  (threeSATToMixedMetricDim_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative image witness under `threeSATToMixedMetricDim`. -/
theorem threeSATToMixedMetricDim_unsatWitness_not_mem :
    threeSATToMixedMetricDim unsatWitnessThreeSAT ∉ mixedMetricDimLanguage :=
  fun h ↦
    unsatWitnessThreeSAT_not_mem ((threeSATToMixedMetricDim_mem_iff unsatWitnessThreeSAT).mp h)

end MainTheorems

end Computability
