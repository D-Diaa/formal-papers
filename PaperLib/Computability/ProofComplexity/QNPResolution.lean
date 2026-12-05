module

public import PaperLib.Computability.ProofComplexity.QBF

/-!
# Clause Splitting and the `Σ^∃_1`-Rule for `Q^NP-res`

This module formalizes existential and universal clause splitting (`existentialPart`,
`universalPart`), the `Σ^∃_1`-rule side condition (`EntailsExistential`) underlying oracle QBF
resolution (`Q^NP-res`), and their algebraic and propositional semantic properties.

## Main definitions

- `PaperLib.ProofComplexity.Clause.existentialPart`,
  `PaperLib.ProofComplexity.Clause.universalPart`: the existential (`C^∃`) and universal (`C^∀`)
  subclauses of a clause `C` relative to a quantifier prefix `Q`.
- `PaperLib.ProofComplexity.Clause.EntailsExistential`: the `Σ^∃_1`-rule side conditions
  (`⋀_{B ∈ G} B^∃ ⊨ C^∃` and `B^∀ ⊆ C^∀` for all `B ∈ G`).

## Main results

- `PaperLib.ProofComplexity.Clause.existentialPart_union_universalPart`,
  `PaperLib.ProofComplexity.Clause.disjoint_existentialPart_universalPart`: partition of `C` into
  disjoint existential and universal subclauses `C^∃` and `C^∀`.
- `PaperLib.ProofComplexity.Clause.existentialPart_mono`,
  `PaperLib.ProofComplexity.Clause.universalPart_mono`,
  `PaperLib.ProofComplexity.Clause.existentialPart_idem`,
  `PaperLib.ProofComplexity.Clause.universalPart_idem`,
  `PaperLib.ProofComplexity.Clause.existentialPart_universalPart`,
  `PaperLib.ProofComplexity.Clause.universalPart_existentialPart`: monotonicity, idempotence, and
  cross-annihilation of the existential and universal projections.
- `PaperLib.ProofComplexity.Clause.EntailsExistential.entailsClause`,
  `PaperLib.ProofComplexity.Clause.EntailsExistential.universalPart_subset_of_mem`,
  `PaperLib.ProofComplexity.Clause.EntailsExistential.mono_right`,
  `PaperLib.ProofComplexity.Clause.EntailsExistential.mono_left`,
  `PaperLib.ProofComplexity.Clause.EntailsExistential.entailsClause_full`: projection, weakening,
  and propositional semantic soundness of the `Σ^∃_1`-rule.

## References

- Olaf Beyersdorff, Luke Hinde, and Ján Pich (2020), *Reasons for hardness in QBF proof systems*,
  ACM Transactions on Computation Theory, doi:10.1145/3378665, Zbl 1499.03053.
- Jan Krajíček (2019), *Proof Complexity*, Cambridge University Press,
  doi:10.1017/9781108242066, ISBN 978-1-108-41684-9.
-/

public section

open BooleanFunction PaperLib.ProofComplexity

namespace PaperLib.ProofComplexity.Clause

variable {n : ℕ}

/-- The existential subclause `C^∃` consisting of all literals in `C` on existential variables. -/
@[expose] def existentialPart (Q : QuantifierPrefix n) (C : Clause n) : Clause n :=
  C.filter fun l ↦ Q.isExistential l.var

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.existentialPart`. -/
theorem existentialPart_def (Q : QuantifierPrefix n) (C : Clause n) :
    existentialPart Q C = C.filter fun l ↦ Q.isExistential l.var := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.Clause.existentialPart`. -/
@[simp, grind =] theorem mem_existentialPart {Q : QuantifierPrefix n} {C : Clause n}
    {l : Literal n} :
    l ∈ existentialPart Q C ↔ l ∈ C ∧ Q.isExistential l.var = true := by
  rw [existentialPart_def, Finset.mem_filter]

/-- The universal subclause `C^∀` consisting of all literals in `C` on universal variables. -/
@[expose] def universalPart (Q : QuantifierPrefix n) (C : Clause n) : Clause n :=
  C.filter fun l ↦ Q.isUniversal l.var

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.universalPart`. -/
theorem universalPart_def (Q : QuantifierPrefix n) (C : Clause n) :
    universalPart Q C = C.filter fun l ↦ Q.isUniversal l.var := rfl

/-- Membership characterization for `PaperLib.ProofComplexity.Clause.universalPart`. -/
@[simp, grind =] theorem mem_universalPart {Q : QuantifierPrefix n} {C : Clause n}
    {l : Literal n} :
    l ∈ universalPart Q C ↔ l ∈ C ∧ Q.isUniversal l.var = true := by
  rw [universalPart_def, Finset.mem_filter]

/-- The existential subclause `C^∃` is a subclause of `C`. -/
theorem existentialPart_subset (Q : QuantifierPrefix n) (C : Clause n) :
    existentialPart Q C ⊆ C :=
  Finset.filter_subset _ C

/-- The universal subclause `C^∀` is a subclause of `C`. -/
theorem universalPart_subset (Q : QuantifierPrefix n) (C : Clause n) :
    universalPart Q C ⊆ C :=
  Finset.filter_subset _ C

/-- Non-tautologicality is preserved by taking the existential subclause `C^∃`. -/
theorem not_isTautological_existentialPart {Q : QuantifierPrefix n} {C : Clause n}
    (hC : ¬ C.IsTautological) : ¬ (existentialPart Q C).IsTautological :=
  fun htaut ↦ hC (Clause.isTautological_mono (existentialPart_subset Q C) htaut)

/-- Non-tautologicality is preserved by taking the universal subclause `C^∀`. -/
theorem not_isTautological_universalPart {Q : QuantifierPrefix n} {C : Clause n}
    (hC : ¬ C.IsTautological) : ¬ (universalPart Q C).IsTautological :=
  fun htaut ↦ hC (Clause.isTautological_mono (universalPart_subset Q C) htaut)

/-- The existential and universal subclauses of `C` are disjoint. -/
theorem disjoint_existentialPart_universalPart (Q : QuantifierPrefix n) (C : Clause n) :
    Disjoint (existentialPart Q C) (universalPart Q C) := by
  rw [Finset.disjoint_left]
  intro l hlE hlU
  simp only [mem_existentialPart, mem_universalPart,
    QuantifierPrefix.isUniversal_eq_not_isExistential] at hlE hlU
  rw [hlE.2] at hlU
  exact Bool.false_ne_true hlU.2

/-- Every clause decomposes as the union of its existential and universal subclauses. -/
@[simp] theorem existentialPart_union_universalPart (Q : QuantifierPrefix n) (C : Clause n) :
    existentialPart Q C ∪ universalPart Q C = C := by
  ext l
  simp only [Finset.mem_union, mem_existentialPart, mem_universalPart,
    QuantifierPrefix.isUniversal_eq_not_isExistential]
  cases Q.isExistential l.var <;> simp

/-- `existentialPart` is monotone under clause inclusion. -/
@[gcongr] theorem existentialPart_mono (Q : QuantifierPrefix n) {C₁ C₂ : Clause n}
    (h : C₁ ⊆ C₂) : existentialPart Q C₁ ⊆ existentialPart Q C₂ :=
  Finset.filter_subset_filter _ h

/-- `universalPart` is monotone under clause inclusion. -/
@[gcongr] theorem universalPart_mono (Q : QuantifierPrefix n) {C₁ C₂ : Clause n} (h : C₁ ⊆ C₂) :
    universalPart Q C₁ ⊆ universalPart Q C₂ :=
  Finset.filter_subset_filter _ h

/-- Existential part of the empty clause is empty. -/
@[simp] theorem existentialPart_empty (Q : QuantifierPrefix n) :
    existentialPart Q (∅ : Clause n) = ∅ := by simp [existentialPart_def]

/-- Universal part of the empty clause is empty. -/
@[simp] theorem universalPart_empty (Q : QuantifierPrefix n) :
    universalPart Q (∅ : Clause n) = ∅ := by simp [universalPart_def]

/-- Taking the existential part is idempotent. -/
@[simp] theorem existentialPart_idem (Q : QuantifierPrefix n) (C : Clause n) :
    existentialPart Q (existentialPart Q C) = existentialPart Q C := by
  ext l; simp only [mem_existentialPart, and_self_right]

/-- Taking the universal part is idempotent. -/
@[simp] theorem universalPart_idem (Q : QuantifierPrefix n) (C : Clause n) :
    universalPart Q (universalPart Q C) = universalPart Q C := by
  ext l; simp only [mem_universalPart, and_self_right]

/-- The existential part of a universal subclause is empty. -/
@[simp] theorem existentialPart_universalPart (Q : QuantifierPrefix n) (C : Clause n) :
    existentialPart Q (universalPart Q C) = ∅ := by
  ext l
  simp only [mem_existentialPart, mem_universalPart, Finset.notMem_empty, iff_false, not_and,
    QuantifierPrefix.isUniversal_eq_not_isExistential]
  intro ⟨_, huniv⟩ hex
  rw [hex] at huniv
  exact Bool.false_ne_true huniv

/-- The universal part of an existential subclause is empty. -/
@[simp] theorem universalPart_existentialPart (Q : QuantifierPrefix n) (C : Clause n) :
    universalPart Q (existentialPart Q C) = ∅ := by
  ext l
  simp only [mem_universalPart, mem_existentialPart, Finset.notMem_empty, iff_false, not_and,
    QuantifierPrefix.isUniversal_eq_not_isExistential]
  intro ⟨_, hex⟩ huniv
  rw [hex] at huniv
  exact Bool.false_ne_true huniv

/-- Taking the existential part distributes over clause union. -/
@[simp] theorem existentialPart_union (Q : QuantifierPrefix n) (C₁ C₂ : Clause n) :
    existentialPart Q (C₁ ∪ C₂) = existentialPart Q C₁ ∪ existentialPart Q C₂ := by
  ext l; simp only [Finset.mem_union, mem_existentialPart, or_and_right]

/-- Taking the universal part distributes over clause union. -/
@[simp] theorem universalPart_union (Q : QuantifierPrefix n) (C₁ C₂ : Clause n) :
    universalPart Q (C₁ ∪ C₂) = universalPart Q C₁ ∪ universalPart Q C₂ := by
  ext l; simp only [Finset.mem_union, mem_universalPart, or_and_right]

/-- Under a purely existential prefix, `existentialPart` is the identity. -/
@[simp] theorem existentialPart_allExistential (C : Clause n) :
    existentialPart (QuantifierPrefix.allExistential n) C = C := by
  ext l
  rw [mem_existentialPart]
  exact ⟨fun ⟨hl, _⟩ ↦ hl, fun hl ↦ ⟨hl, by
    rw [QuantifierPrefix.isExistential_apply, QuantifierPrefix.allExistential_quant]; rfl⟩⟩

/-- Under a purely existential prefix, `universalPart` is empty. -/
@[simp] theorem universalPart_allExistential (C : Clause n) :
    universalPart (QuantifierPrefix.allExistential n) C = ∅ := by
  ext l
  simp only [mem_universalPart, QuantifierPrefix.isUniversal_apply,
    QuantifierPrefix.allExistential_quant, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  simp at h

/-- The `Σ^∃_1`-rule relation `G ⊨_∃ C`: the existential parts of clauses in `G` semantically
entail the existential part of `C`, and every `B ∈ G` satisfies `B^∀ ⊆ C^∀`. -/
@[expose] def EntailsExistential (Q : QuantifierPrefix n) (G : Finset (Clause n))
    (C : Clause n) : Prop :=
  CNF.EntailsClause (G.image (existentialPart Q)) (existentialPart Q C) ∧
    ∀ B ∈ G, universalPart Q B ⊆ universalPart Q C

/-- Definitional unfolding of `PaperLib.ProofComplexity.Clause.EntailsExistential`. -/
theorem entailsExistential_def (Q : QuantifierPrefix n) (G : Finset (Clause n))
    (C : Clause n) :
    EntailsExistential Q G C =
      (CNF.EntailsClause (G.image (existentialPart Q)) (existentialPart Q C) ∧
        ∀ B ∈ G, universalPart Q B ⊆ universalPart Q C) := rfl

/-- Characterization of `PaperLib.ProofComplexity.Clause.EntailsExistential`. -/
@[grind =] theorem entailsExistential_iff {Q : QuantifierPrefix n} {G : Finset (Clause n)}
    {C : Clause n} :
    EntailsExistential Q G C ↔
      CNF.EntailsClause (G.image (existentialPart Q)) (existentialPart Q C) ∧
        ∀ B ∈ G, universalPart Q B ⊆ universalPart Q C := Iff.rfl

/-- Projection to existential entailment from `EntailsExistential`. -/
theorem EntailsExistential.entailsClause {Q : QuantifierPrefix n} {G : Finset (Clause n)}
    {C : Clause n} (h : EntailsExistential Q G C) :
    CNF.EntailsClause (G.image (existentialPart Q)) (existentialPart Q C) :=
  h.1

/-- Projection to universal subclause inclusion from `EntailsExistential`. -/
theorem EntailsExistential.universalPart_subset_of_mem {Q : QuantifierPrefix n}
    {G : Finset (Clause n)} {C B : Clause n} (h : EntailsExistential Q G C) (hB : B ∈ G) :
    universalPart Q B ⊆ universalPart Q C :=
  h.2 B hB

/-- Introduction rule for `EntailsExistential`. -/
theorem entailsExistential_of {Q : QuantifierPrefix n} {G : Finset (Clause n)} {C : Clause n}
    (hex : CNF.EntailsClause (G.image (existentialPart Q)) (existentialPart Q C))
    (huniv : ∀ B ∈ G, universalPart Q B ⊆ universalPart Q C) :
    EntailsExistential Q G C :=
  ⟨hex, huniv⟩

/-- Any member `C ∈ G` is `Σ^∃_1`-entailed by `G` provided universal subclauses agree. -/
theorem entailsExistential_of_mem {Q : QuantifierPrefix n} {G : Finset (Clause n)} {C : Clause n}
    (hC : C ∈ G) (huniv : ∀ B ∈ G, universalPart Q B ⊆ universalPart Q C) :
    EntailsExistential Q G C :=
  ⟨fun _ hσ ↦ hσ (existentialPart Q C) (Finset.mem_image_of_mem _ hC), huniv⟩

/-- Reflexivity of `EntailsExistential` on a singleton premise set `{C}`. -/
theorem entailsExistential_singleton (Q : QuantifierPrefix n) (C : Clause n) :
    EntailsExistential Q {C} C :=
  entailsExistential_of_mem (Finset.mem_singleton_self C) fun _ hB ↦ by
    rw [Finset.mem_singleton.mp hB]

/-- Right weakening for `EntailsExistential` under clause inclusion. -/
theorem EntailsExistential.mono_right {Q : QuantifierPrefix n} {G : Finset (Clause n)}
    {C₁ C₂ : Clause n} (h : EntailsExistential Q G C₁) (hsub : C₁ ⊆ C₂) :
    EntailsExistential Q G C₂ := by
  refine ⟨fun σ hσ ↦ ?_,
    fun B hB ↦ (h.universalPart_subset_of_mem hB).trans (universalPart_mono Q hsub)⟩
  obtain ⟨l, hlE, hleval⟩ := evalClause_eq_true_iff.mp (h.entailsClause σ hσ)
  exact evalClause_eq_true_iff.mpr ⟨l, existentialPart_mono Q hsub hlE, hleval⟩

/-- Left weakening for `EntailsExistential` under premise-set inclusion. -/
theorem EntailsExistential.mono_left {Q : QuantifierPrefix n} {G₁ G₂ : Finset (Clause n)}
    {C : Clause n} (h : EntailsExistential Q G₁ C) (hsub : G₁ ⊆ G₂)
    (huniv : ∀ B ∈ G₂, universalPart Q B ⊆ universalPart Q C) :
    EntailsExistential Q G₂ C :=
  ⟨fun σ hσ ↦ h.entailsClause σ (CNF.satisfies_mono (Finset.image_subset_image hsub) hσ), huniv⟩

/-- Semantic soundness of `EntailsExistential` relative to total Boolean assignments: if every
clause in `G` evaluates to `true` under `σ` and `C^∀` evaluates to `false`, then `C^∃` evaluates
to `true`. -/
theorem EntailsExistential.evalClause_existentialPart {Q : QuantifierPrefix n}
    {G : Finset (Clause n)} {C : Clause n} (h : EntailsExistential Q G C) {σ : Fin n → Bool}
    (hG : ∀ B ∈ G, evalClause B σ = true)
    (hCuniv : evalClause (universalPart Q C) σ = false) :
    evalClause (existentialPart Q C) σ = true := by
  apply h.entailsClause σ
  intro D hD
  obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hD
  have hBtrue := hG B hBG
  rw [← existentialPart_union_universalPart Q B, evalClause_union] at hBtrue
  have hBuniv_false : evalClause (universalPart Q B) σ = false := by
    rw [evalClause_eq_false_iff]
    intro l hlB
    exact evalClause_eq_false_iff.mp hCuniv l (h.universalPart_subset_of_mem hBG hlB)
  simpa [hBuniv_false] using hBtrue

/-- Full propositional semantic soundness of the `Σ^∃_1`-rule: `G ⊨_∃ C` implies `G ⊨ C`. -/
theorem EntailsExistential.entailsClause_full {Q : QuantifierPrefix n} {G : Finset (Clause n)}
    {C : Clause n} (h : EntailsExistential Q G C) :
    CNF.EntailsClause G C := by
  intro σ hσ
  by_cases hCuniv : evalClause (universalPart Q C) σ = true
  · obtain ⟨l, hlU, hleval⟩ := evalClause_eq_true_iff.mp hCuniv
    exact evalClause_eq_true_iff.mpr ⟨l, universalPart_subset Q C hlU, hleval⟩
  · have hCunivF : evalClause (universalPart Q C) σ = false := Bool.eq_false_iff.mpr hCuniv
    have hE := h.evalClause_existentialPart (fun B hB ↦ hσ B hB) hCunivF
    obtain ⟨l, hlE, hleval⟩ := evalClause_eq_true_iff.mp hE
    exact evalClause_eq_true_iff.mpr ⟨l, existentialPart_subset Q C hlE, hleval⟩

example :
    ∃ (Q : QuantifierPrefix 2) (C : Clause 2),
      (existentialPart Q C).Nonempty ∧ (universalPart Q C).Nonempty ∧
        EntailsExistential Q {C} C := by
  let Q : QuantifierPrefix 2 :=
    QuantifierPrefix.ofBlocks [(.exists, {0}), (.forall, {1})]
      (by simp)
      (fun v ↦ by fin_cases v <;> simp)
  let C : Clause 2 := {Literal.mk 0 true, Literal.mk 1 false}
  refine ⟨Q, C, ⟨Literal.mk 0 true, mem_existentialPart.mpr ⟨by simp [C], ?_⟩⟩,
    ⟨Literal.mk 1 false, mem_universalPart.mpr ⟨by simp [C], ?_⟩⟩,
    entailsExistential_singleton Q C⟩
  · have hq : Q.quant 0 = .exists :=
      QuantifierPrefix.ofBlocks_quant (n := 2) [(.exists, {0}), (.forall, {1})]
        (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.exists, {0})) (by simp) (by simp)
    rw [QuantifierPrefix.isExistential_apply, hq]; rfl
  · have hq : Q.quant 1 = .forall :=
      QuantifierPrefix.ofBlocks_quant (n := 2) [(.exists, {0}), (.forall, {1})]
        (by simp) (fun v ↦ by fin_cases v <;> simp) (b := (.forall, {1})) (by simp) (by simp)
    rw [QuantifierPrefix.isUniversal_apply, hq]; rfl

end PaperLib.ProofComplexity.Clause
