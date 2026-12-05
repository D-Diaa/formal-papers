module

public import PaperLib.Logic.ManyValued.Consequence.Defs
public import PaperLib.Logic.ManyValued.Consequence.WeakKleene
public import PaperLib.Logic.Modal.PolymodalSyntax

/-!
# Logical Matrices, Infectious Matrix Semantics, and Order-Valuation Consequence

This module develops the semantic counterpart to abstract consequence relations and
quasi-consequence operators (`PaperLib.Logic.ManyValued.Consequence.Defs`) together with matrix
semantics over infectious algebras (`PaperLib.Logic.ManyValued.Consequence.WeakKleene`), proved
under standard Lean axioms:

1. **Complete lattice of Tarskian relations, theory families, and finitarity**: the complete
   lattice `PaperLib.ConsequenceRel.instCompleteLatticeSubtypeIsTarskian` on
   `{ R : PaperLib.ConsequenceRel L // R.IsTarskian }` with bottom
   `PaperLib.ConsequenceRel.purelyReflexive L` and top `⊤`, deductively closed theories
   `PaperLib.ConsequenceRel.IsTheory`, arbitrary intersection closure of theory families, recovery
   of `R.conseq Γ` as the intersection of `R`-theories containing `Γ`, and the directed-union
   characterization of finitarity (`PaperLib.ConsequenceRel.isFinitary_iff_conseq_eq_iUnion`).
2. **Cumulative cut for `q`-consequence and separation from set-cut**: equivalence between
   Malinowski's quasi-idempotence and cumulative cut
   (`PaperLib.QConsequenceOp.isQConsequence_iff_cumulativeCut`), together with an explicit monotone
   sub-idempotent operator separating set-cut from cumulative cut on every nontrivial carrier
   (`PaperLib.QConsequenceOp.subIdempotentCounterexample`,
   `PaperLib.QConsequenceOp.exists_monotone_subIdempotent_not_quasiIdempotent`).
3. **Distributive bisemilattice structure and order opposition on `PaperLib.WithInfectious H`**:
   mutual distributivity of `PaperLib.WithInfectious.hAnd` and `PaperLib.WithInfectious.hOr` over
   any distributive lattice (and of `PaperLib.WeakKleene.wkAnd` and `PaperLib.WeakKleene.wkOr`),
   together with the opposing semilattice partial orders `PaperLib.WithInfectious.meetLE` (least
   element `infectious`) and `PaperLib.WithInfectious.joinLE` (greatest element `infectious`).
4. **Logical matrices, Łoś–Suszko–Wójcicki completeness, and infectious matrix separation**:
   bundled logical matrices `PaperLib.LogicalMatrix A`, properness
   `PaperLib.LogicalMatrix.IsProper`, universal Tarskianity and valuation antitonicity of
   `PaperLib.LogicalMatrix.consequenceRel`, two-valued and general matrix completeness
   (`PaperLib.ConsequenceRel.isTarskian_iff_exists_boolMatrix`,
   `PaperLib.ConsequenceRel.isTarskian_iff_exists_logicalMatrix`), infectious matrix liftings
   (`PaperLib.WithInfectious.designatedMatrix`, `PaperLib.WithInfectious.strictMatrix`,
   `PaperLib.WeakKleene.pwkMatrix`, `PaperLib.WeakKleene.bochvarMatrix`,
   `PaperLib.WithInfectious.ipwkMatrix`), the canonical embedding
   `PaperLib.KleeneFormula.toPolymodalFormula` unifying `PaperLib.KleeneFormula.IsTautology` onto
   `ModalLogic.PolymodalFormula.IsTautology`, and propositional separation between Paraconsistent
   Weak Kleene and Bochvar consequence on `PaperLib.KleeneFormula P`.
5. **Order-valuation consequence vs. principal-upset matrix families**: universal-premise preorder
   valuation consequence (`PaperLib.Order.valuationConsequenceRel`), upper- and lower-bound poset
   consequence relations (`PaperLib.Order.upperBoundConsequenceRel`,
   `PaperLib.Order.lowerBoundConsequenceRel`) and their subsingleton collapse characterizations on
   partial orders, contrasted with Tarskian principal-upset matrix families
   (`PaperLib.Order.upsetMatrixConsequenceRel`) and complete-lattice infimum/supremum laws.

## Main definitions

- `PaperLib.ConsequenceRel.instCompleteLatticeSubtypeIsTarskian`: complete lattice structure on
  Tarskian consequence relations `{ R : PaperLib.ConsequenceRel L // R.IsTarskian }`.
- `PaperLib.QConsequenceOp.subIdempotentCounterexample`: explicit monotone sub-idempotent operator
  violating quasi-idempotence on nontrivial carriers.
- `PaperLib.WithInfectious.meetLE`, `PaperLib.WithInfectious.joinLE`: opposing meet- and
  join-semilattice partial orders on `PaperLib.WithInfectious H`.
- `PaperLib.LogicalMatrix`, `PaperLib.LogicalMatrix.IsProper`,
  `PaperLib.LogicalMatrix.consequenceRel`, `PaperLib.LogicalMatrix.boolMatrix`: bundled logical
  matrices, properness, matrix consequence relations, and the classical two-valued matrix.
- `PaperLib.WithInfectious.designatedMatrix`, `PaperLib.WithInfectious.strictMatrix`,
  `PaperLib.WithInfectious.ipwkMatrix`, `PaperLib.WeakKleene.pwkMatrix`,
  `PaperLib.WeakKleene.bochvarMatrix`: infectious designated/strict matrices, intuitionistic PWK
  matrix, PWK matrix, and Bochvar matrix.
- `PaperLib.KleeneFormula`, `PaperLib.KleeneFormula.evalBool`,
  `PaperLib.KleeneFormula.toPolymodalFormula`, `PaperLib.KleeneFormula.IsTautology`,
  `PaperLib.KleeneFormula.evalWK`, `PaperLib.KleeneFormula.varSet`, `PaperLib.pwkFormulaConseq`,
  `PaperLib.bochvarFormulaConseq`: constant-free propositional formulas, Boolean/Weak Kleene
  evaluations, polymodal embedding, and propositional PWK and Bochvar consequence relations.
- `PaperLib.Order.valuationConsequenceRel`, `PaperLib.Order.upperBoundConsequenceRel`,
  `PaperLib.Order.lowerBoundConsequenceRel`, `PaperLib.Order.upsetMatrixConsequenceRel`: preorder
  valuation entailment, upper/lower-bound order consequence, and principal-upset matrix families.

## Main results

- `PaperLib.ConsequenceRel.IsMonotone.isTheory_sInter`,
  `PaperLib.ConsequenceRel.IsTarskian.isTheory_sInter`,
  `PaperLib.ConsequenceRel.IsTarskian.conseq_eq_sInter_theories`,
  `PaperLib.ConsequenceRel.isFinitary_iff_conseq_eq_iUnion`: Moore families of closed theories and
  directed-union characterization of finitarity.
- `PaperLib.QConsequenceOp.isQConsequence_iff_cumulativeCut`,
  `PaperLib.QConsequenceOp.exists_monotone_subIdempotent_not_quasiIdempotent`: cumulative-cut
  characterization of `q`-consequence and separation from monotone set-cut operators.
- `PaperLib.WithInfectious.hAnd_hOr_distrib_left`,
  `PaperLib.WithInfectious.hOr_hAnd_distrib_left`, `PaperLib.WeakKleene.wkAnd_wkOr_distrib_left`,
  `PaperLib.WeakKleene.wkOr_wkAnd_distrib_left`, `PaperLib.WithInfectious.meetLE_ne_joinLE`:
  distributive bisemilattice laws and semilattice order opposition on infectious extensions.
- `PaperLib.LogicalMatrix.isTarskian_consequenceRel`,
  `PaperLib.ConsequenceRel.isTarskian_iff_exists_boolMatrix`,
  `PaperLib.ConsequenceRel.isTarskian_iff_exists_logicalMatrix`: universal Tarskianity of matrix
  consequence and Łoś–Suszko–Wójcicki abstract matrix completeness.
- `PaperLib.KleeneFormula.propEval_toPolymodalFormula`,
  `PaperLib.KleeneFormula.pwkFormulaConseq_entails_empty_iff_derivesCL`,
  `PaperLib.pwkFormulaConseq_entails_empty_iff`, `PaperLib.not_bochvarFormulaConseq_entails_empty`,
  `PaperLib.not_pwkFormulaConseq_explosion`, `PaperLib.not_pwkFormulaConseq_modusPonens`,
  `PaperLib.bochvarFormulaConseq_explosion`, `PaperLib.bochvarFormulaConseq_modusPonens`:
  classical theoremhood equivalence for PWK and separation from Bochvar logic.
- `PaperLib.Order.isReflexive_upperBoundConsequenceRel_iff`,
  `PaperLib.Order.isMonotone_upperBoundConsequenceRel_iff`,
  `PaperLib.Order.isTarskian_upperBoundConsequenceRel_iff`,
  `PaperLib.Order.upsetMatrixConsequenceRel_entails_singleton_iff`,
  `PaperLib.Order.upsetMatrixConsequenceRel_entails_iff_iInf_le`,
  `PaperLib.Order.valuationConsequenceRel_entails_iff_iSup_le`: poset subsingleton collapse and
  complete-lattice laws for principal-upset matrix families vs. universal-premise order entailment.

## References

- J. Łoś and R. Suszko, *Remarks on sentential logics*, Indagationes Mathematicae (1958),
  DOI: `10.1016/s1385-7258(58)50024-9`.
- R. Wójcicki, *Theory of Logical Calculi*, Kluwer Academic Publishers, Dordrecht (1988),
  DOI: `10.1007/978-94-015-6942-2`.
- G. Malinowski, *Q-consequence operation*, Reports on Mathematical Logic (1990).
- S. Bonzio, J. Gil-Férez, F. Paoli, and L. Peruzzi, *On Paraconsistent Weak Kleene Logic:
  Axiomatisation and Algebraic Analysis*, Studia Logica (2016), DOI: `10.1007/s11225-016-9689-5`.
- S. Bonzio, T. Moraschini, and M. Pra Baldi, *Logics of left variable inclusion and Płonka sums
  of matrices*, Archive for Mathematical Logic (2020), DOI: `10.1007/s00153-020-00727-6`.
-/

public section

universe u v

namespace PaperLib

/-! ### Complete lattice of Tarskian relations, theory families, and finitarity -/

namespace ConsequenceRel

section MooreAndFinitary

variable {L : Type u}

/-- The universal consequence relation `⊤` is Tarskian. -/
theorem isTarskian_top : (⊤ : ConsequenceRel L).IsTarskian :=
  (sInf_empty (α := ConsequenceRel L)) ▸ isTarskian_sInf fun _ h ↦ False.elim h

/-- Binary meets preserve Tarskianity of consequence relations. -/
theorem isTarskian_inf {R₁ R₂ : ConsequenceRel L} (h₁ : R₁.IsTarskian) (h₂ : R₂.IsTarskian) :
    (R₁ ⊓ R₂).IsTarskian :=
  (sInf_pair (a := R₁) (b := R₂)) ▸ isTarskian_sInf (by rintro _ (rfl | rfl) <;> assumption)

/-- Indexed infima `⨅ i, f i` preserve Tarskianity of consequence relations. -/
theorem isTarskian_iInf {ι : Sort*} {f : ι → ConsequenceRel L}
    (hf : ∀ i, (f i).IsTarskian) : (⨅ i, f i).IsTarskian :=
  isTarskian_sInf <| by rintro _ ⟨i, rfl⟩; exact hf i

/-- Complete lattice structure on Tarskian consequence relations
`{ R : ConsequenceRel L // R.IsTarskian }`, with bottom `purelyReflexive L`, top `⊤`, and arbitrary
infima matching `sInf` in `ConsequenceRel L`. -/
instance instCompleteLatticeSubtypeIsTarskian :
    CompleteLattice { R : ConsequenceRel L // R.IsTarskian } where
  le R₁ R₂ := R₁.1 ≤ R₂.1
  lt R₁ R₂ := R₁.1 < R₂.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  inf R₁ R₂ := ⟨R₁.1 ⊓ R₂.1, isTarskian_inf R₁.2 R₂.2⟩
  inf_le_left _ _ := inf_le_left (α := ConsequenceRel L)
  inf_le_right _ _ := inf_le_right (α := ConsequenceRel L)
  le_inf _ _ _ h₁ h₂ := le_inf (α := ConsequenceRel L) h₁ h₂
  sup R₁ R₂ :=
    ⟨sInf { R : ConsequenceRel L | R.IsTarskian ∧ R₁.1 ≤ R ∧ R₂.1 ≤ R },
      isTarskian_sInf fun _ hR ↦ hR.1⟩
  le_sup_left _ _ := le_sInf fun _ hR ↦ hR.2.1
  le_sup_right _ _ := le_sInf fun _ hR ↦ hR.2.2
  sup_le _ _ U h₁ h₂ := sInf_le ⟨U.2, h₁, h₂⟩
  sSup S :=
    ⟨sInf { R : ConsequenceRel L | R.IsTarskian ∧ ∀ Q ∈ S, Q.1 ≤ R },
      isTarskian_sInf fun _ hR ↦ hR.1⟩
  isLUB_sSup S :=
    ⟨fun Q hQ ↦ le_sInf (s := { R : ConsequenceRel L | R.IsTarskian ∧ ∀ Q ∈ S, Q.1 ≤ R })
        fun _ hR ↦ hR.2 Q hQ,
     fun U hU ↦ sInf_le (s := { R : ConsequenceRel L | R.IsTarskian ∧ ∀ Q ∈ S, Q.1 ≤ R })
        ⟨U.2, fun Q hQ ↦ hU hQ⟩⟩
  sInf S := ⟨sInf (Subtype.val '' S), isTarskian_sInf <| by rintro _ ⟨Q, -, rfl⟩; exact Q.2⟩
  isGLB_sInf S :=
    ⟨fun Q hQ ↦ sInf_le (s := Subtype.val '' S) ⟨Q, hQ, rfl⟩,
     fun L₀ hL ↦ le_sInf (s := Subtype.val '' S) (a := L₀.1) <| by
       rintro _ ⟨Q, hQ, rfl⟩; exact hL hQ⟩
  top := ⟨⊤, isTarskian_top⟩
  le_top _ := le_top (α := ConsequenceRel L)
  bot := ⟨purelyReflexive L, isTarskian_purelyReflexive⟩
  bot_le R := purelyReflexive_le_iff.mpr R.2.isReflexive

@[simp]
theorem coe_bot_subtypeIsTarskian :
    ((⊥ : { R : ConsequenceRel L // R.IsTarskian }) : ConsequenceRel L) = purelyReflexive L := rfl

@[simp]
theorem coe_top_subtypeIsTarskian :
    ((⊤ : { R : ConsequenceRel L // R.IsTarskian }) : ConsequenceRel L) = ⊤ := rfl

@[simp]
theorem coe_inf_subtypeIsTarskian (R₁ R₂ : { R : ConsequenceRel L // R.IsTarskian }) :
    ((R₁ ⊓ R₂ : { R : ConsequenceRel L // R.IsTarskian }) : ConsequenceRel L) = R₁.1 ⊓ R₂.1 := rfl

@[simp]
theorem coe_sInf_subtypeIsTarskian (S : Set { R : ConsequenceRel L // R.IsTarskian }) :
    ((sInf S : { R : ConsequenceRel L // R.IsTarskian }) : ConsequenceRel L) =
      sInf (Subtype.val '' S) := rfl

@[simp]
theorem coe_iInf_subtypeIsTarskian {ι : Sort*}
    (f : ι → { R : ConsequenceRel L // R.IsTarskian }) :
    ((⨅ i, f i : { R : ConsequenceRel L // R.IsTarskian }) : ConsequenceRel L) =
      ⨅ i, (f i : ConsequenceRel L) := by
  change sInf (Subtype.val '' Set.range f) = ⨅ i, (f i : ConsequenceRel L)
  rw [← Set.range_comp, sInf_range]
  rfl

/-- Under a Tarskian consequence relation `R`, `R.IsTheory` coincides with fixed points of
`R.conseq` (`{ T : Set L | R.IsTheory T } = { T : Set L | R.conseq T = T }`). -/
theorem IsTarskian.setOf_isTheory_eq {R : ConsequenceRel L} (hR : R.IsTarskian) :
    { T : Set L | R.IsTheory T } = { T : Set L | R.conseq T = T } :=
  Set.ext fun _ ↦ hR.isReflexive.isTheory_iff_conseq_eq

/-- Under a Tarskian consequence relation `R`, every consequence set `R.conseq Γ` is an
`R`-theory. -/
theorem IsTarskian.isTheory_conseq {R : ConsequenceRel L} (hR : R.IsTarskian) (Γ : Set L) :
    R.IsTheory (R.conseq Γ) :=
  hR.isTransitive.isTheory_conseq Γ

/-- For any monotone consequence relation `R`, the family of `R`-theories (`R.conseq T ⊆ T`) is
closed under arbitrary intersections `⋂₀ 𝒯` (including `𝒯 = ∅`). -/
theorem IsMonotone.isTheory_sInter {R : ConsequenceRel L} (hR : R.IsMonotone)
    {𝒯 : Set (Set L)} (h𝒯 : ∀ T ∈ 𝒯, R.IsTheory T) :
    R.IsTheory (⋂₀ 𝒯) :=
  isTheory_iff.mpr fun _ hα ↦
    Set.mem_sInter.mpr fun T hT ↦
      isTheory_iff.mp (h𝒯 T hT) (hR.conseq_mono (fun _ hx ↦ Set.mem_sInter.mp hx T hT) hα)

/-- For any Tarskian consequence relation `R`, the family of `R`-theories is closed under arbitrary
intersections `⋂₀ 𝒯`. -/
theorem IsTarskian.isTheory_sInter {R : ConsequenceRel L} (hR : R.IsTarskian)
    {𝒯 : Set (Set L)} (h𝒯 : ∀ T ∈ 𝒯, R.IsTheory T) :
    R.IsTheory (⋂₀ 𝒯) :=
  hR.isMonotone.isTheory_sInter h𝒯

/-- Under a Tarskian consequence relation `R`, `R.conseq Γ` equals the intersection of all
`R`-theories containing `Γ`. -/
theorem IsTarskian.conseq_eq_sInter_theories {R : ConsequenceRel L} (hR : R.IsTarskian)
    (Γ : Set L) :
    R.conseq Γ = ⋂₀ { T : Set L | R.IsTheory T ∧ Γ ⊆ T } := by
  refine Set.Subset.antisymm (fun _ hα ↦ Set.mem_sInter.mpr fun T ⟨hT, hΓT⟩ ↦ ?_)
    (fun _ hα ↦ Set.mem_sInter.mp hα (R.conseq Γ) ⟨hR.isTheory_conseq Γ,
      hR.isReflexive.subset_conseq Γ⟩)
  exact isTheory_iff.mp hT (hR.isMonotone.conseq_mono hΓT hα)

/-- Under a Tarskian consequence relation `R`, `Γ` entails `α` if and only if `α` belongs to every
`R`-theory containing `Γ`. -/
theorem IsTarskian.entails_iff_forall_isTheory {R : ConsequenceRel L} (hR : R.IsTarskian)
    {Γ : Set L} {α : L} :
    R.entails Γ α ↔ ∀ T : Set L, R.IsTheory T → Γ ⊆ T → α ∈ T := by
  rw [← mem_conseq_iff, hR.conseq_eq_sInter_theories, Set.mem_sInter]
  exact ⟨fun h T hT hΓ ↦ h T ⟨hT, hΓ⟩, fun h T ⟨hT, hΓ⟩ ↦ h T hT hΓ⟩

/-- Operator union characterization of finitarity: `R` is finitary if and only if for every
`Γ : Set L`, `R.conseq Γ` is the union of `R.conseq ↑Δ` over all finite subsets `Δ` of `Γ`. -/
theorem isFinitary_iff_conseq_eq_iUnion {R : ConsequenceRel L} :
    R.IsFinitary ↔
      ∀ Γ : Set L, R.conseq Γ = ⋃ (Δ : Finset L) (_ : (↑Δ : Set L) ⊆ Γ), R.conseq (↑Δ) := by
  rw [isFinitary_iff]
  constructor
  · intro hR Γ
    ext α
    simp only [mem_conseq_iff, Set.mem_iUnion, exists_prop]
    exact @hR Γ α
  · intro h Γ α
    simpa only [mem_conseq_iff, Set.mem_iUnion, exists_prop] using Set.ext_iff.mp (h Γ) α

end MooreAndFinitary

end ConsequenceRel

/-! ### Cumulative-cut characterization of `q`-consequence and separation from set-cut -/

namespace QConsequenceOp

section CumulativeCut

variable {L : Type u}

/-- Every `q`-consequence operator `W` is idempotent at the empty premise set (`W (W ∅) = W ∅`). -/
@[simp, grind =]
theorem apply_apply_empty (W : QConsequenceOp L) : W (W ∅) = W ∅ := by
  simpa using W.apply_union_self ∅

/-- Cumulative cut for a `q`-consequence operator: if `Δ ⊆ Γ ∪ W Γ`, then `W Δ ⊆ W Γ`. -/
theorem apply_subset_of_subset_union (W : QConsequenceOp L) {Γ Δ : Set L} (h : Δ ⊆ Γ ∪ W Γ) :
    W Δ ⊆ W Γ :=
  (W.monotone h).trans_eq (W.apply_union_self Γ)

/-- Cumulative-cut characterization of Malinowski `q`-consequence operators: an operator
`W : Set L → Set L` is monotone and satisfies `∀ Γ, W (Γ ∪ W Γ) = W Γ` if and only if it is
monotone and satisfies cumulative cut `∀ Γ Δ, Δ ⊆ Γ ∪ W Γ → W Δ ⊆ W Γ`. -/
theorem isQConsequence_iff_cumulativeCut (W : Set L → Set L) :
    (Monotone W ∧ ∀ Γ : Set L, W (Γ ∪ W Γ) = W Γ) ↔
      (Monotone W ∧ ∀ Γ Δ : Set L, Δ ⊆ Γ ∪ W Γ → W Δ ⊆ W Γ) := by
  constructor
  · rintro ⟨hmono, hquasi⟩
    exact ⟨hmono, fun Γ Δ hΔ ↦ (hmono hΔ).trans_eq (hquasi Γ)⟩
  · rintro ⟨hmono, hcut⟩
    exact ⟨hmono, fun Γ ↦
      Set.Subset.antisymm (hcut Γ (Γ ∪ W Γ) Set.Subset.rfl) (hmono Set.subset_union_left)⟩

/-- Explicit operator separating monotone sub-idempotence (`U (U Γ) ⊆ U Γ`) from quasi-idempotence
(`U (Γ ∪ U Γ) = U Γ`) for two distinct elements `a ≠ b` of `L`: `U Γ = {a, b}` when `{a, b} ⊆ Γ`,
`U Γ = {b}` when `a ∈ Γ` and `b ∉ Γ`, and `U Γ = ∅` when `a ∉ Γ`. -/
@[expose]
def subIdempotentCounterexample (a b : L) (Γ : Set L) : Set L :=
  { x : L | (x = b ∧ a ∈ Γ) ∨ (x = a ∧ a ∈ Γ ∧ b ∈ Γ) }

theorem subIdempotentCounterexample_def (a b : L) (Γ : Set L) :
    subIdempotentCounterexample a b Γ =
      { x : L | (x = b ∧ a ∈ Γ) ∨ (x = a ∧ a ∈ Γ ∧ b ∈ Γ) } := rfl

@[simp, grind =]
theorem mem_subIdempotentCounterexample_iff {a b x : L} {Γ : Set L} :
    x ∈ subIdempotentCounterexample a b Γ ↔
      (x = b ∧ a ∈ Γ) ∨ (x = a ∧ a ∈ Γ ∧ b ∈ Γ) := Iff.rfl

/-- `subIdempotentCounterexample a b` is monotone for all `a b : L`. -/
theorem monotone_subIdempotentCounterexample (a b : L) :
    Monotone (subIdempotentCounterexample a b) := by
  rintro Γ Δ hΓΔ x (⟨rfl, ha⟩ | ⟨rfl, ha, hb⟩)
  · exact Or.inl ⟨rfl, hΓΔ ha⟩
  · exact Or.inr ⟨rfl, hΓΔ ha, hΓΔ hb⟩

/-- When `a ≠ b`, `subIdempotentCounterexample a b` is sub-idempotent (`U (U Γ) ⊆ U Γ`). -/
theorem subIdempotentCounterexample_idem_subset {a b : L} (hab : a ≠ b) (Γ : Set L) :
    subIdempotentCounterexample a b (subIdempotentCounterexample a b Γ) ⊆
      subIdempotentCounterexample a b Γ := by
  intro x hx
  have haU : a ∈ subIdempotentCounterexample a b Γ := by
    rcases hx with ⟨-, ha⟩ | ⟨-, ha, -⟩ <;> exact ha
  have hΓ : a ∈ Γ ∧ b ∈ Γ := by
    rcases haU with ⟨heq, -⟩ | ⟨-, ha, hb⟩
    · exact absurd heq hab
    · exact ⟨ha, hb⟩
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl ⟨rfl, hΓ.1⟩
  · exact Or.inr ⟨rfl, hΓ.1, hΓ.2⟩

/-- When `a ≠ b`, `subIdempotentCounterexample a b` violates quasi-idempotence at `Γ = {a}`. -/
theorem subIdempotentCounterexample_union_self_ne {a b : L} (hab : a ≠ b) :
    subIdempotentCounterexample a b ({a} ∪ subIdempotentCounterexample a b {a}) ≠
      subIdempotentCounterexample a b {a} := by
  intro h
  have hb : b ∈ subIdempotentCounterexample a b {a} := Or.inl ⟨rfl, Set.mem_singleton a⟩
  have ha_mem : a ∈ subIdempotentCounterexample a b ({a} ∪ subIdempotentCounterexample a b {a}) :=
    Or.inr ⟨rfl, Or.inl (Set.mem_singleton a), Or.inr hb⟩
  rcases (h ▸ ha_mem : a ∈ subIdempotentCounterexample a b {a}) with ⟨heq, -⟩ | ⟨-, -, hba⟩
  · exact hab heq
  · exact hab (Set.mem_singleton_iff.mp hba).symm

/-- On every nontrivial carrier `L`, there exists a monotone sub-idempotent operator
`U : Set L → Set L` whose induced consequence relation is monotone and transitive, yet `U` fails
quasi-idempotence `∀ Γ, U (Γ ∪ U Γ) = U Γ` and is therefore not a `q`-consequence operator. -/
theorem exists_monotone_subIdempotent_not_quasiIdempotent [Nontrivial L] :
    ∃ U : Set L → Set L,
      Monotone U ∧
        (∀ Γ : Set L, U (U Γ) ⊆ U Γ) ∧
        (ConsequenceRel.ofRel fun Γ α ↦ α ∈ U Γ).IsMonotone ∧
        (ConsequenceRel.ofRel fun Γ α ↦ α ∈ U Γ).IsTransitive ∧
        ∃ Γ : Set L, U (Γ ∪ U Γ) ≠ U Γ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  refine ⟨subIdempotentCounterexample a b, monotone_subIdempotentCounterexample a b,
    subIdempotentCounterexample_idem_subset hab,
    ConsequenceRel.isMonotone_iff.mpr fun _ _ hΓ _ hα ↦
      monotone_subIdempotentCounterexample a b hΓ hα,
    ConsequenceRel.isTransitive_iff.mpr fun Γ _ _ hΔ hα ↦
      subIdempotentCounterexample_idem_subset hab Γ
        (monotone_subIdempotentCounterexample a b hΔ hα),
    ⟨{a}, subIdempotentCounterexample_union_self_ne hab⟩⟩

end CumulativeCut

end QConsequenceOp

/-! ### Distributive bisemilattice laws and semilattice order opposition -/

namespace WithInfectious

section DistribBisemilattice

variable {H : Type u} [DistribLattice H]

/-- Over a distributive lattice `H` (in particular, any Heyting algebra), `hAnd` left-distributes
over `hOr` on `WithInfectious H`. -/
theorem hAnd_hOr_distrib_left (x y z : WithInfectious H) :
    hAnd x (hOr y z) = hOr (hAnd x y) (hAnd x z) := by
  cases x <;> cases y <;> cases z <;> simp [inf_sup_left]

/-- Over a distributive lattice `H` (in particular, any Heyting algebra), `hOr` left-distributes
over `hAnd` on `WithInfectious H`. -/
theorem hOr_hAnd_distrib_left (x y z : WithInfectious H) :
    hOr x (hAnd y z) = hAnd (hOr x y) (hOr x z) := by
  cases x <;> cases y <;> cases z <;> simp [sup_inf_left]

end DistribBisemilattice

section SemilatticeOrders

/-- Meet-semilattice relation `x ≤_⊓ y` on `WithInfectious H`, defined by `hAnd x y = x`. -/
@[expose]
def meetLE {H : Type u} [Min H] (x y : WithInfectious H) : Prop :=
  hAnd x y = x

/-- Join-semilattice relation `x ≤_⊔ y` on `WithInfectious H`, defined by `hOr x y = y`. -/
@[expose]
def joinLE {H : Type u} [Max H] (x y : WithInfectious H) : Prop :=
  hOr x y = y

theorem meetLE_def {H : Type u} [Min H] (x y : WithInfectious H) :
    meetLE x y = (hAnd x y = x) := rfl

@[simp, grind =]
theorem meetLE_iff {H : Type u} [Min H] {x y : WithInfectious H} :
    meetLE x y ↔ hAnd x y = x := Iff.rfl

/-- The infectious element `infectious` is least under `meetLE`. -/
theorem infectious_meetLE {H : Type u} [Min H] (x : WithInfectious H) : meetLE infectious x :=
  hAnd_infectious_left x

theorem joinLE_def {H : Type u} [Max H] (x y : WithInfectious H) :
    joinLE x y = (hOr x y = y) := rfl

@[simp, grind =]
theorem joinLE_iff {H : Type u} [Max H] {x y : WithInfectious H} :
    joinLE x y ↔ hOr x y = y := Iff.rfl

/-- The infectious element `infectious` is greatest under `joinLE`. -/
theorem joinLE_infectious {H : Type u} [Max H] (x : WithInfectious H) : joinLE x infectious :=
  hOr_infectious_right x

/-- `meetLE` is reflexive over any meet-semilattice `H`. -/
theorem meetLE_refl {H : Type u} [SemilatticeInf H] (x : WithInfectious H) : meetLE x x :=
  hAnd_idem x

/-- `meetLE` is antisymmetric over any meet-semilattice `H`. -/
theorem meetLE_antisymm {H : Type u} [SemilatticeInf H] {x y : WithInfectious H}
    (hxy : meetLE x y) (hyx : meetLE y x) : x = y :=
  (meetLE_iff.mp hxy).symm.trans ((hAnd_comm x y).trans (meetLE_iff.mp hyx))

/-- `meetLE` is transitive over any meet-semilattice `H`. -/
theorem meetLE_trans {H : Type u} [SemilatticeInf H] {x y z : WithInfectious H}
    (hxy : meetLE x y) (hyz : meetLE y z) : meetLE x z := by
  rw [meetLE_iff] at hxy hyz ⊢
  rw [← hxy, hAnd_assoc, hyz]

/-- `joinLE` is reflexive over any join-semilattice `H`. -/
theorem joinLE_refl {H : Type u} [SemilatticeSup H] (x : WithInfectious H) : joinLE x x :=
  hOr_idem x

/-- `joinLE` is antisymmetric over any join-semilattice `H`. -/
theorem joinLE_antisymm {H : Type u} [SemilatticeSup H] {x y : WithInfectious H}
    (hxy : joinLE x y) (hyx : joinLE y x) : x = y :=
  (joinLE_iff.mp hyx).symm.trans ((hOr_comm y x).trans (joinLE_iff.mp hxy))

/-- `joinLE` is transitive over any join-semilattice `H`. -/
theorem joinLE_trans {H : Type u} [SemilatticeSup H] {x y z : WithInfectious H}
    (hxy : joinLE x y) (hyz : joinLE y z) : joinLE x z := by
  rw [joinLE_iff] at hxy hyz ⊢
  rw [← hyz, ← hOr_assoc, hxy]

/-- Whenever `H` is nonempty, `meetLE` and `joinLE` on `WithInfectious H` do not coincide. -/
theorem meetLE_ne_joinLE {H : Type u} [Min H] [Max H] [Nonempty H] :
    meetLE (H := H) ≠ joinLE (H := H) := by
  obtain ⟨a⟩ := ‹Nonempty H›
  intro h
  have hle : joinLE infectious (val a) := h ▸ infectious_meetLE (val a)
  rw [joinLE_iff, hOr_infectious_left] at hle
  exact infectious_ne_val a hle

/-- Over any carrier `H` with `Min`, `Max`, and `Bot` (in particular, any bounded lattice or
Heyting algebra), `meetLE` and `joinLE` on `WithInfectious H` do not coincide. -/
theorem meetLE_ne_joinLE_of_bot {H : Type u} [Min H] [Max H] [Bot H] :
    meetLE (H := H) ≠ joinLE (H := H) :=
  let _ : Nonempty H := ⟨⊥⟩
  meetLE_ne_joinLE

/-- Contamination of bottom absorption: `hAnd (val ⊥) (hOr (val ⊥) infectious) = infectious`. -/
@[grind =]
theorem hAnd_bot_hOr_bot_infectious {H : Type u} [Min H] [Max H] [Bot H] :
    hAnd (val (⊥ : H)) (hOr (val ⊥) infectious) = infectious := by
  simp

/-- Bottom absorption fails on `WithInfectious H`:
`hAnd (val ⊥) (hOr (val ⊥) infectious) ≠ val ⊥`. -/
theorem hAnd_bot_hOr_bot_infectious_ne_bot {H : Type u} [Min H] [Max H] [Bot H] :
    hAnd (val (⊥ : H)) (hOr (val ⊥) infectious) ≠ val ⊥ := by
  simp [infectious_ne_val]

end SemilatticeOrders

end WithInfectious

namespace WeakKleene

/-- Weak Kleene conjunction left-distributes over Weak Kleene disjunction. -/
theorem wkAnd_wkOr_distrib_left (x y z : WeakKleene) :
    wkAnd x (wkOr y z) = wkOr (wkAnd x y) (wkAnd x z) := by
  rw [← hAnd_eq_wkAnd, ← hOr_eq_wkOr, WithInfectious.hAnd_hOr_distrib_left]

/-- Weak Kleene disjunction left-distributes over Weak Kleene conjunction. -/
theorem wkOr_wkAnd_distrib_left (x y z : WeakKleene) :
    wkOr x (wkAnd y z) = wkAnd (wkOr x y) (wkOr x z) := by
  rw [← hAnd_eq_wkAnd, ← hOr_eq_wkOr, WithInfectious.hOr_hAnd_distrib_left]

end WeakKleene

/-! ### Logical matrices, Łoś–Suszko–Wójcicki completeness, and infectious matrices -/

/-- A **logical matrix** on a truth-value carrier `A`, specified by its subset `designated : Set A`
of designated truth values. -/
@[ext]
structure LogicalMatrix (A : Type v) : Type v where
  /-- The subset of designated truth values in `A`. -/
  designated : Set A

namespace LogicalMatrix

section Basic

variable {L : Type u} {A : Type v}

/-- A logical matrix `M` is **proper** if its designated set is nonempty and distinct from
`Set.univ`. -/
@[expose]
def IsProper (M : LogicalMatrix A) : Prop :=
  M.designated.Nonempty ∧ M.designated ≠ Set.univ

theorem isProper_def (M : LogicalMatrix A) :
    M.IsProper = (M.designated.Nonempty ∧ M.designated ≠ Set.univ) := rfl

@[simp, grind =]
theorem isProper_iff {M : LogicalMatrix A} :
    M.IsProper ↔ M.designated.Nonempty ∧ M.designated ≠ Set.univ := Iff.rfl

/-- The **semantic matrix consequence relation** induced on `L` by `M : LogicalMatrix A` and a
valuation family `Val : Set (L → A)`. -/
@[expose]
def consequenceRel (M : LogicalMatrix A) (Val : Set (L → A)) : ConsequenceRel L :=
  ConsequenceRel.ofRel fun Γ α ↦ ∀ v ∈ Val, (∀ γ ∈ Γ, v γ ∈ M.designated) → v α ∈ M.designated

theorem consequenceRel_def (M : LogicalMatrix A) (Val : Set (L → A)) :
    M.consequenceRel Val =
      ConsequenceRel.ofRel
        fun Γ α ↦ ∀ v ∈ Val, (∀ γ ∈ Γ, v γ ∈ M.designated) → v α ∈ M.designated :=
  rfl

@[simp, grind =]
theorem consequenceRel_entails (M : LogicalMatrix A) (Val : Set (L → A)) (Γ : Set L) (α : L) :
    (M.consequenceRel Val).entails Γ α ↔
      ∀ v ∈ Val, (∀ γ ∈ Γ, v γ ∈ M.designated) → v α ∈ M.designated := Iff.rfl

/-- Every matrix consequence relation `M.consequenceRel Val` is reflexive. -/
@[simp]
theorem isReflexive_consequenceRel (M : LogicalMatrix A) (Val : Set (L → A)) :
    (M.consequenceRel Val).IsReflexive :=
  ConsequenceRel.isReflexive_iff.mpr fun _ _ hα _ _ hΓ ↦ hΓ _ hα

/-- Every matrix consequence relation `M.consequenceRel Val` is monotone. -/
@[simp]
theorem isMonotone_consequenceRel (M : LogicalMatrix A) (Val : Set (L → A)) :
    (M.consequenceRel Val).IsMonotone :=
  ConsequenceRel.isMonotone_iff.mpr fun _ _ hΓΔ _ hα v hv hΔ ↦
    hα v hv fun γ hγ ↦ hΔ γ (hΓΔ hγ)

/-- Every matrix consequence relation `M.consequenceRel Val` is transitive (satisfies set-cut). -/
@[simp]
theorem isTransitive_consequenceRel (M : LogicalMatrix A) (Val : Set (L → A)) :
    (M.consequenceRel Val).IsTransitive :=
  ConsequenceRel.isTransitive_iff.mpr fun _ _ _ hΔ hα v hv hΓ ↦
    hα v hv fun σ hσ ↦ hΔ σ hσ v hv hΓ

/-- **Universal Tarskianity of matrix consequence**: `M.consequenceRel Val` is Tarskian for every
logical matrix `M` and valuation family `Val`. -/
theorem isTarskian_consequenceRel (M : LogicalMatrix A) (Val : Set (L → A)) :
    (M.consequenceRel Val).IsTarskian :=
  ConsequenceRel.isTarskian_iff.mpr ⟨M.isReflexive_consequenceRel Val,
    M.isMonotone_consequenceRel Val, M.isTransitive_consequenceRel Val⟩

/-- Enlarging the valuation family `Val` shrinks `M.consequenceRel Val`. -/
theorem consequenceRel_anti {M : LogicalMatrix A} {Val₁ Val₂ : Set (L → A)}
    (h : Val₁ ⊆ Val₂) : M.consequenceRel Val₂ ≤ M.consequenceRel Val₁ :=
  ConsequenceRel.le_iff.mpr fun _ _ h₂ v hv ↦ h₂ v (h hv)

end Basic

/-- The classical two-valued logical matrix `({false, true}, {true})` on `Bool`. -/
@[expose]
def boolMatrix : LogicalMatrix Bool := ⟨{true}⟩

theorem boolMatrix_def : boolMatrix = ⟨{true}⟩ := rfl

@[simp, grind =]
theorem mem_boolMatrix_iff {b : Bool} : b ∈ boolMatrix.designated ↔ b = true :=
  Set.mem_singleton_iff

/-- The classical two-valued matrix `boolMatrix` is proper. -/
theorem isProper_boolMatrix : boolMatrix.IsProper := by
  refine ⟨⟨true, rfl⟩, fun h ↦ ?_⟩
  exact Bool.false_ne_true (mem_boolMatrix_iff.mp (h ▸ Set.mem_univ false))

end LogicalMatrix

namespace ConsequenceRel

/-- **Łoś–Suszko–Wójcicki two-valued matrix completeness**: an abstract consequence relation `R` on
`L` is Tarskian if and only if `R = LogicalMatrix.boolMatrix.consequenceRel Val` for some family
`Val : Set (L → Bool)` of two-valued valuations. -/
theorem isTarskian_iff_exists_boolMatrix {L : Type u} (R : ConsequenceRel L) :
    R.IsTarskian ↔ ∃ Val : Set (L → Bool), R = LogicalMatrix.boolMatrix.consequenceRel Val := by
  constructor
  · intro hR
    classical
    refine ⟨{ v : L → Bool | ∃ T : Set L, R.IsTheory T ∧ ∀ α, v α = decide (α ∈ T) }, ?_⟩
    ext Γ α
    rw [hR.entails_iff_forall_isTheory, LogicalMatrix.consequenceRel_entails]
    constructor
    · rintro h v ⟨T, hT, hv⟩ hΓ
      rw [LogicalMatrix.mem_boolMatrix_iff, hv α, decide_eq_true_eq]
      refine h T hT fun γ hγ ↦ ?_
      have hγ' := LogicalMatrix.mem_boolMatrix_iff.mp (hΓ γ hγ)
      rwa [hv γ, decide_eq_true_eq] at hγ'
    · intro h T hT hΓT
      have hv := h (fun β ↦ decide (β ∈ T)) ⟨T, hT, fun _ ↦ rfl⟩ fun γ hγ ↦ by
        rw [LogicalMatrix.mem_boolMatrix_iff, decide_eq_true_eq]
        exact hΓT hγ
      rwa [LogicalMatrix.mem_boolMatrix_iff, decide_eq_true_eq] at hv
  · rintro ⟨Val, rfl⟩
    exact LogicalMatrix.boolMatrix.isTarskian_consequenceRel Val

/-- **Łoś–Suszko–Wójcicki general matrix completeness**: `R` is Tarskian if and only if
`R = M.consequenceRel Val` for some `A : Type v`, `M : LogicalMatrix A`, and `Val : Set (L → A)`. -/
theorem isTarskian_iff_exists_logicalMatrix {L : Type u} (R : ConsequenceRel L) :
    R.IsTarskian ↔
      ∃ (A : Type v) (M : LogicalMatrix A) (Val : Set (L → A)), R = M.consequenceRel Val := by
  constructor
  · intro hR
    obtain ⟨Val, rfl⟩ := (isTarskian_iff_exists_boolMatrix R).mp hR
    refine ⟨ULift.{v} Bool, ⟨{ULift.up true}⟩,
      (fun (v : L → Bool) x ↦ ULift.up (v x)) '' Val, ?_⟩
    ext Γ α
    simp
  · rintro ⟨_, M, Val, rfl⟩
    exact M.isTarskian_consequenceRel Val

end ConsequenceRel

/-! ### Infectious logical matrices on `WithInfectious` and `WeakKleene` -/

namespace WithInfectious

section InfectiousMatrices

variable {A : Type u}

/-- The **designated-infectious matrix** `(A_ω, D ∪ {ω})` on `WithInfectious A`. -/
@[expose]
def designatedMatrix (D : Set A) : LogicalMatrix (WithInfectious A) :=
  ⟨(val '' D) ∪ {infectious}⟩

theorem designatedMatrix_def (D : Set A) :
    designatedMatrix D = ⟨(val '' D) ∪ {infectious}⟩ := rfl

theorem mem_designatedMatrix_iff {D : Set A} {x : WithInfectious A} :
    x ∈ (designatedMatrix D).designated ↔ (∃ a ∈ D, val a = x) ∨ x = infectious := by
  simp [designatedMatrix_def, or_comm]

@[simp, grind =]
theorem val_mem_designatedMatrix_iff {D : Set A} {a : A} :
    val a ∈ (designatedMatrix D).designated ↔ a ∈ D := by
  simp [designatedMatrix_def, val_ne_infectious]

@[simp]
theorem infectious_mem_designatedMatrix (D : Set A) :
    infectious ∈ (designatedMatrix D).designated :=
  Or.inr rfl

/-- `designatedMatrix D` is proper if and only if `D ≠ Set.univ`. -/
theorem isProper_designatedMatrix_iff {D : Set A} :
    (designatedMatrix D).IsProper ↔ D ≠ Set.univ := by
  rw [LogicalMatrix.isProper_iff]
  refine ⟨fun ⟨_, hne⟩ hD ↦ hne ?_, fun hD ↦ ⟨⟨infectious, infectious_mem_designatedMatrix D⟩, ?_⟩⟩
  · ext x
    cases x <;> simp [hD]
  · intro huniv
    apply hD
    ext a
    simpa [huniv] using (val_mem_designatedMatrix_iff (D := D) (a := a)).symm

/-- The **strict Bochvar matrix** `(A_ω, D)` on `WithInfectious A` excluding `infectious`. -/
@[expose]
def strictMatrix (D : Set A) : LogicalMatrix (WithInfectious A) :=
  ⟨val '' D⟩

theorem strictMatrix_def (D : Set A) : strictMatrix D = ⟨val '' D⟩ := rfl

@[simp, grind =]
theorem val_mem_strictMatrix_iff {D : Set A} {a : A} :
    val a ∈ (strictMatrix D).designated ↔ a ∈ D := by
  simp [strictMatrix_def]

@[simp]
theorem infectious_notMem_strictMatrix (D : Set A) :
    infectious ∉ (strictMatrix D).designated := by
  rintro ⟨a, -, h⟩
  exact val_ne_infectious a h

/-- `strictMatrix D` is proper if and only if `D` is nonempty. -/
theorem isProper_strictMatrix_iff {D : Set A} :
    (strictMatrix D).IsProper ↔ D.Nonempty := by
  rw [LogicalMatrix.isProper_iff]
  refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨⟨val a, a, ha, rfl⟩, ?_⟩⟩
  · rintro ⟨⟨_, a, ha, -⟩, -⟩
    exact ⟨a, ha⟩
  · intro huniv
    exact infectious_notMem_strictMatrix D (huniv ▸ Set.mem_univ infectious)

end InfectiousMatrices

section IPWKMatrix

/-- The **Intuitionistic Paraconsistent Weak Kleene matrix** `(H_ω, {⊤, ω})` over `[Top H]`. -/
@[expose]
def ipwkMatrix (H : Type u) [Top H] : LogicalMatrix (WithInfectious H) :=
  designatedMatrix {(⊤ : H)}

theorem ipwkMatrix_def (H : Type u) [Top H] :
    ipwkMatrix H = designatedMatrix {(⊤ : H)} := rfl

/-- An element `x : WithInfectious H` is designated in `ipwkMatrix H` iff `x = val ⊤` or
`x = infectious`. -/
theorem mem_ipwkMatrix_iff {H : Type u} [Top H] {x : WithInfectious H} :
    x ∈ (ipwkMatrix H).designated ↔ x = .val ⊤ ∨ x = .infectious := by
  cases x <;> simp [ipwkMatrix_def, val_ne_infectious, infectious_ne_val]

@[simp]
theorem top_mem_ipwkMatrix (H : Type u) [Top H] :
    val (⊤ : H) ∈ (ipwkMatrix H).designated := by
  simp [ipwkMatrix_def]

@[simp]
theorem infectious_mem_ipwkMatrix (H : Type u) [Top H] :
    infectious ∈ (ipwkMatrix H).designated := by
  simp [ipwkMatrix_def]

/-- Over any Heyting algebra `H`, `hImp (val ⊥) x` is designated in `ipwkMatrix H` for all `x`. -/
theorem hImp_bot_mem_ipwkMatrix {H : Type u} [HeytingAlgebra H] (x : WithInfectious H) :
    hImp (.val ⊥) x ∈ (ipwkMatrix H).designated :=
  mem_ipwkMatrix_iff.mpr (hImp_bot_left_eq_top_or_infectious x)

/-- Over a bounded partial order `H`, `val ⊥` is undesignated in `ipwkMatrix H` if and only if
`Nontrivial H`. -/
theorem bot_notMem_ipwkMatrix_iff {H : Type u} [PartialOrder H] [BoundedOrder H] :
    (.val (⊥ : H)) ∉ (ipwkMatrix H).designated ↔ Nontrivial H := by
  rw [mem_ipwkMatrix_iff, not_or]
  simp only [val_inj, val_ne_infectious, not_false_eq_true, and_true]
  rw [← not_subsingleton_iff_nontrivial, ← subsingleton_iff_bot_eq_top]

/-- `ipwkMatrix H` is proper if and only if `H` is nontrivial. -/
theorem isProper_ipwkMatrix_iff {H : Type u} [Top H] :
    (ipwkMatrix H).IsProper ↔ Nontrivial H := by
  rw [ipwkMatrix_def, isProper_designatedMatrix_iff]
  constructor
  · intro h
    refine ⟨⟨⊤, ?_⟩⟩
    by_contra! hall
    exact h (Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (hall x).symm)
  · intro _ h
    obtain ⟨x, hx⟩ := exists_ne (⊤ : H)
    exact hx (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ x))

end IPWKMatrix

end WithInfectious

namespace WeakKleene

/-- The **Paraconsistent Weak Kleene matrix** `(WK, {1, ω})`. -/
@[expose]
def pwkMatrix : LogicalMatrix WeakKleene :=
  WithInfectious.designatedMatrix {true}

theorem pwkMatrix_def : pwkMatrix = WithInfectious.designatedMatrix {true} := rfl

@[simp]
theorem zero_notMem_pwkMatrix : zero ∉ pwkMatrix.designated := by
  simp [pwkMatrix_def, zero_def]

@[simp]
theorem one_mem_pwkMatrix : one ∈ pwkMatrix.designated := by
  simp [pwkMatrix_def, one_def]

@[simp]
theorem omega_mem_pwkMatrix : omega ∈ pwkMatrix.designated := by
  simp [pwkMatrix_def, omega_def]

/-- An element of `WeakKleene` is designated in `pwkMatrix` iff it equals `one` or `omega`. -/
theorem mem_pwkMatrix_iff {x : WeakKleene} :
    x ∈ pwkMatrix.designated ↔ x = one ∨ x = omega := by
  rcases cases_weakKleene x with rfl | rfl | rfl
  · simp [zero_ne_one, zero_ne_omega]
  · simp
  · simp

/-- The Paraconsistent Weak Kleene matrix `pwkMatrix` is proper. -/
theorem isProper_pwkMatrix : pwkMatrix.IsProper := by
  rw [pwkMatrix_def, WithInfectious.isProper_designatedMatrix_iff]
  intro h
  have hf : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp hf)

/-- The **Bochvar strict matrix** `(WK, {1})` with sole designated value `one`. -/
@[expose]
def bochvarMatrix : LogicalMatrix WeakKleene :=
  WithInfectious.strictMatrix {true}

theorem bochvarMatrix_def : bochvarMatrix = WithInfectious.strictMatrix {true} := rfl

@[simp]
theorem one_mem_bochvarMatrix : one ∈ bochvarMatrix.designated := by
  simp [bochvarMatrix_def, one_def]

@[simp]
theorem omega_notMem_bochvarMatrix : omega ∉ bochvarMatrix.designated := by
  simp [bochvarMatrix_def, omega_def]

@[simp]
theorem zero_notMem_bochvarMatrix : zero ∉ bochvarMatrix.designated := by
  simp [bochvarMatrix_def, zero_def]

/-- An element of `WeakKleene` is designated in `bochvarMatrix` iff it equals `one`. -/
theorem mem_bochvarMatrix_iff {x : WeakKleene} :
    x ∈ bochvarMatrix.designated ↔ x = one := by
  rcases cases_weakKleene x with rfl | rfl | rfl
  · simp [zero_ne_one]
  · simp [one_ne_omega.symm]
  · simp

/-- The Bochvar matrix `bochvarMatrix` is proper. -/
theorem isProper_bochvarMatrix : bochvarMatrix.IsProper := by
  rw [bochvarMatrix_def, WithInfectious.isProper_strictMatrix_iff]
  exact ⟨true, rfl⟩

end WeakKleene

/-! ### Propositional formulas and PWK vs. Bochvar matrix separation -/

/-- Constant-free propositional formulas over an atom carrier `P` in `{¬, ∧, ∨, →}`. -/
inductive KleeneFormula (P : Type u) : Type u where
  /-- Propositional variable `p : P`. -/
  | var (p : P) : KleeneFormula P
  /-- Negation `¬φ`. -/
  | neg (φ : KleeneFormula P) : KleeneFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : KleeneFormula P) : KleeneFormula P
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : KleeneFormula P) : KleeneFormula P
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : KleeneFormula P) : KleeneFormula P
  deriving DecidableEq

namespace KleeneFormula

variable {P : Type u}

/-- Classical two-valued Boolean evaluation of `KleeneFormula P`. -/
@[expose]
def evalBool (w : P → Bool) : KleeneFormula P → Bool
  | var p => w p
  | neg φ => !(evalBool w φ)
  | and φ ψ => evalBool w φ && evalBool w ψ
  | or φ ψ => evalBool w φ || evalBool w ψ
  | imp φ ψ => !(evalBool w φ) || evalBool w ψ

theorem evalBool_def (w : P → Bool) (φ : KleeneFormula P) :
    φ.evalBool w = match φ with
      | var p => w p
      | neg ψ => !(ψ.evalBool w)
      | and ψ χ => ψ.evalBool w && χ.evalBool w
      | or ψ χ => ψ.evalBool w || χ.evalBool w
      | imp ψ χ => !(ψ.evalBool w) || χ.evalBool w := by
  cases φ <;> rfl

@[simp, grind =] theorem evalBool_var (w : P → Bool) (p : P) : (var p).evalBool w = w p := rfl

@[simp, grind =] theorem evalBool_neg (w : P → Bool) (φ : KleeneFormula P) :
    (neg φ).evalBool w = !(φ.evalBool w) := rfl

@[simp, grind =] theorem evalBool_and (w : P → Bool) (φ ψ : KleeneFormula P) :
    (and φ ψ).evalBool w = (φ.evalBool w && ψ.evalBool w) := rfl

@[simp, grind =] theorem evalBool_or (w : P → Bool) (φ ψ : KleeneFormula P) :
    (or φ ψ).evalBool w = (φ.evalBool w || ψ.evalBool w) := rfl

@[simp, grind =] theorem evalBool_imp (w : P → Bool) (φ ψ : KleeneFormula P) :
    (imp φ ψ).evalBool w = (!(φ.evalBool w) || ψ.evalBool w) := rfl

/-- Canonical syntactic embedding of constant-free propositional formulas `KleeneFormula P` into
modality-free polymodal formulas `ModalLogic.PolymodalFormula Empty P`. -/
@[expose]
def toPolymodalFormula : KleeneFormula P → ModalLogic.PolymodalFormula Empty P
  | var p => .var p
  | neg φ => φ.toPolymodalFormula.neg
  | and φ ψ => φ.toPolymodalFormula.and ψ.toPolymodalFormula
  | or φ ψ => φ.toPolymodalFormula.or ψ.toPolymodalFormula
  | imp φ ψ => φ.toPolymodalFormula.imp ψ.toPolymodalFormula

/-- Definitional expansion of `KleeneFormula.toPolymodalFormula`. -/
theorem toPolymodalFormula_def (φ : KleeneFormula P) :
    φ.toPolymodalFormula = match φ with
      | var p => .var p
      | neg ψ => ψ.toPolymodalFormula.neg
      | and ψ χ => ψ.toPolymodalFormula.and χ.toPolymodalFormula
      | or ψ χ => ψ.toPolymodalFormula.or χ.toPolymodalFormula
      | imp ψ χ => ψ.toPolymodalFormula.imp χ.toPolymodalFormula := by
  cases φ <;> rfl

@[simp, grind =] theorem toPolymodalFormula_var (p : P) :
    (var p).toPolymodalFormula = .var p := rfl

@[simp, grind =] theorem toPolymodalFormula_neg (φ : KleeneFormula P) :
    (neg φ).toPolymodalFormula = φ.toPolymodalFormula.neg := rfl

@[simp, grind =] theorem toPolymodalFormula_and (φ ψ : KleeneFormula P) :
    (and φ ψ).toPolymodalFormula = φ.toPolymodalFormula.and ψ.toPolymodalFormula := rfl

@[simp, grind =] theorem toPolymodalFormula_or (φ ψ : KleeneFormula P) :
    (or φ ψ).toPolymodalFormula = φ.toPolymodalFormula.or ψ.toPolymodalFormula := rfl

@[simp, grind =] theorem toPolymodalFormula_imp (φ ψ : KleeneFormula P) :
    (imp φ ψ).toPolymodalFormula = φ.toPolymodalFormula.imp ψ.toPolymodalFormula := rfl

/-- Boolean propositional evaluation of `φ.toPolymodalFormula` agrees with `φ.evalBool w` for
every vacuous box assignment `vBox`. -/
@[simp, grind =]
theorem propEval_toPolymodalFormula (w : P → Bool)
    (vBox : Empty → ModalLogic.PolymodalFormula Empty P → Bool) (φ : KleeneFormula P) :
    φ.toPolymodalFormula.propEval w vBox = φ.evalBool w := by
  induction φ with
  | var p => rfl
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ih₁, ih₂]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- A formula `φ : KleeneFormula P` is a **classical two-valued tautology** if its
modality-free embedding `φ.toPolymodalFormula` is a classical tautology in
`ModalLogic.PolymodalFormula`. -/
abbrev IsTautology (φ : KleeneFormula P) : Prop :=
  ModalLogic.PolymodalFormula.IsTautology φ.toPolymodalFormula

/-- Semantic characterization of `KleeneFormula.IsTautology`: `φ` is a classical two-valued
tautology if and only if `φ.evalBool w = true` for every Boolean valuation `w : P → Bool`. -/
@[grind =]
theorem isTautology_iff {φ : KleeneFormula P} :
    φ.IsTautology ↔ ∀ w : P → Bool, φ.evalBool w = true := by
  dsimp [IsTautology]
  rw [ModalLogic.PolymodalFormula.isTautology_iff_forall_propEval]
  simp only [propEval_toPolymodalFormula]
  exact ⟨fun h w ↦ h w Empty.elim, fun h w _ ↦ h w⟩

/-- Propositional equality characterization of `KleeneFormula.IsTautology` in terms of Boolean
valuations. -/
theorem isTautology_def (φ : KleeneFormula P) :
    φ.IsTautology = ∀ w : P → Bool, φ.evalBool w = true :=
  propext isTautology_iff

/-- Three-valued Weak Kleene homomorphic evaluation of `KleeneFormula P`. -/
@[expose]
def evalWK (v : P → WeakKleene) : KleeneFormula P → WeakKleene
  | var p => v p
  | neg φ => WeakKleene.wkNeg (evalWK v φ)
  | and φ ψ => WeakKleene.wkAnd (evalWK v φ) (evalWK v ψ)
  | or φ ψ => WeakKleene.wkOr (evalWK v φ) (evalWK v ψ)
  | imp φ ψ => WeakKleene.wkImp (evalWK v φ) (evalWK v ψ)

theorem evalWK_def (v : P → WeakKleene) (φ : KleeneFormula P) :
    φ.evalWK v = match φ with
      | var p => v p
      | neg ψ => WeakKleene.wkNeg (ψ.evalWK v)
      | and ψ χ => WeakKleene.wkAnd (ψ.evalWK v) (χ.evalWK v)
      | or ψ χ => WeakKleene.wkOr (ψ.evalWK v) (χ.evalWK v)
      | imp ψ χ => WeakKleene.wkImp (ψ.evalWK v) (χ.evalWK v) := by
  cases φ <;> rfl

@[simp, grind =] theorem evalWK_var (v : P → WeakKleene) (p : P) : (var p).evalWK v = v p := rfl

@[simp, grind =] theorem evalWK_neg (v : P → WeakKleene) (φ : KleeneFormula P) :
    (neg φ).evalWK v = WeakKleene.wkNeg (φ.evalWK v) := rfl

@[simp, grind =] theorem evalWK_and (v : P → WeakKleene) (φ ψ : KleeneFormula P) :
    (and φ ψ).evalWK v = WeakKleene.wkAnd (φ.evalWK v) (ψ.evalWK v) := rfl

@[simp, grind =] theorem evalWK_or (v : P → WeakKleene) (φ ψ : KleeneFormula P) :
    (or φ ψ).evalWK v = WeakKleene.wkOr (φ.evalWK v) (ψ.evalWK v) := rfl

@[simp, grind =] theorem evalWK_imp (v : P → WeakKleene) (φ ψ : KleeneFormula P) :
    (imp φ ψ).evalWK v = WeakKleene.wkImp (φ.evalWK v) (ψ.evalWK v) := rfl

/-- The set of propositional atoms occurring in `φ : KleeneFormula P`. -/
@[expose]
def varSet : KleeneFormula P → Set P
  | var p => {p}
  | neg φ => varSet φ
  | and φ ψ => varSet φ ∪ varSet ψ
  | or φ ψ => varSet φ ∪ varSet ψ
  | imp φ ψ => varSet φ ∪ varSet ψ

theorem varSet_def (φ : KleeneFormula P) :
    φ.varSet = match φ with
      | var p => {p}
      | neg ψ => ψ.varSet
      | and ψ χ => ψ.varSet ∪ χ.varSet
      | or ψ χ => ψ.varSet ∪ χ.varSet
      | imp ψ χ => ψ.varSet ∪ χ.varSet := by
  cases φ <;> rfl

@[simp, grind =] theorem varSet_var (p : P) : (var p).varSet = {p} := rfl

@[simp, grind =] theorem varSet_neg (φ : KleeneFormula P) : (neg φ).varSet = φ.varSet := rfl

@[simp, grind =] theorem varSet_and (φ ψ : KleeneFormula P) :
    (and φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] theorem varSet_or (φ ψ : KleeneFormula P) :
    (or φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] theorem varSet_imp (φ ψ : KleeneFormula P) :
    (imp φ ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Every constant-free formula `φ : KleeneFormula P` contains at least one atom. -/
theorem varSet_nonempty (φ : KleeneFormula P) : φ.varSet.Nonempty := by
  induction φ with
  | var p => exact ⟨p, rfl⟩
  | neg _ ih => exact ih
  | and _ _ ih₁ _ | or _ _ ih₁ _ | imp _ _ ih₁ _ => exact ih₁.mono Set.subset_union_left

/-- Weak Kleene evaluation `φ.evalWK v` depends only on the values of `v` on `φ.varSet`. -/
theorem evalWK_congr {φ : KleeneFormula P} {v₁ v₂ : P → WeakKleene}
    (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : φ.evalWK v₁ = φ.evalWK v₂ := by
  induction φ with
  | var p => exact h p (Set.mem_singleton p)
  | neg φ ih => simp [ih h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp [ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)]

/-- Variable contagion for Weak Kleene evaluation: `φ.evalWK v = WeakKleene.omega` iff some atom in
`φ.varSet` is assigned `WeakKleene.omega`. -/
theorem evalWK_eq_omega_iff (v : P → WeakKleene) (φ : KleeneFormula P) :
    φ.evalWK v = WeakKleene.omega ↔ ∃ p ∈ φ.varSet, v p = WeakKleene.omega := by
  induction φ with
  | var p => simp
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalWK_and, WeakKleene.wkAnd_eq_omega_iff, varSet_and, Set.mem_union, ih₁, ih₂]
    aesop
  | or φ ψ ih₁ ih₂ =>
    simp only [evalWK_or, WeakKleene.wkOr_eq_omega_iff, varSet_or, Set.mem_union, ih₁, ih₂]
    aesop
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalWK_imp, WeakKleene.wkImp_eq_omega_iff, varSet_imp, Set.mem_union, ih₁, ih₂]
    aesop

/-- Embedding a Boolean valuation `w : P → Bool` into `WeakKleene` commutes with evaluation. -/
theorem evalWK_comp_val (w : P → Bool) (φ : KleeneFormula P) :
    φ.evalWK (fun p ↦ WithInfectious.val (w p)) = WithInfectious.val (φ.evalBool w) := by
  induction φ with
  | var p => rfl
  | neg φ ih =>
    simp only [evalWK_neg, evalBool_neg, ih]
    cases φ.evalBool w <;> simp [← WeakKleene.zero_def, ← WeakKleene.one_def]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalWK_and, evalBool_and, ih₁, ih₂]
    cases φ.evalBool w <;> cases ψ.evalBool w <;>
      simp [← WeakKleene.zero_def, ← WeakKleene.one_def]
  | or φ ψ ih₁ ih₂ =>
    simp only [evalWK_or, evalBool_or, ih₁, ih₂]
    cases φ.evalBool w <;> cases ψ.evalBool w <;>
      simp [← WeakKleene.zero_def, ← WeakKleene.one_def]
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalWK_imp, evalBool_imp, ih₁, ih₂]
    cases hφ : φ.evalBool w <;> cases hψ : ψ.evalBool w
    · rw [← WeakKleene.zero_def, WeakKleene.wkImp_zero_zero, WeakKleene.one_def]; rfl
    · rw [← WeakKleene.zero_def, ← WeakKleene.one_def, WeakKleene.wkImp_zero_one]; rfl
    · rw [← WeakKleene.one_def, ← WeakKleene.zero_def, WeakKleene.wkImp_one_zero]; rfl
    · rw [← WeakKleene.one_def, WeakKleene.wkImp_one_one]; rfl

end KleeneFormula

section PWKSeparation

/-- Propositional consequence relation of **Paraconsistent Weak Kleene logic** (`PWK`) on
`KleeneFormula P`. -/
@[expose]
def pwkFormulaConseq (P : Type u) : ConsequenceRel (KleeneFormula P) :=
  WeakKleene.pwkMatrix.consequenceRel (Set.range KleeneFormula.evalWK)

theorem pwkFormulaConseq_def (P : Type u) :
    pwkFormulaConseq P = WeakKleene.pwkMatrix.consequenceRel (Set.range KleeneFormula.evalWK) :=
  rfl

@[simp, grind =]
theorem pwkFormulaConseq_entails {P : Type u} (Γ : Set (KleeneFormula P)) (φ : KleeneFormula P) :
    (pwkFormulaConseq P).entails Γ φ ↔
      ∀ v : P → WeakKleene,
        (∀ γ ∈ Γ, γ.evalWK v ∈ WeakKleene.pwkMatrix.designated) →
          φ.evalWK v ∈ WeakKleene.pwkMatrix.designated := by
  simp [pwkFormulaConseq_def]

/-- Propositional consequence relation of **Bochvar's internal logic** on `KleeneFormula P`. -/
@[expose]
def bochvarFormulaConseq (P : Type u) : ConsequenceRel (KleeneFormula P) :=
  WeakKleene.bochvarMatrix.consequenceRel (Set.range KleeneFormula.evalWK)

theorem bochvarFormulaConseq_def (P : Type u) :
    bochvarFormulaConseq P =
      WeakKleene.bochvarMatrix.consequenceRel (Set.range KleeneFormula.evalWK) := rfl

@[simp, grind =]
theorem bochvarFormulaConseq_entails {P : Type u} (Γ : Set (KleeneFormula P))
    (φ : KleeneFormula P) :
    (bochvarFormulaConseq P).entails Γ φ ↔
      ∀ v : P → WeakKleene,
        (∀ γ ∈ Γ, γ.evalWK v ∈ WeakKleene.bochvarMatrix.designated) →
          φ.evalWK v ∈ WeakKleene.bochvarMatrix.designated := by
  simp [bochvarFormulaConseq_def]

variable {P : Type u}

/-- **Theoremhood in PWK coincides with classical tautologies**: `∅ ⊨_PWK φ` holds if and only if
`φ` is a classical two-valued tautology. -/
theorem pwkFormulaConseq_entails_empty_iff (φ : KleeneFormula P) :
    (pwkFormulaConseq P).entails ∅ φ ↔ φ.IsTautology := by
  rw [pwkFormulaConseq_entails, KleeneFormula.isTautology_iff]
  constructor
  · intro h w
    have hw := h (fun p ↦ WithInfectious.val (w p)) fun _ hγ ↦ False.elim hγ
    rw [KleeneFormula.evalWK_comp_val, WeakKleene.mem_pwkMatrix_iff, WeakKleene.one_def,
      WeakKleene.omega_def] at hw
    rcases hw with hw | hw
    · exact WithInfectious.val_inj.mp hw
    · exact absurd hw (WithInfectious.val_ne_infectious _)
  · intro h v _
    by_cases hω : ∃ p ∈ φ.varSet, v p = WeakKleene.omega
    · rw [(KleeneFormula.evalWK_eq_omega_iff v φ).mpr hω]
      exact WeakKleene.omega_mem_pwkMatrix
    · push Not at hω
      let w : P → Bool := fun p ↦ decide (v p = WeakKleene.one)
      have hcongr : φ.evalWK v = φ.evalWK (fun p ↦ WithInfectious.val (w p)) := by
        refine KleeneFormula.evalWK_congr fun p hp ↦ ?_
        rcases WeakKleene.cases_weakKleene (v p) with hvp | hvp | hvp
        · rw [hvp, WeakKleene.zero_def]
          simp [w, hvp, ← WeakKleene.zero_def, WeakKleene.zero_ne_one]
        · exact absurd hvp (hω p hp)
        · rw [hvp, WeakKleene.one_def]
          simp [w, hvp]
      rw [hcongr, KleeneFormula.evalWK_comp_val, h w, ← WeakKleene.one_def]
      exact WeakKleene.one_mem_pwkMatrix

/-- **Theoremhood in PWK coincides with classical Hilbert derivability**: `∅ ⊨_PWK φ` holds if
and only if `φ.toPolymodalFormula` is derivable from `∅` in
`ModalLogic.PolymodalFormula.DerivesCL`. -/
theorem KleeneFormula.pwkFormulaConseq_entails_empty_iff_derivesCL (φ : KleeneFormula P) :
    (pwkFormulaConseq P).entails ∅ φ ↔
      ModalLogic.PolymodalFormula.DerivesCL ∅ φ.toPolymodalFormula := by
  rw [pwkFormulaConseq_entails_empty_iff]
  dsimp [KleeneFormula.IsTautology]
  exact ModalLogic.PolymodalFormula.isTautology_iff

/-- **Absence of Bochvar theorems**: no constant-free formula `φ : KleeneFormula P` is entailed from
`∅` in `bochvarFormulaConseq P`. -/
theorem not_bochvarFormulaConseq_entails_empty (φ : KleeneFormula P) :
    ¬ (bochvarFormulaConseq P).entails ∅ φ := by
  rw [bochvarFormulaConseq_entails]
  intro h
  obtain ⟨p, hp⟩ := φ.varSet_nonempty
  have hmem := h (fun _ ↦ WeakKleene.omega) fun _ hγ ↦ False.elim hγ
  rw [(KleeneFormula.evalWK_eq_omega_iff _ φ).mpr ⟨p, hp, rfl⟩] at hmem
  exact WeakKleene.omega_notMem_bochvarMatrix hmem

/-- **Paraconsistency of PWK**: for distinct atoms `p ≠ q`, `{p, ¬p}` does not entail `q` in
`pwkFormulaConseq P`. -/
theorem not_pwkFormulaConseq_explosion {p q : P} (hpq : p ≠ q) :
    ¬ (pwkFormulaConseq P).entails {.var p, .neg (.var p)} (.var q) := by
  classical
  rw [pwkFormulaConseq_entails]
  intro h
  let v : P → WeakKleene := fun r ↦ if r = p then WeakKleene.omega else WeakKleene.zero
  have hq : (KleeneFormula.var q).evalWK v ∈ WeakKleene.pwkMatrix.designated :=
    h v <| by rintro _ (rfl | rfl) <;> simp [v]
  simp [v, hpq.symm] at hq

/-- **Failure of modus ponens in PWK**: for distinct atoms `p ≠ q`, `{p, p → q}` does not entail `q`
in `pwkFormulaConseq P`. -/
theorem not_pwkFormulaConseq_modusPonens {p q : P} (hpq : p ≠ q) :
    ¬ (pwkFormulaConseq P).entails {.var p, .imp (.var p) (.var q)} (.var q) := by
  classical
  rw [pwkFormulaConseq_entails]
  intro h
  let v : P → WeakKleene := fun r ↦ if r = p then WeakKleene.omega else WeakKleene.zero
  have hq : (KleeneFormula.var q).evalWK v ∈ WeakKleene.pwkMatrix.designated :=
    h v <| by rintro _ (rfl | rfl) <;> simp [v]
  simp [v, hpq.symm] at hq

/-- **Explosion in Bochvar's logic**: `{φ, ¬φ}` entails `ψ` in `bochvarFormulaConseq P` for all
`φ ψ : KleeneFormula P`. -/
theorem bochvarFormulaConseq_explosion (φ ψ : KleeneFormula P) :
    (bochvarFormulaConseq P).entails {φ, .neg φ} ψ := by
  rw [bochvarFormulaConseq_entails]
  intro v hΓ
  have hφ := WeakKleene.mem_bochvarMatrix_iff.mp (hΓ φ (Set.mem_insert φ _))
  have hnφ := WeakKleene.mem_bochvarMatrix_iff.mp
    (hΓ φ.neg (Set.mem_insert_of_mem φ (Set.mem_singleton φ.neg)))
  rw [KleeneFormula.evalWK_neg, hφ, WeakKleene.wkNeg_one] at hnφ
  exact absurd hnφ WeakKleene.zero_ne_one

/-- **Modus ponens in Bochvar's logic**: `{φ, φ → ψ}` entails `ψ` in `bochvarFormulaConseq P` for
all `φ ψ : KleeneFormula P`. -/
theorem bochvarFormulaConseq_modusPonens (φ ψ : KleeneFormula P) :
    (bochvarFormulaConseq P).entails {φ, .imp φ ψ} ψ := by
  rw [bochvarFormulaConseq_entails]
  intro v hΓ
  have hφ := WeakKleene.mem_bochvarMatrix_iff.mp (hΓ φ (Set.mem_insert φ _))
  have himp := WeakKleene.mem_bochvarMatrix_iff.mp
    (hΓ (φ.imp ψ) (Set.mem_insert_of_mem φ (Set.mem_singleton (φ.imp ψ))))
  rw [KleeneFormula.evalWK_imp, hφ] at himp
  rcases WeakKleene.cases_weakKleene (ψ.evalWK v) with hψ | hψ | hψ
  · rw [hψ, WeakKleene.wkImp_one_zero] at himp
    exact absurd himp WeakKleene.zero_ne_one
  · rw [hψ, WeakKleene.wkImp_omega_right] at himp
    exact absurd himp WeakKleene.one_ne_omega.symm
  · rw [hψ]
    exact WeakKleene.one_mem_bochvarMatrix

end PWKSeparation

/-! ### Order-valuation consequence relations, poset collapse, and upset matrix families -/

namespace Order

section ValuationConsequence

variable {L : Type u} {P : Type v}

/-- The **universal-premise order consequence relation** induced by `V : Set (L → P)` into
`[LE P]`. -/
@[expose]
def valuationConsequenceRel [LE P] (V : Set (L → P)) : ConsequenceRel L :=
  ConsequenceRel.ofRel fun Γ α ↦ ∀ v ∈ V, ∀ β ∈ Γ, v β ≤ v α

theorem valuationConsequenceRel_def [LE P] (V : Set (L → P)) :
    valuationConsequenceRel V =
      ConsequenceRel.ofRel fun Γ α ↦ ∀ v ∈ V, ∀ β ∈ Γ, v β ≤ v α := rfl

@[simp, grind =]
theorem valuationConsequenceRel_entails [LE P] (V : Set (L → P)) (Γ : Set L) (α : L) :
    (valuationConsequenceRel V).entails Γ α ↔ ∀ v ∈ V, ∀ β ∈ Γ, v β ≤ v α := Iff.rfl

/-- Empty-premise validity: `(valuationConsequenceRel V).entails ∅ α` holds for every `α : L`. -/
theorem valuationConsequenceRel_entails_empty [LE P] (V : Set (L → P)) (α : L) :
    (valuationConsequenceRel V).entails ∅ α :=
  fun _ _ _ hβ ↦ False.elim hβ

/-- **Premise antitonicity** of `valuationConsequenceRel V`: `Γ ⊆ Δ` transfers entailment from `Δ`
to `Γ`. -/
theorem valuationConsequenceRel_entails_of_subset [LE P] {V : Set (L → P)} {Γ Δ : Set L} {α : L}
    (h : Γ ⊆ Δ) (hΔ : (valuationConsequenceRel V).entails Δ α) :
    (valuationConsequenceRel V).entails Γ α :=
  fun v hv β hβ ↦ hΔ v hv β (h hβ)

end ValuationConsequence

section BoundConsequence

/-- The **upper-bound consequence relation** on `[LE L]`, where `Γ` entails `α` iff
`∀ γ ∈ Γ, γ ≤ α`. -/
@[expose]
def upperBoundConsequenceRel (L : Type u) [LE L] : ConsequenceRel L :=
  ConsequenceRel.ofRel fun Γ α ↦ ∀ γ ∈ Γ, γ ≤ α

theorem upperBoundConsequenceRel_def (L : Type u) [LE L] :
    upperBoundConsequenceRel L = ConsequenceRel.ofRel fun Γ α ↦ ∀ γ ∈ Γ, γ ≤ α := rfl

@[simp, grind =]
theorem upperBoundConsequenceRel_entails {L : Type u} [LE L] (Γ : Set L) (α : L) :
    (upperBoundConsequenceRel L).entails Γ α ↔ ∀ γ ∈ Γ, γ ≤ α := Iff.rfl

/-- `upperBoundConsequenceRel L` agrees with `valuationConsequenceRel {id}`. -/
theorem upperBoundConsequenceRel_eq_valuationConsequenceRel (L : Type u) [LE L] :
    upperBoundConsequenceRel L = valuationConsequenceRel {(id : L → L)} := by
  ext Γ α
  simp

/-- The **lower-bound consequence relation** on `[LE L]`, where `Γ` entails `α` iff
`∀ γ ∈ Γ, α ≤ γ`. -/
@[expose]
def lowerBoundConsequenceRel (L : Type u) [LE L] : ConsequenceRel L :=
  ConsequenceRel.ofRel fun Γ α ↦ ∀ γ ∈ Γ, α ≤ γ

theorem lowerBoundConsequenceRel_def (L : Type u) [LE L] :
    lowerBoundConsequenceRel L = ConsequenceRel.ofRel fun Γ α ↦ ∀ γ ∈ Γ, α ≤ γ := rfl

@[simp, grind =]
theorem lowerBoundConsequenceRel_entails {L : Type u} [LE L] (Γ : Set L) (α : L) :
    (lowerBoundConsequenceRel L).entails Γ α ↔ ∀ γ ∈ Γ, α ≤ γ := Iff.rfl

/-- `lowerBoundConsequenceRel L` coincides with `upperBoundConsequenceRel` on `OrderDual L`. -/
theorem lowerBoundConsequenceRel_eq_dual (L : Type u) [LE L] :
    lowerBoundConsequenceRel L = (@upperBoundConsequenceRel (OrderDual L) _ : ConsequenceRel L) :=
  rfl

end BoundConsequence

section PosetDegeneracy

variable {L : Type u} [PartialOrder L]

/-- On a partial order `L`, `upperBoundConsequenceRel L` is reflexive iff `Subsingleton L`. -/
theorem isReflexive_upperBoundConsequenceRel_iff :
    (upperBoundConsequenceRel L).IsReflexive ↔ Subsingleton L := by
  rw [ConsequenceRel.isReflexive_iff]
  constructor
  · intro h
    refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
    · exact h (Set.mem_insert_of_mem x (Set.mem_singleton y)) x (Set.mem_insert x {y})
    · exact h (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x (Set.mem_singleton y))
  · intro _ _ α _ γ _
    exact (Subsingleton.elim γ α).le

/-- On a partial order `L`, `upperBoundConsequenceRel L` is monotone iff `Subsingleton L`. -/
theorem isMonotone_upperBoundConsequenceRel_iff :
    (upperBoundConsequenceRel L).IsMonotone ↔ Subsingleton L := by
  rw [ConsequenceRel.isMonotone_iff]
  constructor
  · intro h
    refine ⟨fun x y ↦ le_antisymm ?_ ?_⟩
    · exact h (Set.empty_subset {x}) (fun _ hγ ↦ False.elim hγ) x (Set.mem_singleton x)
    · exact h (Set.empty_subset {y}) (fun _ hγ ↦ False.elim hγ) y (Set.mem_singleton y)
  · intro _ _ _ _ α _ γ _
    exact (Subsingleton.elim γ α).le

/-- On a partial order `L`, `upperBoundConsequenceRel L` is Tarskian iff `Subsingleton L`. -/
theorem isTarskian_upperBoundConsequenceRel_iff :
    (upperBoundConsequenceRel L).IsTarskian ↔ Subsingleton L := by
  constructor
  · exact fun h ↦ isReflexive_upperBoundConsequenceRel_iff.mp h.isReflexive
  · intro hS
    exact ConsequenceRel.isTarskian_iff.mpr
      ⟨isReflexive_upperBoundConsequenceRel_iff.mpr hS,
       isMonotone_upperBoundConsequenceRel_iff.mpr hS,
       ConsequenceRel.isTransitive_iff.mpr fun _ _ α _ _ γ _ ↦ (Subsingleton.elim γ α).le⟩

/-- On a partial order `L`, `lowerBoundConsequenceRel L` is reflexive iff `Subsingleton L`. -/
theorem isReflexive_lowerBoundConsequenceRel_iff :
    (lowerBoundConsequenceRel L).IsReflexive ↔ Subsingleton L :=
  isReflexive_upperBoundConsequenceRel_iff (L := Lᵒᵈ)

/-- On a partial order `L`, `lowerBoundConsequenceRel L` is monotone iff `Subsingleton L`. -/
theorem isMonotone_lowerBoundConsequenceRel_iff :
    (lowerBoundConsequenceRel L).IsMonotone ↔ Subsingleton L :=
  isMonotone_upperBoundConsequenceRel_iff (L := Lᵒᵈ)

/-- On a partial order `L`, `lowerBoundConsequenceRel L` is Tarskian iff `Subsingleton L`. -/
theorem isTarskian_lowerBoundConsequenceRel_iff :
    (lowerBoundConsequenceRel L).IsTarskian ↔ Subsingleton L :=
  isTarskian_upperBoundConsequenceRel_iff (L := Lᵒᵈ)

/-- On every nontrivial partial order `L`, `upperBoundConsequenceRel L` is not reflexive. -/
theorem not_isReflexive_upperBoundConsequenceRel [Nontrivial L] :
    ¬ (upperBoundConsequenceRel L).IsReflexive :=
  fun h ↦ not_subsingleton L (isReflexive_upperBoundConsequenceRel_iff.mp h)

/-- On every nontrivial partial order `L`, `upperBoundConsequenceRel L` is not monotone. -/
theorem not_isMonotone_upperBoundConsequenceRel [Nontrivial L] :
    ¬ (upperBoundConsequenceRel L).IsMonotone :=
  fun h ↦ not_subsingleton L (isMonotone_upperBoundConsequenceRel_iff.mp h)

/-- On every nontrivial partial order `L`, `upperBoundConsequenceRel L` is not Tarskian. -/
theorem not_isTarskian_upperBoundConsequenceRel [Nontrivial L] :
    ¬ (upperBoundConsequenceRel L).IsTarskian :=
  fun h ↦ not_subsingleton L (isTarskian_upperBoundConsequenceRel_iff.mp h)

/-- On every nontrivial partial order `L`, `lowerBoundConsequenceRel L` is not reflexive. -/
theorem not_isReflexive_lowerBoundConsequenceRel [Nontrivial L] :
    ¬ (lowerBoundConsequenceRel L).IsReflexive :=
  fun h ↦ not_subsingleton L (isReflexive_lowerBoundConsequenceRel_iff.mp h)

/-- On every nontrivial partial order `L`, `lowerBoundConsequenceRel L` is not monotone. -/
theorem not_isMonotone_lowerBoundConsequenceRel [Nontrivial L] :
    ¬ (lowerBoundConsequenceRel L).IsMonotone :=
  fun h ↦ not_subsingleton L (isMonotone_lowerBoundConsequenceRel_iff.mp h)

/-- On every nontrivial partial order `L`, `lowerBoundConsequenceRel L` is not Tarskian. -/
theorem not_isTarskian_lowerBoundConsequenceRel [Nontrivial L] :
    ¬ (lowerBoundConsequenceRel L).IsTarskian :=
  fun h ↦ not_subsingleton L (isTarskian_lowerBoundConsequenceRel_iff.mp h)

/-- Any pair of incomparable elements in a partial order `L` refutes reflexivity, monotonicity, and
Tarskianity for both `upperBoundConsequenceRel L` and `lowerBoundConsequenceRel L`. -/
theorem not_tarskian_axes_of_exists_incomparable (h : ∃ x y : L, ¬ x ≤ y ∧ ¬ y ≤ x) :
    ¬ (upperBoundConsequenceRel L).IsReflexive ∧
      ¬ (upperBoundConsequenceRel L).IsMonotone ∧
      ¬ (upperBoundConsequenceRel L).IsTarskian ∧
      ¬ (lowerBoundConsequenceRel L).IsReflexive ∧
      ¬ (lowerBoundConsequenceRel L).IsMonotone ∧
      ¬ (lowerBoundConsequenceRel L).IsTarskian := by
  obtain ⟨x, y, hxy, _⟩ := h
  have _ : Nontrivial L := ⟨⟨x, y, fun heq ↦ hxy heq.le⟩⟩
  exact ⟨not_isReflexive_upperBoundConsequenceRel,
    not_isMonotone_upperBoundConsequenceRel,
    not_isTarskian_upperBoundConsequenceRel,
    not_isReflexive_lowerBoundConsequenceRel,
    not_isMonotone_lowerBoundConsequenceRel,
    not_isTarskian_lowerBoundConsequenceRel⟩

end PosetDegeneracy

section UpsetMatrixFamily

variable {L : Type u}

/-- The **principal-upset matrix consequence relation** induced on `L` by a preorder `P` and
`V : Set (L → P)`. -/
@[expose]
def upsetMatrixConsequenceRel {P : Type v} [Preorder P] (V : Set (L → P)) : ConsequenceRel L :=
  ⨅ p : P, (LogicalMatrix.mk (Set.Ici p)).consequenceRel V

theorem upsetMatrixConsequenceRel_def {P : Type v} [Preorder P] (V : Set (L → P)) :
    upsetMatrixConsequenceRel V = ⨅ p : P, (LogicalMatrix.mk (Set.Ici p)).consequenceRel V := rfl

@[simp, grind =]
theorem upsetMatrixConsequenceRel_entails {P : Type v} [Preorder P] (V : Set (L → P))
    (Γ : Set L) (α : L) :
    (upsetMatrixConsequenceRel V).entails Γ α ↔
      ∀ p : P, ∀ v ∈ V, (∀ β ∈ Γ, p ≤ v β) → p ≤ v α := by
  simp [upsetMatrixConsequenceRel_def]

/-- `upsetMatrixConsequenceRel V` is Tarskian for every preorder `P` and valuation family `V`. -/
theorem isTarskian_upsetMatrixConsequenceRel {P : Type v} [Preorder P] (V : Set (L → P)) :
    (upsetMatrixConsequenceRel V).IsTarskian :=
  ConsequenceRel.isTarskian_iInf fun p ↦ (LogicalMatrix.mk (Set.Ici p)).isTarskian_consequenceRel V

/-- On singleton premise sets `{β}`, `upsetMatrixConsequenceRel V` agrees with
`valuationConsequenceRel V`. -/
theorem upsetMatrixConsequenceRel_entails_singleton_iff {P : Type v} [Preorder P]
    (V : Set (L → P)) (β α : L) :
    (upsetMatrixConsequenceRel V).entails {β} α ↔
      (valuationConsequenceRel V).entails {β} α := by
  rw [upsetMatrixConsequenceRel_entails, valuationConsequenceRel_entails]
  constructor
  · intro h v hv γ hγ
    rw [Set.mem_singleton_iff.mp hγ]
    exact h (v β) v hv fun δ hδ ↦ by rw [Set.mem_singleton_iff.mp hδ]
  · intro h p v hv hp
    exact (hp β (Set.mem_singleton β)).trans (h v hv β (Set.mem_singleton β))

/-- Over a complete lattice `P`, `upsetMatrixConsequenceRel V` entails `α` from `Γ` iff
`⨅ β ∈ Γ, v β ≤ v α` for every `v ∈ V`. -/
theorem upsetMatrixConsequenceRel_entails_iff_iInf_le {P : Type v} [CompleteLattice P]
    (V : Set (L → P)) (Γ : Set L) (α : L) :
    (upsetMatrixConsequenceRel V).entails Γ α ↔
      ∀ v ∈ V, (⨅ β ∈ Γ, v β) ≤ v α := by
  rw [upsetMatrixConsequenceRel_entails]
  constructor
  · intro h v hv
    exact h (⨅ β ∈ Γ, v β) v hv (le_iInf₂_iff.mp le_rfl)
  · intro h p v hv hp
    exact (le_iInf₂ hp).trans (h v hv)

/-- Over a complete lattice `P`, `valuationConsequenceRel V` entails `α` from `Γ` iff
`⨆ β ∈ Γ, v β ≤ v α` for every `v ∈ V`. -/
theorem valuationConsequenceRel_entails_iff_iSup_le {P : Type v} [CompleteLattice P]
    (V : Set (L → P)) (Γ : Set L) (α : L) :
    (valuationConsequenceRel V).entails Γ α ↔
      ∀ v ∈ V, (⨆ β ∈ Γ, v β) ≤ v α := by
  rw [valuationConsequenceRel_entails]
  exact forall₂_congr fun _ _ ↦ iSup₂_le_iff.symm

end UpsetMatrixFamily

end Order

end PaperLib
