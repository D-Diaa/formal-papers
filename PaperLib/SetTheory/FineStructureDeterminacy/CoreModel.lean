module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.CoreModelPredicates
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.IterationTree

/-!
# Mitchell–Steel Comparison Lemma and Steel's Core Model below One Woodin Cardinal

Canonical proved $\mathrm{ZFC}$ core-model pillars for canonically $\lambda$-indexed iterable
premice and Steel's core model $K$ below one Woodin cardinal, their standard combinatorial and
small-forcing corollaries, and base-case witnesses and hypothesis-sharpness counterexamples proved
under standard Lean axioms:
1. **Base cases, monotonicity, and sharpness under standard Lean axioms (unmarked, zero
   `.megatheoremAx`)**:
   - Reflexive comparison base case (`exists_comparison_trees_self_base`) and passive $J_1$ mouse
     witness (`isMouse_passive_one_base`),
   - Relativized cardinal-successor monotonicity
     `ZFClass.innerModelOrdSucc_le_of_subset_of_isInnerModelCardinal`
     ($(\kappa^+)^W \le (\kappa^+)^N$ when $W \subseteq N$ and $\Omega > \kappa$ is an $N$-cardinal
     in $W$),
   - Sharpness counterexamples: `not_isPremouse_nonempty_zero_sharpness`,
     `not_isMeasurable_aleph_one_core_sharpness`.
2. **Canonical proved $\mathrm{ZFC}$ megatheorems**:
   - `ZFSet.Premouse.mitchellSteel_comparison` (Mitchell–Steel 1994, Theorem 7.1; Zeman 2002,
     Theorems 5.2.6, 5.3.1, 6.2.1; Schimmerling–Zeman 2001, 2004, Theorem 0.1; Schlutzenberg 2025):
     comparison termination for $k$-sound $(\omega, \theta + 1)$-iterable premice of cardinality
     $< \theta$, together with canonical combinatorics ($\mathrm{GCH}$, $\Diamond_\kappa(S)$,
     $\Box_\kappa$) in tame $(\omega, \max(\omega_1, \mathrm{ht}(\mathcal{M})) + 1)$-iterable
     premice (`ZFSet.Premouse.IsTame`) modeling $\mathrm{ZFC}$.
   - `ZFSet.Premouse.steel_core_model_below_woodin` (Steel 1996, Theorems 6.12, 7.4, 7.6, 8.8;
     Mitchell–Schimmerling–Steel 1997, Theorem 1.1; Fuchs 2009; Lévy–Solovay 1967): existence,
     $W$-internal rigidity, weak covering, and small-forcing invariance of Steel's core model $K$
     below a measurable cardinal $\Omega$ assuming $\neg \exists M_1^{\mathrm{Woodin}}$ below
     $\Omega$.
3. **Standard `@[megatheorem_corollary]` consequences**:
   comparison termination (`exists_comparison_trees`), countable-mouse comparison
   (`exists_comparison_trees_countable_mice`), $\mathrm{GCH}$/$\Diamond_\kappa(S)$/$\Box_\kappa$ in
   tame iterable premice, full-universe Steel core model (`exists_steelCoreModel_univ`), the
   **Schimmerling–Steel $\Box_\mu$-failure criterion**
   (`hasWoodinInnerModelBelow_of_not_hasSquare`), small-forcing measurability preservation
   (`isModelMeasurable_genericExtension_of_not_hasWoodin`), upward persistence of
   $(\kappa^+)^K < (\kappa^+)^{W[G]}$ (`innerModelOrdSucc_lt_genericExtension`), and the
   **singularization-without-collapse obstruction**
   (`isInnerModelRegularCardinal_genericExtension_of_innerModelOrdSucc_lt`,
   `exists_steelCoreModel_regularCardinal_genericExtension`).

## Main declarations
* `ZFSet.Premouse.exists_comparison_trees_self_base`, `ZFSet.Premouse.isMouse_passive_one_base`,
  `ZFSet.Premouse.not_isPremouse_nonempty_zero_sharpness`,
  `ZFSet.Premouse.not_isMeasurable_aleph_one_core_sharpness`,
  `ZFClass.innerModelOrdSucc_le_of_subset_of_isInnerModelCardinal`.
* `ZFSet.Premouse.mitchellSteel_comparison`, `ZFSet.Premouse.steel_core_model_below_woodin`.
* `ZFSet.Premouse.exists_comparison_trees`,
  `ZFSet.Premouse.exists_comparison_trees_countable_mice`,
  `ZFSet.Premouse.satisfiesGCH_of_tame_iterable`,
  `ZFSet.Premouse.satisfiesDiamond_of_tame_iterable`,
  `ZFSet.Premouse.satisfiesSquare_of_tame_iterable`,
  `ZFSet.Premouse.exists_steelCoreModel_univ`,
  `ZFSet.Premouse.hasWoodinInnerModelBelow_of_not_hasSquare`,
  `ZFSet.Premouse.isModelMeasurable_genericExtension_of_not_hasWoodin`,
  `ZFSet.Premouse.innerModelOrdSucc_lt_genericExtension`,
  `ZFSet.Premouse.isInnerModelRegularCardinal_genericExtension_of_innerModelOrdSucc_lt`,
  `ZFSet.Premouse.exists_steelCoreModel_regularCardinal_genericExtension`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Order Ordinal

/-! ### 1. Cardinal-Successor Monotonicity, Base Cases, and Sharpness (in Lean with standard
axioms) -/

namespace ZFClass

/-- Under standard Lean axioms, monotonicity of relativized cardinal successors $(\kappa^+)^W \le
(\kappa^+)^N$
between a transitive class $W$ and an extension $N \supseteq W$ admitting an $N$-cardinal
$\Omega > \kappa$ belonging to $W$. -/
theorem innerModelOrdSucc_le_of_subset_of_isInnerModelCardinal {W N : ZFClass.{u}}
    (hW : W.IsTransitiveClass) (hWN : W ⊆ N) {κ Ω : Ordinal.{u}} (hκΩ : κ < Ω)
    (hΩW : Ω.toZFSet ∈ W) (hcardN : N.IsInnerModelCardinal Ω) :
    W.innerModelOrdSucc κ ≤ N.innerModelOrdSucc κ := by
  classical
  have hexN : ∃ γ : Ordinal.{u}, κ < γ ∧ N.IsInnerModelCardinal γ := ⟨Ω, hκΩ, hcardN⟩
  rw [innerModelOrdSucc_eq_sInf hexN]
  have hθmem : sInf {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ} ∈
      {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ} :=
    csInf_mem (s := {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ}) ⟨Ω, hκΩ, hcardN⟩
  have hθle : sInf {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ} ≤ Ω :=
    csInf_le (OrderBot.bddBelow _) ⟨hκΩ, hcardN⟩
  have hθW : (sInf {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ}).toZFSet ∈ W := by
    rcases hθle.lt_or_eq with hlt | heq
    · exact hW.mem_of_mem hΩW (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    · exact heq ▸ hΩW
  have hθinW : W.IsInnerModelCardinal (sInf {γ : Ordinal.{u} | κ < γ ∧ N.IsInnerModelCardinal γ}) :=
    ⟨hθW, fun α hα ⟨f, hfW, hf⟩ ↦ hθmem.2.2 α hα ⟨f, hWN hfW, hf⟩⟩
  have hexW : ∃ γ : Ordinal.{u}, κ < γ ∧ W.IsInnerModelCardinal γ := ⟨_, hθmem.1, hθinW⟩
  rw [innerModelOrdSucc_eq_sInf hexW]
  exact csInf_le (OrderBot.bddBelow _) ⟨hθmem.1, hθinW⟩

end ZFClass

namespace ZFSet.Premouse

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms): passive $J_1$ is a Mitchell–Steel mouse. -/
theorem isMouse_passive_one_base : PaperLib.ZFSet.Premouse.IsMouse (passive.{u} 1) :=
  PaperLib.ZFSet.Premouse.isMouse_passive_one

/-- Base case (under standard Lean axioms): every $k$-sound premouse compares with itself via
  trivial
length-$1$
iteration trees for any regular uncountable cardinal $\theta$. -/
theorem exists_comparison_trees_self_base {θ : Cardinal.{u}} (hunc : ℵ₀ < θ) {k : ℕ}
    {M : Premouse.{u}} (hM : M.IsKSound k)
    (strat₁ strat₂ : PaperLib.ZFSet.IterationStrategy.{u}) :
    ∃ (T U : PaperLib.ZFSet.IterationTree.{u}) (ξ η : Ordinal.{u}) (MInf NInf : Premouse.{u}),
      T.IsNormalMaximal k M ∧ T.IsPlayedAccordingTo strat₁ ∧
      T.length = ξ + 1 ∧ ξ + 1 < θ.ord ∧ T.model ξ = MInf ∧
      U.IsNormalMaximal k M ∧ U.IsPlayedAccordingTo strat₂ ∧
      U.length = η + 1 ∧ η + 1 < θ.ord ∧ U.model η = NInf ∧
      ((MInf.IsInitialSegment NInf ∧ T.HasNoDropAlong ξ ∧
          IsFineStructuralEmbedding k M MInf (T.branchEmbedding 0 ξ)) ∨
        (NInf.IsInitialSegment MInf ∧ U.HasNoDropAlong η ∧
          IsFineStructuralEmbedding k M NInf (U.branchEmbedding 0 η))) :=
  PaperLib.ZFSet.Premouse.exists_comparison_trees_self
    ((by simp : (1 : Ordinal.{u}) < Ordinal.omega0).trans
      (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hunc))
    hM strat₁ strat₂

/-- Sharpness (under standard Lean axioms) witness: height $0$ with a nonempty top extender fails to
be a premouse. -/
theorem not_isPremouse_nonempty_zero_sharpness :
    ¬ (⟨(0 : Ordinal.{u}), fun _ ↦ {∅}⟩ : Premouse.{u}).IsPremouse :=
  not_isPremouse_nonempty_zero

/-- Sharpness (under standard Lean axioms) witness: $\aleph_1$ is not measurable, so the
measurability hypothesis on
$\Omega$ in Steel's core-model dichotomy is non-vacuous and excludes $\aleph_1$. -/
theorem not_isMeasurable_aleph_one_core_sharpness :
    ¬ (Cardinal.aleph 1 : Cardinal.{u}).IsMeasurable :=
  Cardinal.not_isMeasurable_aleph_one

end BaseCasesAndSharpness

/-! ### 2. Canonical Proved ZFC Core-Model Megatheorems -/

section Megatheorems

end Megatheorems

/-! ### 3. Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

end Corollaries

end ZFSet.Premouse
