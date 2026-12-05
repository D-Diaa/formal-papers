module

public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

import PaperLib.ModelTheory.Interpretation.RelationalComplexity

/-!
# Composition of Interpretations, Multi-Dimensional Syntax, and Reduct Pullbacks
This module formalizes block-tuple composition of coordinate interpretations, syntactic pullback
composition of one-dimensional syntactic interpretations with complete-theory and elementary
equivalence transfer, multi-dimensional syntactic interpretations with canonical one-dimensional
embedding, and quantifier-free reduct interpretations along language homomorphisms.

## Main declarations
- `CoordinateInterpretation.comp`, `CoordinateInterpretation.IsSurjectiveOnDomain.comp`,
  `CoordinateInterpretation.IsDeltaToDeltaInterpretation.comp`: coordinate composition.
- `SyntacticInterpretation.comp`, `SyntacticInterpretation.Interprets.comp`,
  `SyntacticInterpretation.Interprets.completeTheory_eq_preimage`,
  `SyntacticInterpretation.Interprets.elementarilyEquivalent`,
  `SyntacticInterpretation.Interprets.elementarilyEquivalent_quotient`: syntactic composition and
  elementary equivalence transfer.
- `SyntacticInterpretationD`, `SyntacticInterpretationD.Interprets`,
  `SyntacticInterpretationD.toCoordinateInterpretation`,
  `SyntacticInterpretation.toSyntacticInterpretationD`: multi-dimensional syntactic interpretations.
- `SyntacticInterpretation.ofLHom`, `SyntacticInterpretation.isQF_ofLHom`,
  `SyntacticInterpretation.interprets_ofLHom`,
  `SyntacticInterpretation.isDeltaToDelta_isSigma_ofLHom`,
  `CoordinateInterpretation.isDeltaToDeltaInterpretation_onFormula`: language-homomorphism
  interpretations and $\Delta$-to-$\Delta'$ reduct pullbacks.
-/

@[expose] public section

section InterpretationCompositionAndTheoryTransfer
/- Explicit universes `u₁, v₁, u₂, v₂, u₃, v₃, w₁, w₂, w₃` allow three languages and three
domain carriers to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃
namespace FirstOrder.Language
open BoundedFormula
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
variable {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
variable {d₁ d₂ : ℕ}
namespace CoordinateInterpretation
/-- Composition `I₂.comp I₁ : L₁.CoordinateInterpretation M₁ M₃ (d₂ * d₁)` of a $d_1$-dimensional
coordinate interpretation `I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁` and a $d_2$-dimensional
coordinate interpretation `I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂`, indexing $(d_2 d_1)$-tuples
via `finProdFinEquiv : Fin d₂ × Fin d₁ ≃ Fin (d₂ * d₁)`. -/
def comp (I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂) (I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁) :
    L₁.CoordinateInterpretation M₁ M₃ (d₂ * d₁) where
  domain := {x : Fin (d₂ * d₁) → M₁ |
    (∀ j : Fin d₂, (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i))) ∈ I₁.domain) ∧
      (fun j : Fin d₂ ↦ I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) ∈ I₂.domain}
  interpFun x := I₂.interpFun (fun j : Fin d₂ ↦
    I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i))))

/-- Definitional unfolding of `CoordinateInterpretation.comp`. -/
lemma comp_def (I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂)
    (I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁) :
    I₂.comp I₁ =
      { domain := {x : Fin (d₂ * d₁) → M₁ |
          (∀ j : Fin d₂, (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i))) ∈ I₁.domain) ∧
            (fun j : Fin d₂ ↦ I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) ∈
              I₂.domain}
        interpFun := fun x ↦ I₂.interpFun (fun j : Fin d₂ ↦
          I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) } := rfl

/-- Membership in the domain of `I₂.comp I₁` holds iff each block lies in `I₁.domain` and the
tuple of `I₁.interpFun` images lies in `I₂.domain`. -/
@[grind =] lemma mem_comp_domain_iff (I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂)
    (I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁) (x : Fin (d₂ * d₁) → M₁) :
    x ∈ (I₂.comp I₁).domain ↔
      (∀ j : Fin d₂, (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i))) ∈ I₁.domain) ∧
        (fun j : Fin d₂ ↦ I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) ∈
          I₂.domain := Iff.rfl

/-- Evaluating `(I₂.comp I₁).interpFun` applies `I₁.interpFun` to each block and then
`I₂.interpFun`. -/
@[simp, grind =] lemma comp_interpFun (I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂)
    (I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁) (x : Fin (d₂ * d₁) → M₁) :
    (I₂.comp I₁).interpFun x = I₂.interpFun (fun j : Fin d₂ ↦
      I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) := rfl

/-- If `I₂` and `I₁` are surjective on their domains, then their composite coordinate
interpretation `I₂.comp I₁` is surjective on its domain. -/
theorem IsSurjectiveOnDomain.comp {I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂}
    {I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁}
    (h₂ : I₂.IsSurjectiveOnDomain) (h₁ : I₁.IsSurjectiveOnDomain) :
    (I₂.comp I₁).IsSurjectiveOnDomain := by
  rw [isSurjectiveOnDomain_iff] at h₁ h₂ ⊢
  intro z; obtain ⟨y, hy, rfl⟩ := h₂ z
  choose x_block hx_dom hx_eq using fun j : Fin d₂ ↦ h₁ (y j)
  let x : Fin (d₂ * d₁) → M₁ := Function.uncurry x_block ∘ finProdFinEquiv.symm
  have hblock : ∀ j : Fin d₂, (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i))) = x_block j := by
    intro j; ext i; dsimp only [x, Function.comp_apply]; rw [finProdFinEquiv.symm_apply_apply]; rfl
  have hy_eq : (fun j : Fin d₂ ↦ I₁.interpFun (fun i : Fin d₁ ↦ x (finProdFinEquiv (j, i)))) =
      y := by ext j; rw [hblock j, hx_eq j]
  refine ⟨x, (mem_comp_domain_iff I₂ I₁ x).mpr ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · rw [hblock j]; exact hx_dom j
  · rw [hy_eq]; exact hy
  · rw [comp_interpFun, hy_eq]
end CoordinateInterpretation
namespace SyntacticInterpretation
/-- Composition `I₂.comp I₁ : L₁.SyntacticInterpretation L₃` of one-dimensional syntactic
interpretations `I₂ : L₂.SyntacticInterpretation L₃` and `I₁ : L₁.SyntacticInterpretation L₂`,
obtained by pulling back the defining formulas of `I₂` along `I₁` at polarity `false` and
conjoining `I₁.domFormula` with the translated domain formula. -/
def comp (I₂ : L₂.SyntacticInterpretation L₃) (I₁ : L₁.SyntacticInterpretation L₂) :
    L₁.SyntacticInterpretation L₃ where
  domFormula := I₁.domFormula ⊓ I₁.translateFormula false I₂.domFormula
  eqFormula := I₁.translateFormula false I₂.eqFormula
  funFormula f := I₁.translateFormula false (I₂.funFormula f)
  relFormula R := I₁.translateFormula false (I₂.relFormula R)

/-- Definitional unfolding of `SyntacticInterpretation.comp`. -/
lemma comp_def (I₂ : L₂.SyntacticInterpretation L₃) (I₁ : L₁.SyntacticInterpretation L₂) :
    I₂.comp I₁ =
      { domFormula := I₁.domFormula ⊓ I₁.translateFormula false I₂.domFormula
        eqFormula := I₁.translateFormula false I₂.eqFormula
        funFormula := fun f ↦ I₁.translateFormula false (I₂.funFormula f)
        relFormula := fun R ↦ I₁.translateFormula false (I₂.relFormula R) } := rfl

/-- The domain formula of `I₂.comp I₁` conjoins `I₁.domFormula` with the translated domain formula
of `I₂`. -/
@[simp, grind =] lemma comp_domFormula (I₂ : L₂.SyntacticInterpretation L₃)
    (I₁ : L₁.SyntacticInterpretation L₂) :
    (I₂.comp I₁).domFormula = I₁.domFormula ⊓ I₁.translateFormula false I₂.domFormula := rfl

/-- The equality formula of `I₂.comp I₁` is the `I₁`-translation of `I₂.eqFormula`. -/
@[simp, grind =] lemma comp_eqFormula (I₂ : L₂.SyntacticInterpretation L₃)
    (I₁ : L₁.SyntacticInterpretation L₂) :
    (I₂.comp I₁).eqFormula = I₁.translateFormula false I₂.eqFormula := rfl

/-- Each function-graph formula of `I₂.comp I₁` is the `I₁`-translation of `I₂.funFormula f`. -/
@[simp, grind =] lemma comp_funFormula (I₂ : L₂.SyntacticInterpretation L₃)
    (I₁ : L₁.SyntacticInterpretation L₂) {m : ℕ} (f : L₃.Functions m) :
    (I₂.comp I₁).funFormula f = I₁.translateFormula false (I₂.funFormula f) := rfl

/-- Each relation formula of `I₂.comp I₁` is the `I₁`-translation of `I₂.relFormula R`. -/
@[simp, grind =] lemma comp_relFormula (I₂ : L₂.SyntacticInterpretation L₃)
    (I₁ : L₁.SyntacticInterpretation L₂) {m : ℕ} (R : L₃.Relations m) :
    (I₂.comp I₁).relFormula R = I₁.translateFormula false (I₂.relFormula R) := rfl
end SyntacticInterpretation

section TwoStructureComposition
variable [L₁.Structure M₁] [L₂.Structure M₂]
namespace SyntacticInterpretation
/-- Under `h₁ : I₁.Interprets M₁ M₂ π₁`, an element `a : M₁` belongs to `(I₂.comp I₁).domSet M₁` if
and only if `a ∈ I₁.domSet M₁` and `π₁ a ∈ I₂.domSet M₂`. -/
theorem mem_comp_domSet_iff (I₂ : L₂.SyntacticInterpretation L₃)
    {I₁ : L₁.SyntacticInterpretation L₂} {π₁ : M₁ → M₂} (h₁ : I₁.Interprets M₁ M₂ π₁) (a : M₁) :
    a ∈ (I₂.comp I₁).domSet M₁ ↔ a ∈ I₁.domSet M₁ ∧ π₁ a ∈ I₂.domSet M₂ := by
  rw [mem_domSet_iff, comp_domFormula, realize_inf, ← mem_domSet_iff]
  refine and_congr_right fun ha ↦ ?_
  rw [I₁.realize_translateFormula_iff h₁ I₂.domFormula false (fun _ ↦ ha) (fun i ↦ i.elim0),
    Subsingleton.elim (π₁ ∘ (default : Fin 0 → M₁)) default, mem_domSet_iff]; rfl

/-- Under `hI : I.Interprets M₁ M₂ π`, the complete $L_2$-theory of $M_2$ equals the preimage of
the complete $L_1$-theory of $M_1$ under `I.translateSentence`. -/
theorem Interprets.completeTheory_eq_preimage {I : L₁.SyntacticInterpretation L₂} {π : M₁ → M₂}
    (hI : I.Interprets M₁ M₂ π) :
    L₂.completeTheory M₂ = I.translateSentence ⁻¹' L₁.completeTheory M₁ := by
  ext σ; simp only [Set.mem_preimage, mem_completeTheory, I.realize_translateSentence_iff hI]

/-- Elementary equivalence transfer along a syntactic interpretation: if $M_1 \equiv M_1'$ as
$L_1$-structures and `I : L₁.SyntacticInterpretation L₂` interprets both $M_2$ in $M_1$ along `π`
and $M_2'$ in $M_1'$ along `π'`, then $M_2 \equiv M_2'$ as $L_2$-structures. -/
theorem Interprets.elementarilyEquivalent {M₁' : Type*} [L₁.Structure M₁']
    {M₂' : Type*} [L₂.Structure M₂'] {I : L₁.SyntacticInterpretation L₂}
    {π : M₁ → M₂} {π' : M₁' → M₂'}
    (hI : I.Interprets M₁ M₂ π) (hI' : I.Interprets M₁' M₂' π')
    (hM : L₁.ElementarilyEquivalent M₁ M₁') :
    L₂.ElementarilyEquivalent M₂ M₂' := by
  rw [elementarilyEquivalent_iff] at hM ⊢; intro σ
  rw [← I.realize_translateSentence_iff hI σ, hM (I.translateSentence σ),
    I.realize_translateSentence_iff hI' σ]

/-- Elementary equivalence transfer to the interpreted quotient $L_2$-structures in elementarily
equivalent $L_1$-structures $M_1 \equiv M_1'$. -/
theorem Interprets.elementarilyEquivalent_quotient {M₁' : Type*} [L₁.Structure M₁']
    {M₂' : Type*} [L₂.Structure M₂'] {I : L₁.SyntacticInterpretation L₂}
    {π : M₁ → M₂} {π' : M₁' → M₂'}
    (hI : I.Interprets M₁ M₂ π) (hI' : I.Interprets M₁' M₂' π')
    (hM : L₁.ElementarilyEquivalent M₁ M₁') :
    @Language.ElementarilyEquivalent L₂
      (I.InterpretedQuotient M₁ hI.equivalence_equivRel)
      (I.InterpretedQuotient M₁' hI'.equivalence_equivRel)
      hI.quotientStructure hI'.quotientStructure := by
  let : L₂.Structure (I.InterpretedQuotient M₁ hI.equivalence_equivRel) := hI.quotientStructure
  let : L₂.Structure (I.InterpretedQuotient M₁' hI'.equivalence_equivRel) := hI'.quotientStructure
  rw [elementarilyEquivalent_iff] at hM ⊢; intro σ
  rw [← I.realize_translateSentence_quotient_iff hI σ, hM (I.translateSentence σ),
    I.realize_translateSentence_quotient_iff hI' σ]
end SyntacticInterpretation
end TwoStructureComposition

section ThreeStructureComposition
variable [L₁.Structure M₁] [L₂.Structure M₂] [L₃.Structure M₃]
namespace CoordinateInterpretation
/-- Composition of $\Delta$-to-$\Delta'$ coordinate interpretations: if `I₂` is a
$\Delta_2$-to-$\Delta_3$ interpretation and `I₁` is a $\Delta_1$-to-$\Delta_2$ interpretation,
then `I₂.comp I₁` is a $\widetilde{\Delta}_1$-to-$\Delta_3$ interpretation where
$\widetilde{\Delta}_1$ is the image of $\Delta_1$ under block-coordinate relabeling via
`finProdFinEquiv`. -/
theorem IsDeltaToDeltaInterpretation.comp {α β γ₁ γ₂ : Type*}
    {I₂ : L₂.CoordinateInterpretation M₂ M₃ d₂} {I₁ : L₁.CoordinateInterpretation M₁ M₂ d₁}
    {Δ₃ : Set (L₃.Formula (α ⊕ β))} {Δ₂ : Set (L₂.Formula ((α × Fin d₂) ⊕ γ₂))}
    {Δ₁ : Set (L₁.Formula (((α × Fin d₂) × Fin d₁) ⊕ γ₁))}
    (h₂ : I₂.IsDeltaToDeltaInterpretation Δ₂ Δ₃) (h₁ : I₁.IsDeltaToDeltaInterpretation Δ₁ Δ₂) :
    (I₂.comp I₁).IsDeltaToDeltaInterpretation
      (Formula.relabel (Sum.map (fun p : (α × Fin d₂) × Fin d₁ ↦
        (p.1.1, finProdFinEquiv (p.1.2, p.2))) (_root_.id : γ₁ → γ₁)) '' Δ₁) Δ₃ := by
  rw [isDeltaToDeltaInterpretation_iff] at h₁ h₂ ⊢
  refine ⟨h₂.1.comp h₁.1, fun φ hφ ↦ ?_⟩
  obtain ⟨φ₂, hφ₂, h₂_prop⟩ := h₂.2 φ hφ
  obtain ⟨φ₁, hφ₁, h₁_prop⟩ := h₁.2 φ₂ hφ₂
  let g : ((α × Fin d₂) × Fin d₁) ⊕ γ₁ → (α × Fin (d₂ * d₁)) ⊕ γ₁ :=
    Sum.map (fun p ↦ (p.1.1, finProdFinEquiv (p.1.2, p.2))) _root_.id
  refine ⟨φ₁.relabel g, ⟨φ₁, hφ₁, rfl⟩, fun b ↦ ?_⟩
  obtain ⟨c₂, hc₂⟩ := h₂_prop b; obtain ⟨c₁, hc₁⟩ := h₁_prop c₂
  refine ⟨c₁, fun a ha ↦ ?_⟩
  let a₁ : α × Fin d₂ → Fin d₁ → M₁ := fun p i ↦ a p.1 (finProdFinEquiv (p.2, i))
  let a₂ : α → Fin d₂ → M₂ := fun u j ↦ I₁.interpFun (a₁ (u, j))
  have ha₁ : ∀ p : α × Fin d₂, a₁ p ∈ I₁.domain :=
    fun p ↦ ((mem_comp_domain_iff I₂ I₁ (a p.1)).mp (ha p.1)).1 p.2
  have ha₂ : ∀ u : α, a₂ u ∈ I₂.domain :=
    fun u ↦ ((mem_comp_domain_iff I₂ I₁ (a u)).mp (ha u)).2
  rw [Formula.realize_relabel]
  have hcomp₁ : Sum.elim (Function.uncurry a) c₁ ∘ g = Sum.elim (Function.uncurry a₁) c₁ := by
    ext u; rcases u with ⟨⟨u, j⟩, i⟩ | y <;> rfl
  have hcomp₂ : Sum.elim (fun p : α × Fin d₂ ↦ I₁.interpFun (a₁ p)) c₂ =
      Sum.elim (Function.uncurry a₂) c₂ := by
    ext u; rcases u with ⟨u, j⟩ | y <;> rfl
  rw [hcomp₁, hc₁ a₁ ha₁, hcomp₂, hc₂ a₂ ha₂]; rfl
end CoordinateInterpretation
namespace SyntacticInterpretation
/-- Composition of semantic interpretations: if `I₂.Interprets M₂ M₃ π₂` and
`I₁.Interprets M₁ M₂ π₁`, then `(I₂.comp I₁).Interprets M₁ M₃ (π₂ ∘ π₁)`. -/
theorem Interprets.comp {I₂ : L₂.SyntacticInterpretation L₃} {I₁ : L₁.SyntacticInterpretation L₂}
    {π₂ : M₂ → M₃} {π₁ : M₁ → M₂} (h₂ : I₂.Interprets M₂ M₃ π₂) (h₁ : I₁.Interprets M₁ M₂ π₁) :
    (I₂.comp I₁).Interprets M₁ M₃ (π₂ ∘ π₁) := by
  rw [interprets_iff]
  refine ⟨fun z ↦ ?_, fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun f zs y hzs hy ↦ ?_, fun R zs hzs ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h₂.surjOn_dom z; obtain ⟨a, ha, rfl⟩ := h₁.surjOn_dom y
    exact ⟨a, (I₂.mem_comp_domSet_iff h₁ a).mpr ⟨ha, hy⟩, rfl⟩
  · obtain ⟨ha₁_1, ha₁_2⟩ := (I₂.mem_comp_domSet_iff h₁ a₁).mp ha₁
    obtain ⟨ha₂_1, ha₂_2⟩ := (I₂.mem_comp_domSet_iff h₁ a₂).mp ha₂
    rw [comp_eqFormula, I₁.realize_translateFormula_iff h₁ I₂.eqFormula false
      (Fin.cases ha₁_1 (fun _ ↦ ha₂_1)) (fun i ↦ i.elim0)]
    have hcomp : π₁ ∘ Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) =
        Fin.cases (π₁ a₁) (fun _ : Fin 1 ↦ π₁ a₂) := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp, Subsingleton.elim (π₁ ∘ (default : Fin 0 → M₁)) default]
    exact h₂.eqFormula_iff ha₁_2 ha₂_2
  · have hzs₁ : ∀ i, zs i ∈ I₁.domSet M₁ :=
      fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (zs i)).mp (hzs i)).1
    have hzs₂ : ∀ i, π₁ (zs i) ∈ I₂.domSet M₂ :=
      fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (zs i)).mp (hzs i)).2
    obtain ⟨hy₁, hy₂⟩ := (I₂.mem_comp_domSet_iff h₁ y).mp hy
    rw [comp_funFormula, I₁.realize_translateFormula_iff h₁ (I₂.funFormula f) false
      (Sum.rec hzs₁ (fun _ ↦ hy₁)) (fun i ↦ i.elim0)]
    have hcomp : π₁ ∘ Sum.elim zs (fun _ : Fin 1 ↦ y) =
        Sum.elim (π₁ ∘ zs) (fun _ : Fin 1 ↦ π₁ y) := by ext (_ | _) <;> rfl
    rw [hcomp, Subsingleton.elim (π₁ ∘ (default : Fin 0 → M₁)) default]
    exact h₂.funFormula_iff f (π₁ ∘ zs) (π₁ y) hzs₂ hy₂
  · have hzs₁ : ∀ i, zs i ∈ I₁.domSet M₁ :=
      fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (zs i)).mp (hzs i)).1
    have hzs₂ : ∀ i, π₁ (zs i) ∈ I₂.domSet M₂ :=
      fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (zs i)).mp (hzs i)).2
    rw [comp_relFormula, I₁.realize_translateFormula_iff h₁ (I₂.relFormula R) false
      hzs₁ (fun i ↦ i.elim0), Subsingleton.elim (π₁ ∘ (default : Fin 0 → M₁)) default]
    exact h₂.relFormula_iff R (π₁ ∘ zs) hzs₂

/-- Under `h₂ : I₂.Interprets M₂ M₃ π₂` and `h₁ : I₁.Interprets M₁ M₂ π₁`, translating a bounded
$L_3$-formula `φ` along `I₂.comp I₁` is semantically equivalent on `(I₂.comp I₁).domSet M₁` to
iterated translation along `I₂` followed by `I₁`. -/
theorem realize_comp_translateFormula_iff {α : Type*} {k : ℕ}
    (I₂ : L₂.SyntacticInterpretation L₃) (I₁ : L₁.SyntacticInterpretation L₂)
    {π₂ : M₂ → M₃} {π₁ : M₁ → M₂} (h₂ : I₂.Interprets M₂ M₃ π₂) (h₁ : I₁.Interprets M₁ M₂ π₁)
    (b : Bool) (φ : L₃.BoundedFormula α k)
    {v : α → M₁} (hv : ∀ x, v x ∈ (I₂.comp I₁).domSet M₁)
    {xs : Fin k → M₁} (hxs : ∀ i, xs i ∈ (I₂.comp I₁).domSet M₁) :
    ((I₂.comp I₁).translateFormula b φ).Realize v xs ↔
      (I₁.translateFormula b (I₂.translateFormula b φ)).Realize v xs := by
  have hv₁ : ∀ x, v x ∈ I₁.domSet M₁ := fun x ↦ ((I₂.mem_comp_domSet_iff h₁ (v x)).mp (hv x)).1
  have hv₂ : ∀ x, (π₁ ∘ v) x ∈ I₂.domSet M₂ :=
    fun x ↦ ((I₂.mem_comp_domSet_iff h₁ (v x)).mp (hv x)).2
  have hxs₁ : ∀ i, xs i ∈ I₁.domSet M₁ := fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (xs i)).mp (hxs i)).1
  have hxs₂ : ∀ i, (π₁ ∘ xs) i ∈ I₂.domSet M₂ :=
    fun i ↦ ((I₂.mem_comp_domSet_iff h₁ (xs i)).mp (hxs i)).2
  rw [(I₂.comp I₁).realize_translateFormula_iff (h₂.comp h₁) φ b hv hxs,
    I₁.realize_translateFormula_iff h₁ (I₂.translateFormula b φ) b hv₁ hxs₁,
    I₂.realize_translateFormula_iff h₂ φ b hv₂ hxs₂]; rfl

/-- Under `h₂ : I₂.Interprets M₂ M₃ π₂` and `h₁ : I₁.Interprets M₁ M₂ π₁`, translating an
$L_3$-sentence `σ` along `I₂.comp I₁` is semantically equivalent in $M_1$ to iterated sentence
translation `I₁.translateSentence (I₂.translateSentence σ)`. -/
theorem realize_comp_translateSentence_iff
    (I₂ : L₂.SyntacticInterpretation L₃) (I₁ : L₁.SyntacticInterpretation L₂)
    {π₂ : M₂ → M₃} {π₁ : M₁ → M₂} (h₂ : I₂.Interprets M₂ M₃ π₂) (h₁ : I₁.Interprets M₁ M₂ π₁)
    (σ : L₃.Sentence) :
    ((I₂.comp I₁).translateSentence σ).Realize M₁ ↔
      (I₁.translateSentence (I₂.translateSentence σ)).Realize M₁ := by
  rw [(I₂.comp I₁).realize_translateSentence_iff (h₂.comp h₁) σ,
    I₁.realize_translateSentence_iff h₁ (I₂.translateSentence σ),
    I₂.realize_translateSentence_iff h₂ σ]
end SyntacticInterpretation
end ThreeStructureComposition
end FirstOrder.Language
end InterpretationCompositionAndTheoryTransfer

section CompositionWitnesses
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language
attribute [local instance] Language.orderStructure
/-- Non-vacuity witness for `CoordinateInterpretation.comp` and
`CoordinateInterpretation.IsDeltaToDeltaInterpretation.comp` on a nontrivial ordered structure
with a non-injective composite projection. -/
theorem CoordinateInterpretation.exists_nontrivial_isDeltaToDeltaInterpretation_comp :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (I₁ I₂ : Language.order.CoordinateInterpretation M M 2)
      (_ : ¬ Function.Injective (I₂.comp I₁).interpFun)
      (Δ₁ : Set (Language.order.Formula (((ℕ × Fin 2) × Fin 2) ⊕ ((ℕ × Fin 2) × Fin 2))))
      (Δ₂ : Set (Language.order.Formula ((ℕ × Fin 2) ⊕ (ℕ × Fin 2))))
      (Δ₃ : Set (Language.order.Formula (ℕ ⊕ ℕ))),
      I₂.IsDeltaToDeltaInterpretation Δ₂ Δ₃ ∧
        I₁.IsDeltaToDeltaInterpretation Δ₁ Δ₂ ∧
        (I₂.comp I₁).IsDeltaToDeltaInterpretation
          (Formula.relabel (Sum.map (fun p : (ℕ × Fin 2) × Fin 2 ↦
            (p.1.1, finProdFinEquiv (p.1.2, p.2))) _root_.id) '' Δ₁) Δ₃ := by
  let I₀ : Language.order.CoordinateInterpretation ℕ ℕ 2 :=
    ⟨{x : Fin 2 → ℕ | x 0 ≤ x 1}, fun x ↦ x 0⟩
  have h₁ : I₀.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.order.Formula (((ℕ × Fin 2) × Fin 2) ⊕ ((ℕ × Fin 2) × Fin 2))))
      (Set.univ : Set (Language.order.Formula ((ℕ × Fin 2) ⊕ (ℕ × Fin 2)))) :=
    CoordinateInterpretation.isDeltaToDeltaInterpretation_nat_le
  have h₂ : I₀.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.order.Formula ((ℕ × Fin 2) ⊕ (ℕ × Fin 2))))
      (Set.univ : Set (Language.order.Formula (ℕ ⊕ ℕ))) :=
    CoordinateInterpretation.isDeltaToDeltaInterpretation_nat_le
  refine ⟨ℕ, inferInstance, inferInstance, I₀, I₀, ?_, Set.univ, Set.univ, Set.univ,
    h₂, h₁, h₂.comp h₁⟩
  intro hinj
  exact absurd (congrFun (@hinj (fun _ ↦ 0) (Fin.cases 0 (fun _ ↦ 1)) rfl) 1) (by decide)

/-- Non-vacuity witness for `SyntacticInterpretation.comp` and
`SyntacticInterpretation.Interprets.comp` on nontrivial rings with a non-injective composite
projection. -/
theorem SyntacticInterpretation.exists_nontrivial_interprets_comp :
    ∃ (M₁ M₂ M₃ : Type) (_ : Nontrivial M₁) (_ : Nontrivial M₂) (_ : Nontrivial M₃)
      (_ : Language.ring.Structure M₁) (_ : Language.ring.Structure M₂)
      (_ : Language.ring.Structure M₃)
      (I₁ I₂ : Language.ring.SyntacticInterpretation Language.ring)
      (π₁ : M₁ → M₂) (π₂ : M₂ → M₃) (_ : ¬ Function.Injective (π₂ ∘ π₁)),
      I₂.Interprets M₂ M₃ π₂ ∧ I₁.Interprets M₁ M₂ π₁ ∧
        (I₂.comp I₁).Interprets M₁ M₃ (π₂ ∘ π₁) := by
  obtain ⟨M₁, M₂, hM₁, hM₂, sM₁, sM₂, I₁, π₁, hπ₁, hI₁⟩ := exists_nontrivial_interprets
  exact ⟨M₁, M₂, M₂, hM₁, hM₂, hM₂, sM₁, sM₂, sM₂, I₁, SyntacticInterpretation.id _,
    π₁, _root_.id, hπ₁, interprets_id M₂, hI₁, (interprets_id M₂).comp hI₁⟩
end FirstOrder.Language
end CompositionWitnesses

section MultidimensionalSyntacticInterpretations
/- Explicit universes `u`, `v`, `u'`, `v'`, `w`, and `w'` allow `L`, `L'`, `M`, and `N` to vary
in independent universe levels. -/
universe u v u' v' w w'
namespace FirstOrder.Language
open BoundedFormula
/-- A $d$-dimensional *syntactic interpretation* (`SyntacticInterpretationD L L' d`) of a target
language $L'$ inside a source language $L$ in dimension $d \in \mathbb{N}$, specifying defining
$L$-formulas on $d$-tuples for the domain $D \subseteq M^d$ (`domFormula`), equality kernel
(`eqFormula`), function graphs (`funFormula`), and relations (`relFormula`). -/
@[ext]
structure SyntacticInterpretationD (L : Language.{u, v}) (L' : Language.{u', v'}) (d : ℕ) where
  /-- Defining $L$-formula $\psi_{\mathrm{dom}}(\bar{x})$ for the domain $D \subseteq M^d$. -/
  domFormula : L.BoundedFormula (Fin d) 0
  /-- Defining $L$-formula $\psi_=(\bar{x}_0, \bar{x}_1)$ for the equality kernel on $M^d$. -/
  eqFormula : L.BoundedFormula (Fin 2 × Fin d) 0
  /-- Defining $L$-formula $\psi_f(\bar{z}_0, \dots, \bar{z}_{m-1}, \bar{y})$ for the graph of
  each $m$-ary function symbol $f$ of $L'$. -/
  funFormula : ∀ {m : ℕ}, L'.Functions m → L.BoundedFormula ((Fin m ⊕ Fin 1) × Fin d) 0
  /-- Defining $L$-formula $\psi_R(\bar{z}_0, \dots, \bar{z}_{m-1})$ for the preimage of each
  $m$-ary relation symbol $R$ of $L'$. -/
  relFormula : ∀ {m : ℕ}, L'.Relations m → L.BoundedFormula (Fin m × Fin d) 0
variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {d : ℕ}
namespace SyntacticInterpretation
/-- Canonical embedding of a $1$-dimensional `SyntacticInterpretation` into
`SyntacticInterpretationD L L' 1`. -/
def toSyntacticInterpretationD (I : L.SyntacticInterpretation L') :
    L.SyntacticInterpretationD L' 1 where
  domFormula := I.domFormula
  eqFormula := BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) I.eqFormula
  funFormula f := BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.funFormula f)
  relFormula R := BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.relFormula R)

/-- Definitional unfolding of `I.toSyntacticInterpretationD`. -/
lemma toSyntacticInterpretationD_def (I : L.SyntacticInterpretation L') :
    I.toSyntacticInterpretationD =
      { domFormula := I.domFormula
        eqFormula := BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) I.eqFormula
        funFormula := fun f ↦ BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.funFormula f)
        relFormula := fun R ↦
          BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.relFormula R) } := rfl

/-- The domain formula of `I.toSyntacticInterpretationD` is `I.domFormula`. -/
@[simp, grind =] lemma toSyntacticInterpretationD_domFormula (I : L.SyntacticInterpretation L') :
    I.toSyntacticInterpretationD.domFormula = I.domFormula := rfl

/-- The equality formula of `I.toSyntacticInterpretationD` relabels `I.eqFormula` to
`Fin 2 × Fin 1`. -/
@[simp, grind =] lemma toSyntacticInterpretationD_eqFormula (I : L.SyntacticInterpretation L') :
    I.toSyntacticInterpretationD.eqFormula =
      BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) I.eqFormula := rfl

/-- Each function-graph formula of `I.toSyntacticInterpretationD` relabels `I.funFormula f` to
`(Fin m ⊕ Fin 1) × Fin 1`. -/
@[simp, grind =] lemma toSyntacticInterpretationD_funFormula (I : L.SyntacticInterpretation L')
    {m : ℕ} (f : L'.Functions m) :
    I.toSyntacticInterpretationD.funFormula f =
      BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.funFormula f) := rfl

/-- Each relation formula of `I.toSyntacticInterpretationD` relabels `I.relFormula R` to
`Fin m × Fin 1`. -/
@[simp, grind =] lemma toSyntacticInterpretationD_relFormula (I : L.SyntacticInterpretation L')
    {m : ℕ} (R : L'.Relations m) :
    I.toSyntacticInterpretationD.relFormula R =
      BoundedFormula.relabelVars (fun i ↦ Sum.inl (i, 0)) (I.relFormula R) := rfl
end SyntacticInterpretation

section DomainAndCoordinateD
variable {N : Type w'}
namespace SyntacticInterpretationD
/-- The domain subset $D(M) \subseteq M^d$ defined by `I.domFormula` in an $L$-structure $M$. -/
def domSet (I : L.SyntacticInterpretationD L' d) (M : Type w) [L.Structure M] : Set (Fin d → M) :=
  {a : Fin d → M | I.domFormula.Realize a default}

/-- Definitional unfolding of `SyntacticInterpretationD.domSet`. -/
lemma domSet_def (I : L.SyntacticInterpretationD L' d) (M : Type w) [L.Structure M] :
    I.domSet M = {a : Fin d → M | I.domFormula.Realize a default} := rfl

/-- Membership `a ∈ I.domSet M` holds iff `I.domFormula` holds at `a`. -/
@[simp, grind =] lemma mem_domSet_iff {M : Type w} [L.Structure M]
    (I : L.SyntacticInterpretationD L' d) (a : Fin d → M) :
    a ∈ I.domSet M ↔ I.domFormula.Realize a default := Iff.rfl

/-- The domain set of a literal `SyntacticInterpretationD` constructor is the realization set of
its `domFormula`. -/
@[simp, grind =] lemma mk_domSet (domFormula : L.BoundedFormula (Fin d) 0)
    (eqFormula : L.BoundedFormula (Fin 2 × Fin d) 0)
    (funFormula : ∀ {m : ℕ}, L'.Functions m → L.BoundedFormula ((Fin m ⊕ Fin 1) × Fin d) 0)
    (relFormula : ∀ {m : ℕ}, L'.Relations m → L.BoundedFormula (Fin m × Fin d) 0)
    (M : Type w) [L.Structure M] :
    ({ domFormula := domFormula, eqFormula := eqFormula,
       funFormula := funFormula, relFormula := relFormula } :
      L.SyntacticInterpretationD L' d).domSet M =
      {a : Fin d → M | domFormula.Realize a default} := rfl

/-- The $d$-dimensional coordinate interpretation `L.CoordinateInterpretation M N d` associated to
`I : L.SyntacticInterpretationD L' d` and a coordinate projection `π : (Fin d → M) → N`. -/
def toCoordinateInterpretation (I : L.SyntacticInterpretationD L' d) (M : Type w) [L.Structure M]
    (π : (Fin d → M) → N) : L.CoordinateInterpretation M N d where
  domain := I.domSet M
  interpFun := π

/-- Definitional unfolding of `SyntacticInterpretationD.toCoordinateInterpretation`. -/
lemma toCoordinateInterpretation_def (I : L.SyntacticInterpretationD L' d)
    (M : Type w) [L.Structure M] (π : (Fin d → M) → N) :
    I.toCoordinateInterpretation M π = ⟨I.domSet M, π⟩ := rfl

/-- The domain of `I.toCoordinateInterpretation M π` is `I.domSet M`. -/
@[simp, grind =] lemma toCoordinateInterpretation_domain (I : L.SyntacticInterpretationD L' d)
    (M : Type w) [L.Structure M] (π : (Fin d → M) → N) :
    (I.toCoordinateInterpretation M π).domain = I.domSet M := rfl

/-- The coordinate projection of `I.toCoordinateInterpretation M π` is `π`. -/
@[simp, grind =] lemma toCoordinateInterpretation_interpFun (I : L.SyntacticInterpretationD L' d)
    (M : Type w) [L.Structure M] (π : (Fin d → M) → N) :
    (I.toCoordinateInterpretation M π).interpFun = π := rfl
end SyntacticInterpretationD
namespace SyntacticInterpretation
/-- Membership in `I.toSyntacticInterpretationD.domSet M` is equivalent to the `0`-th coordinate
belonging to `I.domSet M`. -/
theorem mem_toSyntacticInterpretationD_domSet_iff {M : Type w} [L.Structure M]
    (I : L.SyntacticInterpretation L') (a : Fin 1 → M) :
    a ∈ I.toSyntacticInterpretationD.domSet M ↔ a 0 ∈ I.domSet M := by
  have ha : a = fun _ : Fin 1 ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
  rw [SyntacticInterpretationD.mem_domSet_iff, mem_domSet_iff,
    toSyntacticInterpretationD_domFormula]
  exact ⟨fun h ↦ ha ▸ h, fun h ↦ ha.symm ▸ h⟩

/-- The coordinate interpretation of `I.toSyntacticInterpretationD` coincides with
`I.toCoordinateInterpretation`. -/
@[simp]
theorem toSyntacticInterpretationD_toCoordinateInterpretation
    (I : L.SyntacticInterpretation L') (M : Type w) [L.Structure M] (π : M → N) :
    I.toSyntacticInterpretationD.toCoordinateInterpretation M (fun x ↦ π (x 0)) =
      I.toCoordinateInterpretation M π := by
  ext x
  · rw [SyntacticInterpretationD.toCoordinateInterpretation_domain,
      toCoordinateInterpretation_domain, Set.mem_ofPred]
    exact I.mem_toSyntacticInterpretationD_domSet_iff x
  · rw [SyntacticInterpretationD.toCoordinateInterpretation_interpFun,
      toCoordinateInterpretation_interpFun]
end SyntacticInterpretation
end DomainAndCoordinateD

section MultidimensionalSemantics
namespace SyntacticInterpretationD
/-- Semantic interpretation relation (`I.Interprets M N π`) asserting that the $d$-dimensional
syntactic interpretation `I : L.SyntacticInterpretationD L' d` interprets the $L'$-structure $N$
inside $M^d$ along the coordinate projection $\pi : M^d \to N$. -/
def Interprets (I : L.SyntacticInterpretationD L' d) (M : Type w) [L.Structure M]
    (N : Type w') [L'.Structure N] (π : (Fin d → M) → N) : Prop :=
  (∀ b : N, ∃ a ∈ I.domSet M, π a = b) ∧
  (∀ {a₁ a₂ : Fin d → M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
    (I.eqFormula.Realize (Function.uncurry (Fin.cases a₁ (fun _ ↦ a₂))) default ↔ π a₁ = π a₂)) ∧
  (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → Fin d → M) (y : Fin d → M),
    (∀ i, zs i ∈ I.domSet M) → y ∈ I.domSet M →
      ((I.funFormula f).Realize (Function.uncurry (Sum.elim zs (fun _ ↦ y))) default ↔
        Structure.funMap f (π ∘ zs) = π y)) ∧
  (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → Fin d → M),
    (∀ i, zs i ∈ I.domSet M) →
      ((I.relFormula R).Realize (Function.uncurry zs) default ↔ Structure.RelMap R (π ∘ zs)))
end SyntacticInterpretationD
variable {M : Type w} {N : Type w'} [L.Structure M] [L'.Structure N]
namespace SyntacticInterpretationD
/-- Unfolds `I.Interprets M N π` into surjectivity and definability of equality, functions, and
relations on `I.domSet M`. -/
@[grind =] lemma interprets_iff (I : L.SyntacticInterpretationD L' d)
    (π : (Fin d → M) → N) :
    I.Interprets M N π ↔
      (∀ b : N, ∃ a ∈ I.domSet M, π a = b) ∧
      (∀ {a₁ a₂ : Fin d → M}, a₁ ∈ I.domSet M → a₂ ∈ I.domSet M →
        (I.eqFormula.Realize (Function.uncurry (Fin.cases a₁ (fun _ ↦ a₂))) default ↔
          π a₁ = π a₂)) ∧
      (∀ {m : ℕ} (f : L'.Functions m) (zs : Fin m → Fin d → M) (y : Fin d → M),
        (∀ i, zs i ∈ I.domSet M) → y ∈ I.domSet M →
          ((I.funFormula f).Realize (Function.uncurry (Sum.elim zs (fun _ ↦ y))) default ↔
            Structure.funMap f (π ∘ zs) = π y)) ∧
      (∀ {m : ℕ} (R : L'.Relations m) (zs : Fin m → Fin d → M),
        (∀ i, zs i ∈ I.domSet M) →
          ((I.relFormula R).Realize (Function.uncurry zs) default ↔
            Structure.RelMap R (π ∘ zs))) := Iff.rfl

/-- Surjectivity of `π` on `I.domSet M` from `I.Interprets M N π`. -/
lemma Interprets.surjOn_dom {I : L.SyntacticInterpretationD L' d} {π : (Fin d → M) → N}
    (hI : I.Interprets M N π) (b : N) : ∃ a ∈ I.domSet M, π a = b := hI.1 b

/-- Equality-kernel equivalence on `I.domSet M` from `I.Interprets M N π`. -/
lemma Interprets.eqFormula_iff {I : L.SyntacticInterpretationD L' d} {π : (Fin d → M) → N}
    (hI : I.Interprets M N π) {a₁ a₂ : Fin d → M}
    (ha₁ : a₁ ∈ I.domSet M) (ha₂ : a₂ ∈ I.domSet M) :
    I.eqFormula.Realize (Function.uncurry (Fin.cases a₁ (fun _ ↦ a₂))) default ↔ π a₁ = π a₂ :=
  hI.2.1 ha₁ ha₂

/-- Function-graph equivalence on `I.domSet M` from `I.Interprets M N π`. -/
lemma Interprets.funFormula_iff {I : L.SyntacticInterpretationD L' d} {π : (Fin d → M) → N}
    (hI : I.Interprets M N π) {m : ℕ} (f : L'.Functions m) (zs : Fin m → Fin d → M) (y : Fin d → M)
    (hzs : ∀ i, zs i ∈ I.domSet M) (hy : y ∈ I.domSet M) :
    (I.funFormula f).Realize (Function.uncurry (Sum.elim zs (fun _ ↦ y))) default ↔
      Structure.funMap f (π ∘ zs) = π y := hI.2.2.1 f zs y hzs hy

/-- Relation equivalence on `I.domSet M` from `I.Interprets M N π`. -/
lemma Interprets.relFormula_iff {I : L.SyntacticInterpretationD L' d} {π : (Fin d → M) → N}
    (hI : I.Interprets M N π) {m : ℕ} (R : L'.Relations m) (zs : Fin m → Fin d → M)
    (hzs : ∀ i, zs i ∈ I.domSet M) :
    (I.relFormula R).Realize (Function.uncurry zs) default ↔ Structure.RelMap R (π ∘ zs) :=
  hI.2.2.2 R zs hzs

/-- Under `I.Interprets M N π`, the associated $d$-dimensional `CoordinateInterpretation` is
surjective on its domain. -/
theorem Interprets.isSurjectiveOnDomain {I : L.SyntacticInterpretationD L' d} {π : (Fin d → M) → N}
    (hI : I.Interprets M N π) :
    (I.toCoordinateInterpretation M π).IsSurjectiveOnDomain := by
  rw [CoordinateInterpretation.isSurjectiveOnDomain_iff]; simpa using hI.surjOn_dom

/-- On a nonempty target structure $N$, any $d$-dimensional syntactic interpretation with
`domFormula = ⊥` cannot interpret $N$ inside $M^d$ along any coordinate map `π : (Fin d → M) → N`.
-/
theorem not_interprets_of_domFormula_bot [Nonempty N] {I : L.SyntacticInterpretationD L' d}
    (hbot : I.domFormula = ⊥) (π : (Fin d → M) → N) :
    ¬ I.Interprets M N π := by
  obtain ⟨b⟩ := ‹Nonempty N›
  intro hI; obtain ⟨a, ha, _⟩ := hI.surjOn_dom b; rw [mem_domSet_iff, hbot] at ha; exact ha
end SyntacticInterpretationD
namespace SyntacticInterpretation
/-- If a $1$-dimensional syntactic interpretation satisfies `I.Interprets M N π`, then its
canonical $1$-dimensional embedding satisfies
`I.toSyntacticInterpretationD.Interprets M N (fun x ↦ π (x 0))`. -/
theorem Interprets.interprets_toSyntacticInterpretationD
    {I : L.SyntacticInterpretation L'} {π : M → N} (hI : I.Interprets M N π) :
    I.toSyntacticInterpretationD.Interprets M N (fun x ↦ π (x 0)) := by
  rw [SyntacticInterpretationD.interprets_iff]
  refine ⟨fun b ↦ ?_, fun {a₁ a₂} ha₁ ha₂ ↦ ?_, fun f zs y hzs hy ↦ ?_, fun R zs hzs ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hI.surjOn_dom b
    exact ⟨fun _ ↦ a, (I.mem_toSyntacticInterpretationD_domSet_iff _).mpr ha, rfl⟩
  · have h1 : a₁ 0 ∈ I.domSet M := (I.mem_toSyntacticInterpretationD_domSet_iff a₁).mp ha₁
    have h2 : a₂ 0 ∈ I.domSet M := (I.mem_toSyntacticInterpretationD_domSet_iff a₂).mp ha₂
    rw [toSyntacticInterpretationD_eqFormula, BoundedFormula.realize_relabelVars]
    have hcomp :
        (Sum.elim (Function.uncurry (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂))) (default : Fin 0 → M) ∘
          fun i : Fin 2 ↦ Sum.inl (i, (0 : Fin 1))) =
        Fin.cases (a₁ 0) (fun _ : Fin 1 ↦ a₂ 0) := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]; exact hI.eqFormula_iff h1 h2
  · have hzs0 : ∀ i, zs i 0 ∈ I.domSet M :=
      fun i ↦ (I.mem_toSyntacticInterpretationD_domSet_iff (zs i)).mp (hzs i)
    have hy0 : y 0 ∈ I.domSet M := (I.mem_toSyntacticInterpretationD_domSet_iff y).mp hy
    rw [toSyntacticInterpretationD_funFormula, BoundedFormula.realize_relabelVars]
    have hcomp :
        (Sum.elim (Function.uncurry (Sum.elim zs (fun _ : Fin 1 ↦ y))) (default : Fin 0 → M) ∘
          fun i : Fin _ ⊕ Fin 1 ↦ Sum.inl (i, (0 : Fin 1))) =
        Sum.elim (fun i ↦ zs i 0) (fun _ ↦ y 0) := by ext (_ | _) <;> rfl
    rw [hcomp]; exact hI.funFormula_iff f (fun i ↦ zs i 0) (y 0) hzs0 hy0
  · have hzs0 : ∀ i, zs i 0 ∈ I.domSet M :=
      fun i ↦ (I.mem_toSyntacticInterpretationD_domSet_iff (zs i)).mp (hzs i)
    rw [toSyntacticInterpretationD_relFormula, BoundedFormula.realize_relabelVars]
    have hcomp :
        (Sum.elim (Function.uncurry zs) (default : Fin 0 → M) ∘
          fun i : Fin _ ↦ Sum.inl (i, (0 : Fin 1))) =
        fun i ↦ zs i 0 := rfl
    rw [hcomp]; exact hI.relFormula_iff R (fun i ↦ zs i 0) hzs0
end SyntacticInterpretation
end MultidimensionalSemantics
end FirstOrder.Language
end MultidimensionalSyntacticInterpretations

section MultidimensionalWitnesses
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language.SyntacticInterpretationD
/-- Positive non-vacuity witness for `SyntacticInterpretationD.Interprets` via a non-injective ring
quotient projection on nontrivial carriers. -/
theorem exists_nontrivial_interprets :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N)
      (I : SyntacticInterpretationD Language.ring Language.ring 1)
      (π : (Fin 1 → M) → N) (_ : ¬ Function.Injective π),
      I.Interprets M N π := by
  obtain ⟨M, N, hM, hN, instM, instN, I, π₀, hπ₀, hI, _⟩ :=
    SyntacticInterpretation.exists_nontrivial_isQF
  refine ⟨M, N, hM, hN, instM, instN, I.toSyntacticInterpretationD, fun x ↦ π₀ (x 0), ?_,
    hI.interprets_toSyntacticInterpretationD⟩
  intro hinj; exact hπ₀ fun a b hab ↦ congrFun (@hinj (fun _ ↦ a) (fun _ ↦ b) hab) 0

/-- Negative non-tautology witness for `SyntacticInterpretationD.Interprets` on the nontrivial ring
carrier `ℤ`. -/
theorem exists_nontrivial_not_interprets :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.ring.Structure M)
      (I : SyntacticInterpretationD Language.ring Language.ring 1) (π : (Fin 1 → M) → M),
      ¬ I.Interprets M M π := by
  let _ : _root_.FirstOrder.Ring.CompatibleRing ℤ :=
    _root_.FirstOrder.Ring.compatibleRingOfRing ℤ
  exact ⟨ℤ, inferInstance, inferInstance, ⟨⊥, ⊥, fun _ ↦ ⊥, fun R ↦ R.elim⟩, fun x ↦ x 0,
    not_interprets_of_domFormula_bot rfl _⟩
end FirstOrder.Language.SyntacticInterpretationD
end MultidimensionalWitnesses

section LanguageHomomorphismInterpretations
/- Explicit universes `u`, `v`, `u'`, `v'`, and `w` allow `L`, `L'`, and `M` to vary in
independent universe levels. -/
universe u v u' v' w
namespace FirstOrder.Language
open BoundedFormula
variable {L : Language.{u, v}} {L' : Language.{u', v'}}
namespace SyntacticInterpretation
/-- The canonical quantifier-free $1$-dimensional syntactic interpretation
(`SyntacticInterpretation.ofLHom g`) of a sublanguage $L$ inside an expansion language $L'$ along a
language homomorphism `g : L →ᴸ L'`. -/
def ofLHom (g : L →ᴸ L') : L'.SyntacticInterpretation L where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula f :=
    Term.func (g.onFunction f) (fun i ↦ Term.var (Sum.inl (Sum.inl i))) ='
      Term.var (Sum.inl (Sum.inr 0))
  relFormula R := Relations.boundedFormula (g.onRelation R) (fun i ↦ Term.var (Sum.inl i))

/-- Definitional unfolding of `SyntacticInterpretation.ofLHom`. -/
lemma ofLHom_def (g : L →ᴸ L') :
    ofLHom g =
      { domFormula := ⊤
        eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
        funFormula := fun f ↦
          Term.func (g.onFunction f) (fun i ↦ Term.var (Sum.inl (Sum.inl i))) ='
            Term.var (Sum.inl (Sum.inr 0))
        relFormula := fun R ↦
          Relations.boundedFormula (g.onRelation R) (fun i ↦ Term.var (Sum.inl i)) } := rfl

/-- The domain formula of `ofLHom g` is `⊤`. -/
@[simp, grind =] lemma ofLHom_domFormula (g : L →ᴸ L') : (ofLHom g).domFormula = ⊤ := rfl

/-- The equality formula of `ofLHom g` is syntactic equality of free variables `0` and `1`. -/
@[simp, grind =] lemma ofLHom_eqFormula (g : L →ᴸ L') :
    (ofLHom g).eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := rfl

/-- Each function-graph formula of `ofLHom g` applies `g.onFunction f` to the input variables. -/
@[simp, grind =] lemma ofLHom_funFormula (g : L →ᴸ L') {m : ℕ} (f : L.Functions m) :
    (ofLHom g).funFormula f =
      (Term.func (g.onFunction f) (fun i ↦ Term.var (Sum.inl (Sum.inl i))) ='
        Term.var (Sum.inl (Sum.inr 0))) := rfl

/-- Each relation formula of `ofLHom g` applies `g.onRelation R` to the free variables. -/
@[simp, grind =] lemma ofLHom_relFormula (g : L →ᴸ L') {m : ℕ} (R : L.Relations m) :
    (ofLHom g).relFormula R =
      Relations.boundedFormula (g.onRelation R) (fun i ↦ Term.var (Sum.inl i)) := rfl

/-- The interpreted domain of `ofLHom g` in any `L'`-structure `M` is `Set.univ`. -/
@[simp, grind =] lemma ofLHom_domSet (g : L →ᴸ L') (M : Type w) [L'.Structure M] :
    (ofLHom g).domSet M = Set.univ := by ext; simp

/-- For the identity language homomorphism `LHom.id L`, `SyntacticInterpretation.ofLHom` coincides
with `SyntacticInterpretation.id L`. -/
@[simp, grind =]
theorem ofLHom_id : ofLHom (LHom.id L) = SyntacticInterpretation.id L := by ext <;> simp

/-- For any language homomorphism `g : L →ᴸ L'`, the syntactic interpretation
`SyntacticInterpretation.ofLHom g` is quantifier-free (`IsQF`). -/
theorem isQF_ofLHom (g : L →ᴸ L') : (SyntacticInterpretation.ofLHom g).IsQF := by
  rw [isQF_iff]
  exact ⟨by rw [ofLHom_domFormula]; exact BoundedFormula.IsQF.top,
    by rw [ofLHom_eqFormula]; exact BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
    fun _ ↦ by rw [ofLHom_funFormula]; exact BoundedFormula.IsQF.of_isAtomic (IsAtomic.equal _ _),
    fun _ ↦ by rw [ofLHom_relFormula]; exact BoundedFormula.IsQF.of_isAtomic (IsAtomic.rel _ _)⟩

/-- When an $L'$-structure $M$ is an expansion of an $L$-structure along `g : L →ᴸ L'`
(`[g.IsExpansionOn M]`), `SyntacticInterpretation.ofLHom g` interprets the $L$-reduct $M$ inside
the $L'$-structure $M$ along the identity map `_root_.id : M → M`. -/
theorem interprets_ofLHom (g : L →ᴸ L') (M : Type w)
    [Language.Structure L M] [Language.Structure L' M] [g.IsExpansionOn M] :
    (SyntacticInterpretation.ofLHom g).Interprets M M _root_.id := by
  rw [interprets_iff]
  exact ⟨fun b ↦ ⟨b, by simp, rfl⟩,
    fun _ _ ↦ by
      simp only [ofLHom_eqFormula, realize_bdEqual, Term.realize_var, Sum.elim_inl,
        Fin.cases_zero, id_eq]; rfl,
    fun _ _ _ _ _ ↦ by simp [ofLHom_funFormula, Term.realize],
    fun _ _ _ ↦ by simp [ofLHom_relFormula]⟩

/-- For any language homomorphism `g : L →ᴸ L'` and expansion `[g.IsExpansionOn M]`, the canonical
reduct interpretation `SyntacticInterpretation.ofLHom g` induces a $\Sigma_{n+1}$-to-$\Sigma_{n+1}$
coordinate interpretation from $L'$ to $L$ on $M$. -/
theorem isDeltaToDelta_isSigma_ofLHom (g : L →ᴸ L') (M : Type w)
    [Language.Structure L M] [Language.Structure L' M] [g.IsExpansionOn M]
    (α : Type*) (β : Type*) (n : ℕ) :
    ((SyntacticInterpretation.ofLHom g).toCoordinateInterpretation
      M _root_.id).IsDeltaToDeltaInterpretation
      {φ : L'.Formula ((α × Fin 1) ⊕ (β × Fin 1)) | IsSigma (n + 1) φ}
      {φ : L.Formula (α ⊕ β) | IsSigma (n + 1) φ} :=
  (SyntacticInterpretation.interprets_ofLHom g M).isDeltaToDelta_isSigma_of_isQF
    (SyntacticInterpretation.isQF_ofLHom g) n
end SyntacticInterpretation
/-- Any language expansion `g : L →ᴸ L'` (`[g.IsExpansionOn M]`) induces a $1$-dimensional
$\Delta$-to-$\Delta'$ coordinate interpretation `CoordinateInterpretation.id L' M` from the
relabeled `g.onFormula` image of `Δ` in $L'$ to `Δ` in $L$. -/
theorem CoordinateInterpretation.isDeltaToDeltaInterpretation_onFormula
    (g : L →ᴸ L') (M : Type w) [Language.Structure L M] [Language.Structure L' M]
    [g.IsExpansionOn M]
    {α β : Type*} (Δ : Set (L.Formula (α ⊕ β))) :
    (CoordinateInterpretation.id L' M).IsDeltaToDeltaInterpretation
      ((Formula.relabel (Sum.map (fun x : α ↦ (x, (0 : Fin 1))) _root_.id) ∘ g.onFormula) '' Δ)
      Δ := by
  rw [CoordinateInterpretation.isDeltaToDeltaInterpretation_iff]
  refine ⟨CoordinateInterpretation.isSurjectiveOnDomain_id, fun φ hφ ↦ ?_⟩
  refine ⟨Formula.relabel (Sum.map (fun x : α ↦ (x, (0 : Fin 1))) _root_.id) (g.onFormula φ),
    ⟨φ, hφ, rfl⟩, fun b ↦ ⟨b, fun a _ ↦ ?_⟩⟩
  rw [Formula.realize_relabel, ← g.realize_onFormula φ]
  have hcomp :
      (Sum.elim (Function.uncurry a) b ∘ Sum.map (fun x : α ↦ (x, (0 : Fin 1))) _root_.id) =
      Sum.elim (fun x ↦ (CoordinateInterpretation.id L' M).interpFun (a x)) b := by
    ext (_ | _) <;> simp [CoordinateInterpretation.id_interpFun]
  rw [hcomp]
end FirstOrder.Language
end LanguageHomomorphismInterpretations
