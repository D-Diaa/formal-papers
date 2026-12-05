module

public import PaperLib.Logic.MatrixLogic.ResiduatedParadefiniteCalculi
public import PaperLib.Logic.MatrixLogic.ResiduatedParadefiniteLogic

/-!
# Diamond Partition Rules and Partial Valuation for Residuated Paradefinite Calculi

Multi-variable $\Theta$-closure `FirstOrder.Language.Term.instSubtermClosure`, multi-variable
analyticity `MatrixLogic.SetSetCalculus.IsMultiThetaAnalytic`, the $\Theta$-closure
`MatrixLogic.resThetaClosure`, the diamond equivalence and middle-layer order characterization on
a bounded partition, and the partial `ParadefiniteSix` valuation `MatrixLogic.bpResVal` with its
unary (`~`, `∘`) and nullary (`⊤`, `⊥`) homomorphism lemmas. All results use standard Lean axioms.

## Main declarations

- **Multi-variable $\Theta$-closure**: `FirstOrder.Language.Term.instSubtermClosure`,
  `MatrixLogic.SetSetCalculus.IsMultiThetaAnalytic`, `MatrixLogic.resTheta`,
  `MatrixLogic.resThetaClosure`, `MatrixLogic.IsResThetaClosed`.
- **Bounded-partition helpers**: `MatrixLogic.BoundedPartition.rule_apply`, `rule_triple`,
  `rule_quad`.
- **Diamond partition and order**: `MatrixLogic.lamEf`, `lamEt`, `lamDiamond`, `lamT`, `lamF`,
  `lamMid`, `equivDiamond`, `lamB`, `lamN`, `lamOf`, `le_iff_ppImpCons_ppImpImp_mem_T`.
- **Partial valuation**: `MatrixLogic.bpResVal`, `bpResVal_realize_neg`, `bpResVal_realize_cons`,
  `bpResVal_realize_top`, `bpResVal_realize_bot`.
-/

public section

open FirstOrder FirstOrder.Language Order
universe u v w

/-! ### 1. Multi-Variable `Θ`-Closure and Analyticity -/

namespace FirstOrder.Language.Term
variable {L : Language.{u, v}} {P : Type w} {Q : Type*}

/-- Multi-variable $\Theta$-instantiation closure of $\Gamma_0$. -/
@[expose] def instSubtermClosure (Θ : Set (L.Term Q)) (Γ₀ : Set (L.Term P)) : Set (L.Term P) :=
  {φ | ∃ ψ ∈ Θ, ∃ σ : Q → L.Term P, (∀ q, σ q ∈ setSubtermClosure Γ₀) ∧ φ = ψ.subst σ}

theorem instSubtermClosure_def (Θ : Set (L.Term Q)) (Γ₀ : Set (L.Term P)) :
    instSubtermClosure Θ Γ₀ = {φ | ∃ ψ ∈ Θ, ∃ σ : Q → L.Term P,
      (∀ q, σ q ∈ setSubtermClosure Γ₀) ∧ φ = ψ.subst σ} := rfl

@[simp] theorem mem_instSubtermClosure_iff {Θ : Set (L.Term Q)} {Γ₀ : Set (L.Term P)}
    {φ : L.Term P} : φ ∈ instSubtermClosure Θ Γ₀ ↔
      ∃ ψ ∈ Θ, ∃ σ : Q → L.Term P, (∀ q, σ q ∈ setSubtermClosure Γ₀) ∧ φ = ψ.subst σ := Iff.rfl

theorem instSubtermClosure_mono {Θ₁ Θ₂ : Set (L.Term Q)} {Γ₁ Γ₂ : Set (L.Term P)}
    (hΘ : Θ₁ ⊆ Θ₂) (hΓ : Γ₁ ⊆ Γ₂) : instSubtermClosure Θ₁ Γ₁ ⊆ instSubtermClosure Θ₂ Γ₂ := by
  rintro φ ⟨ψ, hψ, σ, hσ, rfl⟩
  exact ⟨ψ, hΘ hψ, σ, fun q ↦ setSubtermClosure_mono hΓ (hσ q), rfl⟩

theorem setSubtermClosure_subset_instSubtermClosure {Θ : Set (L.Term Q)} {Γ₀ : Set (L.Term P)}
    {q₀ : Q} (hq₀ : (var q₀ : L.Term Q) ∈ Θ) :
    setSubtermClosure Γ₀ ⊆ instSubtermClosure Θ Γ₀ :=
  fun φ hφ ↦ ⟨var q₀, hq₀, fun _ ↦ φ, fun _ ↦ hφ, rfl⟩

theorem subset_instSubtermClosure {Θ : Set (L.Term Q)} {Γ₀ : Set (L.Term P)} {q₀ : Q}
    (hq₀ : (var q₀ : L.Term Q) ∈ Θ) : Γ₀ ⊆ instSubtermClosure Θ Γ₀ :=
  (subset_setSubtermClosure Γ₀).trans (setSubtermClosure_subset_instSubtermClosure hq₀)

theorem finite_instSubtermClosure [Finite Q] {Θ : Set (L.Term Q)} {Γ₀ : Set (L.Term P)}
    (hΘ : Θ.Finite) (hΓ : Γ₀.Finite) : (instSubtermClosure Θ Γ₀).Finite := by
  have : Finite (setSubtermClosure Γ₀) := (finite_setSubtermClosure hΓ).to_subtype
  refine (hΘ.biUnion fun ψ _ ↦ Set.finite_range fun σ : Q → setSubtermClosure Γ₀ ↦
    ψ.subst fun q ↦ (σ q : L.Term P)).subset ?_
  rintro φ ⟨ψ, hψ, σ, hσ, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨ψ, hψ, ⟨fun q ↦ ⟨σ q, hσ q⟩, rfl⟩⟩

end FirstOrder.Language.Term

namespace MatrixLogic

/-! ### 2. Multi-Variable `Θ`-Analyticity and Residuated `Θ`-Closure -/

/-- Multi-variable $\Theta$-analyticity of a $\textsc{Set-Set}$ calculus. -/
@[expose] def SetSetCalculus.IsMultiThetaAnalytic {L : Language.{u, v}} {P : Type w} {Q : Type*}
    (R : SetSetCalculus L P) (Θ : Set (L.Term Q)) : Prop :=
  ∀ Γ Δ : Set (L.Term P), SetSetProvable R Γ Δ →
    SetSetProvableIn R (Term.instSubtermClosure Θ (Γ ∪ Δ)) Γ Δ

theorem SetSetCalculus.isMultiThetaAnalytic_def {L : Language.{u, v}} {P : Type w} {Q : Type*}
    (R : SetSetCalculus L P) (Θ : Set (L.Term Q)) : R.IsMultiThetaAnalytic Θ =
      (∀ Γ Δ : Set (L.Term P), SetSetProvable R Γ Δ →
        SetSetProvableIn R (Term.instSubtermClosure Θ (Γ ∪ Δ)) Γ Δ) := rfl

theorem SetSetCalculus.isMultiThetaAnalytic_iff {L : Language.{u, v}} {P : Type w} {Q : Type*}
    (R : SetSetCalculus L P) (Θ : Set (L.Term Q)) : R.IsMultiThetaAnalytic Θ ↔
      ∀ Γ Δ : Set (L.Term P), SetSetProvable R Γ Δ →
        SetSetProvableIn R (Term.instSubtermClosure Θ (Γ ∪ Δ)) Γ Δ := Iff.rfl

/-- Five-schema set $\Theta = \{p, {\circ}p, {\circ}(p \Rightarrow q), {\uparrow}p,
{\downarrow}p\}$ for $\mathsf{R}_{\mathsf{up}}$ and $\mathsf{R}_{\leq}$. -/
@[expose] def resTheta : Set (ppImpLang.Term (Fin 2)) :=
  {Term.var 0, ppImpCons (Term.var 0), ppImpCons (ppImpImp (Term.var 0) (Term.var 1)),
    ppImpUp (Term.var 0), ppImpDown (Term.var 0)}

theorem resTheta_def : resTheta = {Term.var 0, ppImpCons (Term.var 0),
    ppImpCons (ppImpImp (Term.var 0) (Term.var 1)),
    ppImpUp (Term.var 0), ppImpDown (Term.var 0)} := rfl

@[simp] theorem mem_resTheta_iff {ψ : ppImpLang.Term (Fin 2)} :
    ψ ∈ resTheta ↔ ψ = Term.var 0 ∨ ψ = ppImpCons (Term.var 0) ∨
      ψ = ppImpCons (ppImpImp (Term.var 0) (Term.var 1)) ∨
      ψ = ppImpUp (Term.var 0) ∨ ψ = ppImpDown (Term.var 0) := by
  simp only [resTheta_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The finite $\Theta$-closure of `Γ ∪ Δ` under `resTheta`. -/
@[expose] def resThetaClosure {P : Type*} (Γ Δ : Set (ppImpLang.Term P)) :
    Set (ppImpLang.Term P) := Term.instSubtermClosure resTheta (Γ ∪ Δ)

theorem resThetaClosure_def {P : Type*} (Γ Δ : Set (ppImpLang.Term P)) :
    resThetaClosure Γ Δ = Term.instSubtermClosure resTheta (Γ ∪ Δ) := rfl

theorem mem_resThetaClosure_iff {P : Type*} {Γ Δ : Set (ppImpLang.Term P)}
    {φ : ppImpLang.Term P} : φ ∈ resThetaClosure Γ Δ ↔
      ∃ ψ ∈ resTheta, ∃ σ : Fin 2 → ppImpLang.Term P,
        (∀ i, σ i ∈ Term.setSubtermClosure (Γ ∪ Δ)) ∧ φ = ψ.subst σ := Iff.rfl

section ResThetaMembership
variable {P : Type*} {Γ Δ : Set (ppImpLang.Term P)}
theorem setSubtermClosure_subset_resThetaClosure :
    Term.setSubtermClosure (Γ ∪ Δ) ⊆ resThetaClosure Γ Δ := by
  rw [resThetaClosure_def]
  exact Term.setSubtermClosure_subset_instSubtermClosure (q₀ := 0) (by simp)

theorem subset_resThetaClosure_left : Γ ⊆ resThetaClosure Γ Δ := Set.subset_union_left.trans
  ((Term.subset_setSubtermClosure (Γ ∪ Δ)).trans setSubtermClosure_subset_resThetaClosure)

theorem subset_resThetaClosure_right : Δ ⊆ resThetaClosure Γ Δ := Set.subset_union_right.trans
  ((Term.subset_setSubtermClosure (Γ ∪ Δ)).trans setSubtermClosure_subset_resThetaClosure)

theorem mem_resThetaClosure_of_mem_setSubtermClosure {φ : ppImpLang.Term P}
    (hφ : φ ∈ Term.setSubtermClosure (Γ ∪ Δ)) : φ ∈ resThetaClosure Γ Δ :=
  setSubtermClosure_subset_resThetaClosure hφ

theorem ppImpCons_mem_resThetaClosure {φ : ppImpLang.Term P}
    (hφ : φ ∈ Term.setSubtermClosure (Γ ∪ Δ)) : ppImpCons φ ∈ resThetaClosure Γ Δ :=
  ⟨ppImpCons (Term.var 0), by simp, fun _ ↦ φ, fun _ ↦ hφ, by rw [ppImpCons_subst]; rfl⟩

theorem ppImpUp_mem_resThetaClosure {φ : ppImpLang.Term P}
    (hφ : φ ∈ Term.setSubtermClosure (Γ ∪ Δ)) : ppImpUp φ ∈ resThetaClosure Γ Δ :=
  ⟨ppImpUp (Term.var 0), by simp, fun _ ↦ φ, fun _ ↦ hφ, by rw [ppImpUp_subst]; rfl⟩

theorem ppImpDown_mem_resThetaClosure {φ : ppImpLang.Term P}
    (hφ : φ ∈ Term.setSubtermClosure (Γ ∪ Δ)) : ppImpDown φ ∈ resThetaClosure Γ Δ :=
  ⟨ppImpDown (Term.var 0), by simp, fun _ ↦ φ, fun _ ↦ hφ, by rw [ppImpDown_subst]; rfl⟩

theorem ppImpCons_ppImpImp_mem_resThetaClosure {φ ψ : ppImpLang.Term P}
    (hφ : φ ∈ Term.setSubtermClosure (Γ ∪ Δ)) (hψ : ψ ∈ Term.setSubtermClosure (Γ ∪ Δ)) :
    ppImpCons (ppImpImp φ ψ) ∈ resThetaClosure Γ Δ :=
  ⟨ppImpCons (ppImpImp (Term.var 0) (Term.var 1)), by simp, ![φ, ψ],
    fun i ↦ by fin_cases i <;> assumption, by rw [ppImpCons_subst, ppImpImp_subst]; rfl⟩
end ResThetaMembership

/-- Closure of an ambient analytic set `S` under `resTheta`-instances from `Λ`. -/
@[expose] def IsResThetaClosed {P : Type*} (Λ S : Set (ppImpLang.Term P)) : Prop :=
  (∀ φ ∈ Λ, φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpCons φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpUp φ ∈ S) ∧
  (∀ φ ∈ Λ, ppImpDown φ ∈ S) ∧ (∀ φ ∈ Λ, ∀ ψ ∈ Λ, ppImpCons (ppImpImp φ ψ) ∈ S)

theorem isResThetaClosed_def {P : Type*} (Λ S : Set (ppImpLang.Term P)) :
    IsResThetaClosed Λ S = ((∀ φ ∈ Λ, φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpCons φ ∈ S) ∧
      (∀ φ ∈ Λ, ppImpUp φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpDown φ ∈ S) ∧
      (∀ φ ∈ Λ, ∀ ψ ∈ Λ, ppImpCons (ppImpImp φ ψ) ∈ S)) := rfl

theorem isResThetaClosed_iff {P : Type*} (Λ S : Set (ppImpLang.Term P)) :
    IsResThetaClosed Λ S ↔ (∀ φ ∈ Λ, φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpCons φ ∈ S) ∧
      (∀ φ ∈ Λ, ppImpUp φ ∈ S) ∧ (∀ φ ∈ Λ, ppImpDown φ ∈ S) ∧
      (∀ φ ∈ Λ, ∀ ψ ∈ Λ, ppImpCons (ppImpImp φ ψ) ∈ S) := Iff.rfl

theorem isResThetaClosed_resThetaClosure {P : Type*} (Γ Δ : Set (ppImpLang.Term P)) :
    IsResThetaClosed (Term.setSubtermClosure (Γ ∪ Δ)) (resThetaClosure Γ Δ) :=
  ⟨fun _ ↦ mem_resThetaClosure_of_mem_setSubtermClosure, fun _ ↦ ppImpCons_mem_resThetaClosure,
   fun _ ↦ ppImpUp_mem_resThetaClosure, fun _ ↦ ppImpDown_mem_resThetaClosure,
   fun _ hφ _ hψ ↦ ppImpCons_ppImpImp_mem_resThetaClosure hφ hψ⟩
namespace IsResThetaClosed
variable {P : Type*} {Λ S : Set (ppImpLang.Term P)}
theorem subset (h : IsResThetaClosed Λ S) : Λ ⊆ S := fun _ hφ ↦ h.1 _ hφ

theorem mem (h : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) : φ ∈ S := h.1 φ hφ

theorem cons_mem (h : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    ppImpCons φ ∈ S := h.2.1 φ hφ

theorem up_mem (h : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    ppImpUp φ ∈ S := h.2.2.1 φ hφ

theorem down_mem (h : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    ppImpDown φ ∈ S := h.2.2.2.1 φ hφ

theorem cons_imp_mem (h : IsResThetaClosed Λ S) {φ ψ : ppImpLang.Term P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) : ppImpCons (ppImpImp φ ψ) ∈ S := h.2.2.2.2 φ hφ ψ hψ
end IsResThetaClosed

/-! ### 3. Bounded-Partition Rule Application Helpers -/

namespace BoundedPartition
variable {L : Language.{u, v}} {P : Type w} {R : SetSetCalculus L P} {S : Set (L.Term P)}
theorem not_mem_T_of_mem_F (bp : BoundedPartition R S) {φ : L.Term P} (hF : φ ∈ bp.F) :
    φ ∉ bp.T := fun hT ↦ bp.hdisj φ ⟨hT, hF⟩

theorem mem_F_of_not_mem_T (bp : BoundedPartition R S) {φ : L.Term P} (hS : φ ∈ S)
    (hnT : φ ∉ bp.T) : φ ∈ bp.F := (bp.hcomp φ hS).resolve_left hnT

theorem mem_F_iff_not_mem_T (bp : BoundedPartition R S) {φ : L.Term P} (hS : φ ∈ S) :
    φ ∈ bp.F ↔ φ ∉ bp.T := ⟨bp.not_mem_T_of_mem_F, bp.mem_F_of_not_mem_T hS⟩

theorem rule_apply (bp : BoundedPartition R S) {r : SetSetRule L P} (hr : r ∈ R.schemas)
    (σ : P → L.Term P) (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    (hS : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S) :
    ∃ δ ∈ r.conclusions, δ.subst σ ∈ bp.T := bp.hrule r hr σ hpre hS

theorem rule_triple (bp : BoundedPartition R S) {r : SetSetRule L P} (hr : r ∈ R.schemas)
    (σ : P → L.Term P) (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    {δ₁ δ₂ δ₃ : L.Term P} (hconc : r.conclusions = {δ₁, δ₂, δ₃})
    (hS₁ : δ₁.subst σ ∈ S) (hS₂ : δ₂.subst σ ∈ S) (hS₃ : δ₃.subst σ ∈ S) :
    δ₁.subst σ ∈ bp.T ∨ δ₂.subst σ ∈ bp.T ∨ δ₃.subst σ ∈ bp.T := by
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule r hr σ hpre fun δ hδ ↦ by
    rw [hconc] at hδ; rcases hδ with rfl | rfl | rfl <;> assumption
  rw [hconc] at hδ; rcases hδ with rfl | rfl | rfl
  exacts [Or.inl hδT, Or.inr (Or.inl hδT), Or.inr (Or.inr hδT)]

theorem rule_quad (bp : BoundedPartition R S) {r : SetSetRule L P} (hr : r ∈ R.schemas)
    (σ : P → L.Term P) (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    {δ₁ δ₂ δ₃ δ₄ : L.Term P} (hconc : r.conclusions = {δ₁, δ₂, δ₃, δ₄}) (hS₁ : δ₁.subst σ ∈ S)
    (hS₂ : δ₂.subst σ ∈ S) (hS₃ : δ₃.subst σ ∈ S) (hS₄ : δ₄.subst σ ∈ S) :
    δ₁.subst σ ∈ bp.T ∨ δ₂.subst σ ∈ bp.T ∨ δ₃.subst σ ∈ bp.T ∨ δ₄.subst σ ∈ bp.T := by
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule r hr σ hpre fun δ hδ ↦ by
    rw [hconc] at hδ; rcases hδ with rfl | rfl | rfl | rfl <;> assumption
  rw [hconc] at hδ; rcases hδ with rfl | rfl | rfl | rfl
  exacts [Or.inl hδT, Or.inr (Or.inl hδT), Or.inr (Or.inr (Or.inl hδT)),
    Or.inr (Or.inr (Or.inr hδT))]
end BoundedPartition

/-! ### 4. Diamond Partition Sets and Equivalence Relation -/

section DiamondPartitionDefs
variable {P : Type*} {R : SetSetCalculus ppImpLang P}
  {S : Set (ppImpLang.Term P)} (Λ : Set (ppImpLang.Term P)) (bp : BoundedPartition R S)

/-- Formulas in `Λ` falsified in `bp` whose consistency is true (`f(φ) = ef`). -/
@[expose] def lamEf : Set (ppImpLang.Term P) := {φ ∈ Λ | φ ∈ bp.F ∧ ppImpCons φ ∈ bp.T}

/-- Formulas in `Λ` both true and consistent in `bp` (`f(φ) = et`). -/
@[expose] def lamEt : Set (ppImpLang.Term P) := {φ ∈ Λ | φ ∈ bp.T ∧ ppImpCons φ ∈ bp.T}

/-- Non-consistent (diamond) formulas in `Λ` (`ppImpCons φ ∈ bp.F`). -/
@[expose] def lamDiamond : Set (ppImpLang.Term P) := {φ ∈ Λ | ppImpCons φ ∈ bp.F}

/-- Diamond formulas in `Λ` evaluating to `t` (`ppImpDown φ ∈ bp.F`). -/
@[expose] def lamT : Set (ppImpLang.Term P) := {φ ∈ lamDiamond Λ bp | ppImpDown φ ∈ bp.F}

/-- Diamond formulas in `Λ` evaluating to `f` (`ppImpUp φ ∈ bp.F`). -/
@[expose] def lamF : Set (ppImpLang.Term P) := {φ ∈ lamDiamond Λ bp | ppImpUp φ ∈ bp.F}

/-- Intermediate diamond formulas in `Λ` (`ppImpUp φ ∈ bp.T ∧ ppImpDown φ ∈ bp.T`). -/
@[expose] def lamMid : Set (ppImpLang.Term P) :=
  {φ ∈ lamDiamond Λ bp | ppImpUp φ ∈ bp.T ∧ ppImpDown φ ∈ bp.T}

/-- Consistency-mutual-implication equivalence relation `≡_◇` on `lamDiamond`. -/
@[expose] def equivDiamond (φ ψ : ppImpLang.Term P) : Prop := φ ∈ lamDiamond Λ bp ∧
  ψ ∈ lamDiamond Λ bp ∧ ppImpCons (ppImpImp φ ψ) ∈ bp.T ∧ ppImpCons (ppImpImp ψ φ) ∈ bp.T

/-- Canonical first `≡_◇`-class inside `lamMid`, representing `b`. -/
@[expose] noncomputable def lamB : Set (ppImpLang.Term P) := by
  classical
  exact if h : (lamMid Λ bp).Nonempty then
    {φ ∈ lamMid Λ bp | equivDiamond Λ bp (Classical.choose h) φ} else ∅

/-- Canonical complementary `≡_◇`-class inside `lamMid`, representing `n`. -/
@[expose] noncomputable def lamN : Set (ppImpLang.Term P) := lamMid Λ bp \ lamB Λ bp

/-- Partition piece of `Λ` corresponding to each truth value of `ParadefiniteSix`. -/
@[expose] noncomputable def lamOf : ParadefiniteSix → Set (ppImpLang.Term P)
  | .ef => lamEf Λ bp | .f => lamF Λ bp | .n => lamN Λ bp
  | .b => lamB Λ bp | .t => lamT Λ bp | .et => lamEt Λ bp

theorem lamEf_def : lamEf Λ bp = {φ ∈ Λ | φ ∈ bp.F ∧ ppImpCons φ ∈ bp.T} := rfl

theorem lamEt_def : lamEt Λ bp = {φ ∈ Λ | φ ∈ bp.T ∧ ppImpCons φ ∈ bp.T} := rfl

theorem lamDiamond_def : lamDiamond Λ bp = {φ ∈ Λ | ppImpCons φ ∈ bp.F} := rfl

theorem lamT_def : lamT Λ bp = {φ ∈ lamDiamond Λ bp | ppImpDown φ ∈ bp.F} := rfl

theorem lamF_def : lamF Λ bp = {φ ∈ lamDiamond Λ bp | ppImpUp φ ∈ bp.F} := rfl

theorem lamMid_def :
    lamMid Λ bp = {φ ∈ lamDiamond Λ bp | ppImpUp φ ∈ bp.T ∧ ppImpDown φ ∈ bp.T} := rfl

theorem equivDiamond_def (φ ψ : ppImpLang.Term P) :
    equivDiamond Λ bp φ ψ = (φ ∈ lamDiamond Λ bp ∧ ψ ∈ lamDiamond Λ bp ∧
      ppImpCons (ppImpImp φ ψ) ∈ bp.T ∧ ppImpCons (ppImpImp ψ φ) ∈ bp.T) := rfl

theorem lamB_def : lamB Λ bp = @dite _ ((lamMid Λ bp).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ {φ ∈ lamMid Λ bp | equivDiamond Λ bp (Classical.choose h) φ}) (fun _ ↦ ∅) := rfl

theorem lamN_def : lamN Λ bp = lamMid Λ bp \ lamB Λ bp := rfl

theorem lamOf_def : lamOf Λ bp = fun
    | .ef => lamEf Λ bp | .f => lamF Λ bp | .n => lamN Λ bp
    | .b => lamB Λ bp | .t => lamT Λ bp | .et => lamEt Λ bp := rfl
section
variable {Λ bp}
@[simp] theorem mem_lamEf_iff {φ : ppImpLang.Term P} :
    φ ∈ lamEf Λ bp ↔ φ ∈ Λ ∧ φ ∈ bp.F ∧ ppImpCons φ ∈ bp.T := Iff.rfl

@[simp] theorem mem_lamEt_iff {φ : ppImpLang.Term P} :
    φ ∈ lamEt Λ bp ↔ φ ∈ Λ ∧ φ ∈ bp.T ∧ ppImpCons φ ∈ bp.T := Iff.rfl

@[simp] theorem mem_lamDiamond_iff {φ : ppImpLang.Term P} :
    φ ∈ lamDiamond Λ bp ↔ φ ∈ Λ ∧ ppImpCons φ ∈ bp.F := Iff.rfl

@[simp] theorem mem_lamT_iff {φ : ppImpLang.Term P} :
    φ ∈ lamT Λ bp ↔ φ ∈ lamDiamond Λ bp ∧ ppImpDown φ ∈ bp.F := Iff.rfl

@[simp] theorem mem_lamF_iff {φ : ppImpLang.Term P} :
    φ ∈ lamF Λ bp ↔ φ ∈ lamDiamond Λ bp ∧ ppImpUp φ ∈ bp.F := Iff.rfl

@[simp] theorem mem_lamMid_iff {φ : ppImpLang.Term P} :
    φ ∈ lamMid Λ bp ↔ φ ∈ lamDiamond Λ bp ∧ ppImpUp φ ∈ bp.T ∧ ppImpDown φ ∈ bp.T := Iff.rfl

theorem equivDiamond_iff {φ ψ : ppImpLang.Term P} :
    equivDiamond Λ bp φ ψ ↔ φ ∈ lamDiamond Λ bp ∧ ψ ∈ lamDiamond Λ bp ∧
      ppImpCons (ppImpImp φ ψ) ∈ bp.T ∧ ppImpCons (ppImpImp ψ φ) ∈ bp.T := Iff.rfl

@[simp] theorem mem_lamN_iff {φ : ppImpLang.Term P} :
    φ ∈ lamN Λ bp ↔ φ ∈ lamMid Λ bp ∧ φ ∉ lamB Λ bp := Iff.rfl
end
@[simp] theorem lamOf_ef : lamOf Λ bp .ef = lamEf Λ bp := rfl

@[simp] theorem lamOf_f : lamOf Λ bp .f = lamF Λ bp := rfl

@[simp] theorem lamOf_n : lamOf Λ bp .n = lamN Λ bp := rfl

@[simp] theorem lamOf_b : lamOf Λ bp .b = lamB Λ bp := rfl

@[simp] theorem lamOf_t : lamOf Λ bp .t = lamT Λ bp := rfl

@[simp] theorem lamOf_et : lamOf Λ bp .et = lamEt Λ bp := rfl

theorem lamB_subset_lamMid : lamB Λ bp ⊆ lamMid Λ bp := by
  classical intro φ hφ; rw [lamB_def] at hφ; split_ifs at hφ; exacts [hφ.1, False.elim hφ]

theorem lamN_subset_lamMid : lamN Λ bp ⊆ lamMid Λ bp := Set.sdiff_subset

theorem lamT_subset_lamDiamond : lamT Λ bp ⊆ lamDiamond Λ bp := fun _ h ↦ h.1

theorem lamF_subset_lamDiamond : lamF Λ bp ⊆ lamDiamond Λ bp := fun _ h ↦ h.1

theorem lamMid_subset_lamDiamond : lamMid Λ bp ⊆ lamDiamond Λ bp := fun _ h ↦ h.1

theorem lamOf_subset (a : ParadefiniteSix) : lamOf Λ bp a ⊆ Λ := by
  cases a; exacts [fun _ h ↦ h.1, fun _ h ↦ h.1.1, fun _ h ↦ h.1.1.1,
    fun _ h ↦ (lamB_subset_lamMid Λ bp h).1.1, fun _ h ↦ h.1.1, fun _ h ↦ h.1]

theorem lamMid_eq_union : lamMid Λ bp = lamB Λ bp ∪ lamN Λ bp :=
  (Set.union_sdiff_cancel (lamB_subset_lamMid Λ bp)).symm
end DiamondPartitionDefs

/-! ### 5. Lemma `diamondrules`: Partition, Equivalence, and Order -/

section DiamondRules
variable {P : Type*} {R : SetSetCalculus ppImpLang P}
  {Λ S : Set (ppImpLang.Term P)} {bp : BoundedPartition R S}

private noncomputable def subst2 (p : P) (φ ψ : ppImpLang.Term P) : P → ppImpLang.Term P :=
  fun x ↦ by classical exact if x = p then φ else ψ

private theorem subst2_left (p : P) (φ ψ : ppImpLang.Term P) : subst2 p φ ψ p = φ := by
  classical simp [subst2]

private theorem subst2_right {p q : P} (hpq : p ≠ q) (φ ψ : ppImpLang.Term P) :
    subst2 p φ ψ q = ψ := by classical simp [subst2, hpq.symm]

private noncomputable def subst3 (p q : P) (φ ψ χ : ppImpLang.Term P) : P → ppImpLang.Term P :=
  fun x ↦ by classical exact if x = p then φ else if x = q then ψ else χ

private theorem subst3_left (p q : P) (φ ψ χ : ppImpLang.Term P) :
    subst3 p q φ ψ χ p = φ := by classical simp [subst3]

private theorem subst3_mid {p q : P} (hpq : p ≠ q) (φ ψ χ : ppImpLang.Term P) :
    subst3 p q φ ψ χ q = ψ := by classical simp [subst3, hpq.symm]

private theorem subst3_right {p q r : P} (hpr : p ≠ r) (hqr : q ≠ r)
    (φ ψ χ : ppImpLang.Term P) : subst3 p q φ ψ χ r = χ := by
  classical simp [subst3, hpr.symm, hqr.symm]

private theorem diamR_mem {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    {x : SetSetRule ppImpLang P} (hx : x ∈ resDiamondRules p q r) : x ∈ R.schemas :=
  hD (by rw [resDiamondCalc_schemas]; exact hx)

private theorem diamondRule1_apply {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    ppImpUp φ ∈ bp.T ∨ ppImpDown φ ∈ bp.T := by
  have hr : resDiamondRule1 p ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨∅, {ppImpUp (Term.var p), ppImpDown (Term.var p)}⟩ :
    SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [ppImpUp_subst, ppImpDown_subst] using bp.rule_pair hr (fun _ ↦ φ)
    (fun _ hγ ↦ False.elim hγ) rfl (by rw [ppImpUp_subst]; exact hΛS.up_mem hφ)
    (by rw [ppImpDown_subst]; exact hΛS.down_mem hφ)

private theorem diamondRule4_apply {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) :
    ppImpDown ψ ∈ bp.T ∨ ppImpCons φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resDiamondRule4 p q ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨∅, {ppImpDown (Term.var p), ppImpCons (Term.var q),
    ppImpCons (ppImpImp (Term.var q) (Term.var p))}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst2_left, subst2_right hpq] using bp.rule_triple hr (subst2 p ψ φ)
    (fun _ hγ ↦ False.elim hγ) rfl (by simpa [subst2_left] using hΛS.down_mem hψ)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

private theorem diamondRule5_apply {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) :
    ppImpUp φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resDiamondRule5 p q ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨∅, {ppImpUp (Term.var p),
    ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst2_left, subst2_right hpq] using bp.rule_pair hr (subst2 p φ ψ)
    (fun _ hγ ↦ False.elim hγ) rfl (by simpa [subst2_left] using hΛS.up_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

private theorem diamondRule6_apply {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (hup : ppImpUp φ ∈ bp.T) (himp : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpUp ψ ∈ bp.T := by
  have hr : resDiamondRule6 p q ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨{ppImpUp (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
    {ppImpCons (Term.var p), ppImpUp (Term.var q)}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst2_left, subst2_right hpq] using bp.rule_pair hr (subst2 p φ ψ)
    (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [subst2_left, subst2_right hpq]) rfl
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_right hpq] using hΛS.up_mem hψ)

private theorem diamondRule7_apply {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (hdn : ppImpDown ψ ∈ bp.T) (himp : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons ψ ∈ bp.T ∨ ppImpDown φ ∈ bp.T := by
  have hr : resDiamondRule7 p q ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨{ppImpDown (Term.var q), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
    {ppImpCons (Term.var q), ppImpDown (Term.var p)}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst2_left, subst2_right hpq] using bp.rule_pair hr (subst2 p φ ψ)
    (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [subst2_left, subst2_right hpq]) rfl
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)
    (by simpa [subst2_left] using hΛS.down_mem hφ)

/-- `lamDiamond` decomposes as `lamF ∪ lamT ∪ lamMid` (item (1) of `diamondrules`). -/
theorem lamDiamond_eq_union (hΛS : IsResThetaClosed Λ S) :
    lamDiamond Λ bp = lamF Λ bp ∪ lamT Λ bp ∪ lamMid Λ bp := by
  ext φ; constructor
  · intro hφ; by_cases hup : ppImpUp φ ∈ bp.T
    · by_cases hdn : ppImpDown φ ∈ bp.T
      · exact Or.inr ⟨hφ, hup, hdn⟩
      · exact Or.inl (Or.inr ⟨hφ, bp.mem_F_of_not_mem_T (hΛS.down_mem hφ.1) hdn⟩)
    · exact Or.inl (Or.inl ⟨hφ, bp.mem_F_of_not_mem_T (hΛS.up_mem hφ.1) hup⟩)
  · rintro ((h | h) | h) <;> exact h.1

/-- Disjointness of `lamF` and `lamT` from $\mathsf{r}^\Diamond_{\uparrow\mathsf{or}\downarrow}$. -/
theorem disjoint_lamF_lamT {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) : Disjoint (lamF Λ bp) (lamT Λ bp) :=
  Set.disjoint_left.mpr fun _ hF hT ↦
    (diamondRule1_apply (bp := bp) hD hΛS hF.1.1).elim
      (bp.not_mem_T_of_mem_F hF.2) (bp.not_mem_T_of_mem_F hT.2)

/-- Pairwise disjointness of the six partition pieces `lamOf Λ bp a`. -/
theorem pairwise_disjoint_lamOf {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) :
    Pairwise fun a c : ParadefiniteSix ↦ Disjoint (lamOf Λ bp a) (lamOf Λ bp c) := by
  intro a c hac
  have hFT := Set.disjoint_left.mp (disjoint_lamF_lamT (bp := bp) (Λ := Λ) hD hΛS)
  have hBM := lamB_subset_lamMid Λ bp
  refine Set.disjoint_left.mpr fun φ h1 h2 ↦ ?_
  cases a <;> cases c <;> simp only [lamOf_ef, lamOf_f, lamOf_n, lamOf_b, lamOf_t,
    lamOf_et] at h1 h2 <;> first
    | exact absurd rfl hac | exact hFT h1 h2 | exact hFT h2 h1 | exact h1.2 h2 | exact h2.2 h1
    | exact bp.hdisj _ ⟨h1.2.1, h2.2.1⟩ | exact bp.hdisj _ ⟨h2.2.1, h1.2.1⟩
    | exact bp.hdisj _ ⟨h1.2.2, h2.1.2⟩ | exact bp.hdisj _ ⟨h2.2.2, h1.1.2⟩
    | exact bp.hdisj _ ⟨h1.2.2, h2.1.1.2⟩ | exact bp.hdisj _ ⟨h2.2.2, h1.1.1.2⟩
    | exact bp.hdisj _ ⟨h1.2.2, (hBM h2).1.2⟩ | exact bp.hdisj _ ⟨h2.2.2, (hBM h1).1.2⟩
    | exact bp.hdisj _ ⟨h2.1.2.1, h1.2⟩ | exact bp.hdisj _ ⟨h1.1.2.1, h2.2⟩
    | exact bp.hdisj _ ⟨(hBM h2).2.1, h1.2⟩ | exact bp.hdisj _ ⟨(hBM h1).2.1, h2.2⟩
    | exact bp.hdisj _ ⟨h1.1.2.2, h2.2⟩ | exact bp.hdisj _ ⟨h2.1.2.2, h1.2⟩
    | exact bp.hdisj _ ⟨(hBM h1).2.2, h2.2⟩ | exact bp.hdisj _ ⟨(hBM h2).2.2, h1.2⟩

/-- Exhaustiveness: every `φ ∈ Λ` lies in `lamOf Λ bp a` for some `a : ParadefiniteSix`. -/
theorem exists_mem_lamOf (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    ∃ a : ParadefiniteSix, φ ∈ lamOf Λ bp a := by
  by_cases hcons : ppImpCons φ ∈ bp.T
  · by_cases hφT : φ ∈ bp.T; exacts [⟨.et, hφ, hφT, hcons⟩,
      ⟨.ef, hφ, bp.mem_F_of_not_mem_T (hΛS.mem hφ) hφT, hcons⟩]
  · have hdia : φ ∈ lamDiamond Λ bp := ⟨hφ, bp.mem_F_of_not_mem_T (hΛS.cons_mem hφ) hcons⟩
    rw [lamDiamond_eq_union hΛS] at hdia
    rcases hdia with (hF | hT) | hM
    · exact ⟨.f, hF⟩
    · exact ⟨.t, hT⟩
    · rw [lamMid_eq_union] at hM; rcases hM with hB | hN; exacts [⟨.b, hB⟩, ⟨.n, hN⟩]

theorem iUnion_lamOf_eq (hΛS : IsResThetaClosed Λ S) : ⋃ a : ParadefiniteSix, lamOf Λ bp a = Λ :=
  Set.eq_of_subset_of_subset (Set.iUnion_subset fun a ↦ lamOf_subset Λ bp a)
    (fun _ hφ ↦ Set.mem_iUnion.mpr (exists_mem_lamOf hΛS hφ))

/-- Reflexivity of `equivDiamond` on `lamDiamond` ($\mathsf{r}^\Diamond_{\mathsf{id}}$). -/
theorem equivDiamond_refl {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ lamDiamond Λ bp) :
    equivDiamond Λ bp φ φ := by
  have hr : resDiamondRule2 p ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨∅, {ppImpCons (ppImpImp (Term.var p) (Term.var p))}⟩ :
    SetSetRule ppImpLang P) ∈ R.schemas at hr
  have hid := bp.rule_single hr (fun _ ↦ φ) (fun _ hγ ↦ False.elim hγ) rfl
    (by rw [ppImpCons_subst, ppImpImp_subst]; exact hΛS.cons_imp_mem hφ.1 hφ.1)
  rw [ppImpCons_subst, ppImpImp_subst] at hid; exact ⟨hφ, hφ, hid, hid⟩

/-- Symmetry of `equivDiamond`. -/
theorem equivDiamond_symm {φ ψ : ppImpLang.Term P} (h : equivDiamond Λ bp φ ψ) :
    equivDiamond Λ bp ψ φ := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private theorem diamondRule3_apply {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ χ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hχ : χ ∈ Λ)
    (h12 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) (h23 : ppImpCons (ppImpImp ψ χ) ∈ bp.T) :
    ppImpCons ψ ∈ bp.T ∨ ppImpCons (ppImpImp φ χ) ∈ bp.T := by
  have hr : resDiamondRule3 p q r ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (Term.var q) (Term.var r))}, {ppImpCons (Term.var q),
      ppImpCons (ppImpImp (Term.var p) (Term.var r))}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst3_left, subst3_mid hpq, subst3_right hpr hqr] using bp.rule_pair hr
    (subst3 p q φ ψ χ)
    (fun γ hγ ↦ by rcases hγ with rfl | rfl <;>
      simpa [subst3_left, subst3_mid hpq, subst3_right hpr hqr])
    rfl (by simpa [subst3_mid hpq] using hΛS.cons_mem hψ)
    (by simpa [subst3_left, subst3_right hpr hqr] using hΛS.cons_imp_mem hφ hχ)

/-- Transitivity of `equivDiamond` ($\mathsf{r}^\Diamond_{\mathsf{trans}}$). -/
theorem equivDiamond_trans {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ χ : ppImpLang.Term P} (h12 : equivDiamond Λ bp φ ψ)
    (h23 : equivDiamond Λ bp ψ χ) : equivDiamond Λ bp φ χ := by
  have hψnotT := bp.not_mem_T_of_mem_F h12.2.1.2
  exact ⟨h12.1, h23.2.1,
    (diamondRule3_apply hpq hpr hqr hD hΛS h12.1.1 h12.2.1.1 h23.2.1.1
      h12.2.2.1 h23.2.2.1).resolve_left hψnotT,
    (diamondRule3_apply hpq hpr hqr hD hΛS h23.2.1.1 h12.2.1.1 h12.1.1
      h23.2.2.2 h12.2.2.2).resolve_left hψnotT⟩

/-- Every pair in `lamF` is `equivDiamond`-equivalent ($\mathsf{r}^\Diamond_{\geq\mathbf{f}}$). -/
theorem equivDiamond_of_mem_lamF {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamF Λ bp) (hψ : ψ ∈ lamF Λ bp) :
    equivDiamond Λ bp φ ψ :=
  ⟨hφ.1, hψ.1,
    (diamondRule5_apply (bp := bp) hpq hD hΛS hφ.1.1 hψ.1.1).resolve_left
      (bp.not_mem_T_of_mem_F hφ.2),
    (diamondRule5_apply (bp := bp) hpq hD hΛS hψ.1.1 hφ.1.1).resolve_left
      (bp.not_mem_T_of_mem_F hψ.2)⟩

/-- Every pair in `lamT` is `equivDiamond`-equivalent ($\mathsf{r}^\Diamond_{\leq\mathbf{t}}$). -/
theorem equivDiamond_of_mem_lamT {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamT Λ bp) (hψ : ψ ∈ lamT Λ bp) :
    equivDiamond Λ bp φ ψ := by
  have hT {x y} (hx : x ∈ lamT Λ bp) (hy : y ∈ lamT Λ bp) : ppImpCons (ppImpImp x y) ∈ bp.T := by
    rcases diamondRule4_apply (bp := bp) hpq hD hΛS hx.1.1 hy.1.1 with h | h | h
    exacts [absurd h (bp.not_mem_T_of_mem_F hy.2), absurd h (bp.not_mem_T_of_mem_F hx.1.2), h]
  exact ⟨hφ.1, hψ.1, hT hφ hψ, hT hψ hφ⟩

/-- `lamMid` is closed under `equivDiamond` ($\mathsf{r}^\Diamond_{\mathsf{incclass}_1}$,
$\mathsf{r}^\Diamond_{\mathsf{incclass}_2}$). -/
theorem mem_lamMid_of_equivDiamond {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamMid Λ bp) (heq : equivDiamond Λ bp φ ψ) :
    ψ ∈ lamMid Λ bp :=
  ⟨heq.2.1,
    (diamondRule6_apply hpq hD hΛS hφ.1.1 heq.2.1.1 hφ.2.1 heq.2.2.1).resolve_left
      (bp.not_mem_T_of_mem_F hφ.1.2),
    (diamondRule7_apply hpq hD hΛS heq.2.1.1 hφ.1.1 hφ.2.2 heq.2.2.2).resolve_left
      (bp.not_mem_T_of_mem_F hφ.1.2)⟩

/-- Inside `lamMid`, `cons (φ ⇒ ψ) ∈ bp.T` yields `equivDiamond φ ψ`
($\mathsf{r}^\Diamond_{\mathsf{incclass}_3}$). -/
theorem ppImpCons_ppImpImp_mem_T_iff_equivDiamond {p q r : P} (hpq : p ≠ q)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamMid Λ bp) (hψ : ψ ∈ lamMid Λ bp) :
    ppImpCons (ppImpImp φ ψ) ∈ bp.T ↔ equivDiamond Λ bp φ ψ := by
  refine ⟨fun h12 ↦ ?_, fun h ↦ h.2.2.1⟩
  have hr : resDiamondRule8 p q ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨{ppImpUp (Term.var p), ppImpDown (Term.var q),
    ppImpCons (ppImpImp (Term.var p) (Term.var q))}, {ppImpCons (Term.var q),
      ppImpCons (ppImpImp (Term.var q) (Term.var p))}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  have hres := bp.rule_pair hr (subst2 p φ ψ)
    (fun γ hγ ↦ by rcases hγ with rfl | rfl | rfl <;>
      simpa [subst2_left,
        subst2_right hpq] using (by first | exact hφ.2.1 | exact hψ.2.2 | exact h12))
    rfl (by simpa [subst2_right hpq] using hΛS.cons_mem hψ.1.1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hψ.1.1 hφ.1.1)
  have h21 : ppImpCons (ppImpImp ψ φ) ∈ bp.T := by
    simpa [subst2_left, subst2_right hpq] using
      hres.resolve_left (by simpa [subst2_right hpq] using bp.not_mem_T_of_mem_F hψ.1.2)
  exact ⟨hφ.1, hψ.1, h12, h21⟩

private theorem trilemma_lamMid {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ₁ φ₂ φ₃ : ppImpLang.Term P} (h₁ : φ₁ ∈ lamMid Λ bp) (h₂ : φ₂ ∈ lamMid Λ bp)
    (h₃ : φ₃ ∈ lamMid Λ bp) :
    equivDiamond Λ bp φ₁ φ₂ ∨ equivDiamond Λ bp φ₁ φ₃ ∨ equivDiamond Λ bp φ₂ φ₃ := by
  have hr : resDiamondRule9 p q r ∈ R.schemas := diamR_mem hD (by rw [resDiamondRules_def]; simp)
  change (⟨{ppImpDown (Term.var p), ppImpUp (Term.var r)},
    {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
     ppImpCons (ppImpImp (Term.var p) (Term.var r)),
     ppImpCons (ppImpImp (Term.var q) (Term.var r))}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  have h4 : ppImpCons φ₁ ∈ bp.T ∨ ppImpCons (ppImpImp φ₁ φ₂) ∈ bp.T ∨
      ppImpCons (ppImpImp φ₁ φ₃) ∈ bp.T ∨ ppImpCons (ppImpImp φ₂ φ₃) ∈ bp.T := by
    simpa [subst3_left, subst3_mid hpq, subst3_right hpr hqr] using bp.rule_quad hr
      (subst3 p q φ₁ φ₂ φ₃)
      (fun γ hγ ↦ by rcases hγ with rfl | rfl <;>
        simpa [subst3_left, subst3_right hpr hqr] using (by first | exact h₁.2.2 | exact h₃.2.1))
      rfl (by simpa [subst3_left] using hΛS.cons_mem h₁.1.1)
      (by simpa [subst3_left, subst3_mid hpq] using hΛS.cons_imp_mem h₁.1.1 h₂.1.1)
      (by simpa [subst3_left, subst3_right hpr hqr] using hΛS.cons_imp_mem h₁.1.1 h₃.1.1)
      (by simpa [subst3_mid hpq, subst3_right hpr hqr] using hΛS.cons_imp_mem h₂.1.1 h₃.1.1)
  let hiff {x y : ppImpLang.Term P} (hx : x ∈ lamMid Λ bp) (hy : y ∈ lamMid Λ bp) :=
    (ppImpCons_ppImpImp_mem_T_iff_equivDiamond (bp := bp) hpq hD hΛS hx hy).mp
  rcases h4 with h | h | h | h
  · exact absurd h (bp.not_mem_T_of_mem_F h₁.1.2)
  · exact Or.inl (hiff h₁ h₂ h)
  · exact Or.inr (Or.inl (hiff h₁ h₃ h))
  · exact Or.inr (Or.inr (hiff h₂ h₃ h))

/-- Every pair in `lamB` is `equivDiamond`-equivalent. -/
theorem equivDiamond_of_mem_lamB {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamB Λ bp) (hψ : ψ ∈ lamB Λ bp) :
    equivDiamond Λ bp φ ψ := by
  classical rw [lamB_def] at hφ hψ; split_ifs at hφ hψ
  exacts [equivDiamond_trans hpq hpr hqr hD hΛS (equivDiamond_symm hφ.2) hψ.2, False.elim hφ]

/-- Every pair in `lamN` is `equivDiamond`-equivalent ($\mathsf{r}^\Diamond_{\mathsf{just}_2}$). -/
theorem equivDiamond_of_mem_lamN {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamN Λ bp) (hψ : ψ ∈ lamN Λ bp) :
    equivDiamond Λ bp φ ψ := by
  classical have hne : (lamMid Λ bp).Nonempty := ⟨φ, hφ.1⟩
  have hnw {x} (hx : x ∈ lamN Λ bp) : ¬ equivDiamond Λ bp (Classical.choose hne) x :=
    fun heq ↦ hx.2 (by rw [lamB_def]; split_ifs; exact ⟨hx.1, heq⟩)
  rcases trilemma_lamMid hpq hpr hqr hD hΛS (Classical.choose_spec hne) hφ.1 hψ.1 with h | h | h
  exacts [absurd h (hnw hφ), absurd h (hnw hψ), h]

/-- Formulas in `lamB` and `lamN` have `cons (φ ⇒ ψ) ∉ bp.T` and `cons (ψ ⇒ φ) ∉ bp.T`. -/
theorem not_ppImpCons_ppImpImp_mem_T_of_mem_lamB_lamN {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamB Λ bp) (hψ : ψ ∈ lamN Λ bp) :
    ppImpCons (ppImpImp φ ψ) ∉ bp.T ∧ ppImpCons (ppImpImp ψ φ) ∉ bp.T := by
  classical have hφM := lamB_subset_lamMid Λ bp hφ
  have hne : (lamMid Λ bp).Nonempty := ⟨φ, hφM⟩; rw [lamB_def] at hφ; split_ifs at hφ
  have hnφψ : ¬ equivDiamond Λ bp φ ψ := fun heq ↦ hψ.2 (by
    rw [lamB_def]; split_ifs; exact ⟨hψ.1, equivDiamond_trans hpq hpr hqr hD hΛS hφ.2 heq⟩)
  exact ⟨fun h12 ↦ hnφψ ((ppImpCons_ppImpImp_mem_T_iff_equivDiamond hpq hD hΛS hφM hψ.1).mp h12),
    fun h21 ↦ hnφψ (equivDiamond_symm
      ((ppImpCons_ppImpImp_mem_T_iff_equivDiamond hpq hD hΛS hψ.1 hφM).mp h21))⟩

/-- Order characterization on $\{\mathbf{f}, \mathbf{n}, \mathbf{b}, \mathbf{t}\}$
(item (3) of `diamondrules`). -/
theorem le_iff_ppImpCons_ppImpImp_mem_T {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {a c : ParadefiniteSix} (ha1 : a ≠ .ef) (ha2 : a ≠ .et) (hc1 : c ≠ .ef) (hc2 : c ≠ .et)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamOf Λ bp a) (hψ : ψ ∈ lamOf Λ bp c) :
    a ≤ c ↔ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hφdia : φ ∈ lamDiamond Λ bp := by
    cases a; exacts [absurd rfl ha1, hφ.1, hφ.1.1, (lamB_subset_lamMid Λ bp hφ).1, hφ.1,
      absurd rfl ha2]
  have hψdia : ψ ∈ lamDiamond Λ bp := by
    cases c; exacts [absurd rfl hc1, hψ.1, hψ.1.1, (lamB_subset_lamMid Λ bp hψ).1, hψ.1,
      absurd rfl hc2]
  have hFromF (hF : φ ∈ lamF Λ bp) : ppImpCons (ppImpImp φ ψ) ∈ bp.T :=
    (diamondRule5_apply (bp := bp) hpq hD hΛS hF.1.1 hψdia.1).resolve_left
      (bp.not_mem_T_of_mem_F hF.2)
  have hToT (hT : ψ ∈ lamT Λ bp) : ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
    rcases diamondRule4_apply (bp := bp) hpq hD hΛS hφdia.1 hT.1.1 with h | h | h
    exacts [absurd h (bp.not_mem_T_of_mem_F hT.2), absurd h (bp.not_mem_T_of_mem_F hφdia.2), h]
  have hMidNotF (hM : φ ∈ lamMid Λ bp) (hF : ψ ∈ lamF Λ bp) :
      ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun himp ↦ by
    rcases diamondRule6_apply hpq hD hΛS hM.1.1 hF.1.1 hM.2.1 himp with h | h
    exacts [bp.not_mem_T_of_mem_F hM.1.2 h, bp.not_mem_T_of_mem_F hF.2 h]
  have hTNotMid (hT : φ ∈ lamT Λ bp) (hM : ψ ∈ lamMid Λ bp) :
      ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun himp ↦ by
    rcases diamondRule7_apply hpq hD hΛS hT.1.1 hM.1.1 hM.2.2 himp with h | h
    exacts [bp.not_mem_T_of_mem_F hM.1.2 h, bp.not_mem_T_of_mem_F hT.2 h]
  let hBN {x y : ppImpLang.Term P} :=
    not_ppImpCons_ppImpImp_mem_T_of_mem_lamB_lamN (bp := bp) hpq hpr hqr hD hΛS (φ := x) (ψ := y)
  cases a <;> cases c <;> first
    | exact absurd rfl ha1 | exact absurd rfl ha2 | exact absurd rfl hc1 | exact absurd rfl hc2
    | exact iff_of_true (by decide) (hFromF hφ) | exact iff_of_true (by decide) (hToT hψ)
    | exact iff_of_true le_rfl (equivDiamond_of_mem_lamN hpq hpr hqr hD hΛS hφ hψ).2.2.1
    | exact iff_of_true le_rfl (equivDiamond_of_mem_lamB hpq hpr hqr hD hΛS hφ hψ).2.2.1
    | exact iff_of_false (by decide) (hMidNotF hφ.1 hψ)
    | exact iff_of_false (by decide) (hMidNotF (lamB_subset_lamMid Λ bp hφ) hψ)
    | exact iff_of_false (by decide) (hBN hψ hφ).2 | exact iff_of_false (by decide) (hBN hφ hψ).1
    | exact iff_of_false (by decide) (hTNotMid hφ hψ.1)
    | exact iff_of_false (by decide) (hTNotMid hφ (lamB_subset_lamMid Λ bp hψ))
    | exact iff_of_false (by decide) fun himp ↦ by
        have hψdn := (diamondRule1_apply (bp := bp) hD hΛS hψ.1.1).resolve_left
          (bp.not_mem_T_of_mem_F hψ.2)
        rcases diamondRule7_apply hpq hD hΛS hφ.1.1 hψ.1.1 hψdn himp with h | h
        exacts [bp.not_mem_T_of_mem_F hψ.1.2 h, bp.not_mem_T_of_mem_F hφ.2 h]

end DiamondRules

/-! ### 6. Partial Valuation `bpResVal` and Unary/Nullary Homomorphism Lemmas -/

section PartialValuation
variable {P : Type*} {R : SetSetCalculus ppImpLang P}
  {Λ S : Set (ppImpLang.Term P)} {bp : BoundedPartition R S}

/-- Partial `ParadefiniteSix` valuation induced by `bp` on `Λ` (`.ef` outside `Λ`). -/
@[expose] noncomputable def bpResVal (Λ : Set (ppImpLang.Term P)) (bp : BoundedPartition R S)
    (φ : ppImpLang.Term P) : ParadefiniteSix := by
  classical
  exact if φ ∈ lamEt Λ bp then .et else if φ ∈ lamT Λ bp then .t
    else if φ ∈ lamB Λ bp then .b else if φ ∈ lamN Λ bp then .n
    else if φ ∈ lamF Λ bp then .f else .ef

theorem bpResVal_def (Λ : Set (ppImpLang.Term P)) (bp : BoundedPartition R S)
    (φ : ppImpLang.Term P) :
    bpResVal Λ bp φ = @ite _ (φ ∈ lamEt Λ bp) (Classical.propDecidable _) .et
      (@ite _ (φ ∈ lamT Λ bp) (Classical.propDecidable _) .t
        (@ite _ (φ ∈ lamB Λ bp) (Classical.propDecidable _) .b
          (@ite _ (φ ∈ lamN Λ bp) (Classical.propDecidable _) .n
            (@ite _ (φ ∈ lamF Λ bp) (Classical.propDecidable _) .f .ef)))) := rfl

private theorem bpResVal_eq_of_mem_lamOf {p q r : P}
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {a : ParadefiniteSix} {φ : ppImpLang.Term P} (hφ : φ ∈ lamOf Λ bp a) :
    bpResVal Λ bp φ = a := by
  classical
  have hnot : ∀ c : ParadefiniteSix, c ≠ a → φ ∉ lamOf Λ bp c := fun c hca hc ↦
    Set.disjoint_left.mp (pairwise_disjoint_lamOf (bp := bp) hD hΛS hca) hc hφ
  rw [bpResVal_def]; cases a <;> split_ifs with h1 h2 h3 h4 h5 <;> first
    | rfl | exact absurd h1 (hnot .et (by decide)) | exact absurd h2 (hnot .t (by decide))
    | exact absurd h3 (hnot .b (by decide)) | exact absurd h4 (hnot .n (by decide))
    | exact absurd h5 (hnot .f (by decide)) | exact absurd hφ h1 | exact absurd hφ h2
    | exact absurd hφ h3 | exact absurd hφ h4 | exact absurd hφ h5

private theorem bpResVal_eq_ef_of_notMem_et_dia {φ : ppImpLang.Term P}
    (h1 : φ ∉ lamEt Λ bp) (h2 : φ ∉ lamDiamond Λ bp) : bpResVal Λ bp φ = .ef := by
  classical rw [bpResVal_def]
  have hT : φ ∉ lamT Λ bp := fun h ↦ h2 h.1
  have hB : φ ∉ lamB Λ bp := fun h ↦ h2 (lamB_subset_lamMid Λ bp h).1
  have hN : φ ∉ lamN Λ bp := fun h ↦ h2 h.1.1; have hF : φ ∉ lamF Λ bp := fun h ↦ h2 h.1
  simp only [h1, hT, hB, hN, hF, ite_false]

theorem bpResVal_eq_iff {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) (a : ParadefiniteSix) :
    bpResVal Λ bp φ = a ↔ φ ∈ lamOf Λ bp a := by
  refine ⟨fun h ↦ ?_, fun h ↦ bpResVal_eq_of_mem_lamOf hD hΛS h⟩
  obtain ⟨c, hc⟩ := exists_mem_lamOf (bp := bp) hΛS hφ
  rwa [← (bpResVal_eq_of_mem_lamOf hD hΛS hc).symm.trans h]

theorem bpResVal_eq_of_notMem {φ : ppImpLang.Term P} (hφ : φ ∉ Λ) : bpResVal Λ bp φ = .ef :=
  bpResVal_eq_ef_of_notMem_et_dia (fun h ↦ hφ h.1) (fun h ↦ hφ h.1)

theorem bpResVal_eq_ef_iff {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) :
    bpResVal Λ bp φ = .ef ↔ φ ∈ lamEf Λ bp := bpResVal_eq_iff hD hΛS hφ .ef

theorem bpResVal_eq_et_iff {φ : ppImpLang.Term P} : bpResVal Λ bp φ = .et ↔ φ ∈ lamEt Λ bp := by
  classical rw [bpResVal_def]; split_ifs <;> simp_all

theorem bpResVal_eq_t_iff {φ : ppImpLang.Term P} : bpResVal Λ bp φ = .t ↔ φ ∈ lamT Λ bp := by
  classical rw [bpResVal_def]; split_ifs with h1 h2
  · exact iff_of_false (by decide) fun h ↦ bp.hdisj _ ⟨h1.2.2, h.1.2⟩
  · exact iff_of_true rfl h2
  all_goals exact iff_of_false (by decide) h2

theorem bpResVal_eq_b_iff {φ : ppImpLang.Term P} : bpResVal Λ bp φ = .b ↔ φ ∈ lamB Λ bp := by
  classical rw [bpResVal_def]; split_ifs with h1 h2 h3
  · exact iff_of_false (by decide) fun h ↦ bp.hdisj _ ⟨h1.2.2, (lamB_subset_lamMid Λ bp h).1.2⟩
  · exact iff_of_false (by decide) fun h ↦ bp.hdisj _ ⟨(lamB_subset_lamMid Λ bp h).2.2, h2.2⟩
  · exact iff_of_true rfl h3
  all_goals exact iff_of_false (by decide) h3

theorem bpResVal_eq_n_iff {φ : ppImpLang.Term P} : bpResVal Λ bp φ = .n ↔ φ ∈ lamN Λ bp := by
  classical rw [bpResVal_def]; split_ifs with h1 h2 h3 h4
  · exact iff_of_false (by decide) fun h ↦ bp.hdisj _ ⟨h1.2.2, h.1.1.2⟩
  · exact iff_of_false (by decide) fun h ↦ bp.hdisj _ ⟨h.1.2.2, h2.2⟩
  · exact iff_of_false (by decide) fun h ↦ h.2 h3
  · exact iff_of_true rfl h4
  all_goals exact iff_of_false (by decide) h4

theorem bpResVal_eq_f_iff {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} :
    bpResVal Λ bp φ = .f ↔ φ ∈ lamF Λ bp := by
  classical refine ⟨fun h ↦ ?_, fun h ↦ bpResVal_eq_of_mem_lamOf hD hΛS (a := .f) h⟩
  rw [bpResVal_def] at h; split_ifs at h with h1 h2 h3 h4 h5; exact h5

theorem bpResVal_mem_diamond_iff {p q r : P} (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} :
    (bpResVal Λ bp φ ≠ .ef ∧ bpResVal Λ bp φ ≠ .et) ↔ φ ∈ lamDiamond Λ bp := by
  constructor
  · rintro ⟨hnef, hnet⟩
    obtain ⟨a, ha⟩ := exists_mem_lamOf (bp := bp) hΛS
      (by_contra fun h ↦ hnef (bpResVal_eq_of_notMem h))
    have hval := bpResVal_eq_of_mem_lamOf hD hΛS ha
    cases a; exacts [absurd hval hnef, ha.1, ha.1.1, (lamB_subset_lamMid Λ bp ha).1, ha.1,
      absurd hval hnet]
  · intro hφ; rw [lamDiamond_eq_union hΛS] at hφ
    rcases hφ with (hF | hT) | hM
    · rw [(bpResVal_eq_f_iff hD hΛS).mpr hF]; decide
    · rw [bpResVal_eq_t_iff.mpr hT]; decide
    · rw [lamMid_eq_union] at hM; rcases hM with hB | hN
      · rw [bpResVal_eq_b_iff.mpr hB]; decide
      · rw [bpResVal_eq_n_iff.mpr hN]; decide

theorem bpResVal_le_iff_of_diamond {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ lamDiamond Λ bp) (hψ : ψ ∈ lamDiamond Λ bp) :
    bpResVal Λ bp φ ≤ bpResVal Λ bp ψ ↔ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hφne := (bpResVal_mem_diamond_iff hD hΛS).mpr hφ
  have hψne := (bpResVal_mem_diamond_iff hD hΛS).mpr hψ
  exact le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS hφne.1 hφne.2 hψne.1 hψne.2
    ((bpResVal_eq_iff hD hΛS hφ.1 _).mp rfl) ((bpResVal_eq_iff hD hΛS hψ.1 _).mp rfl)

private theorem negRule_single {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    {a c : ppImpLang.Term P} (heq : r = ⟨{a}, {c}⟩) {φ : ppImpLang.Term P}
    (haT : a.subst (fun _ ↦ φ) ∈ bp.T) (hcS : c.subst (fun _ ↦ φ) ∈ S) :
    c.subst (fun _ ↦ φ) ∈ bp.T := by
  subst heq; exact bp.rule_single hr (fun _ ↦ φ)
    (fun γ hγ ↦ by rw [Set.mem_singleton_iff] at hγ; subst hγ; exact haT) rfl hcS

private theorem nullRule_single {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    {c : ppImpLang.Term P} (heq : r = ⟨∅, {c}⟩) (φ : ppImpLang.Term P)
    (hcS : c.subst (fun _ ↦ φ) ∈ S) : c.subst (fun _ ↦ φ) ∈ bp.T := by
  subst heq; exact bp.rule_single hr (fun _ ↦ φ) (fun _ hγ ↦ False.elim hγ) rfl hcS

/-- Homomorphism property of `bpResVal` for De Morgan negation (`lem:neg`). -/
theorem bpResVal_realize_neg {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : (resNegCalc p).schemas ⊆ R.schemas) (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hneg : ppImpNeg φ ∈ Λ) :
    bpResVal Λ bp (ppImpNeg φ) = InvolutionLattice.inv (bpResVal Λ bp φ) := by
  classical obtain ⟨a, ha⟩ := exists_mem_lamOf (bp := bp) hΛS hφ
  rw [bpResVal_eq_of_mem_lamOf hD hΛS ha]
  have hNm {x : SetSetRule ppImpLang P} (hx : x ∈ resNegRules p) : x ∈ R.schemas :=
    hN (by rw [resNegCalc_schemas]; exact hx)
  have hc3 (h : ppImpCons φ ∈ bp.T) : ppImpCons (ppImpNeg φ) ∈ bp.T := by
    have ht := negRule_single (bp := bp)
      (hNm (by rw [resNegRules_def]; simp : resNegRule3 p ∈ _)) rfl
      (by simpa using h) (by rw [ppImpCons_subst, ppImpNeg_subst]; exact hΛS.cons_mem hneg)
    rwa [ppImpCons_subst, ppImpNeg_subst] at ht
  have hc4 (h : ppImpCons (ppImpNeg φ) ∈ bp.T) : ppImpCons φ ∈ bp.T := by
    have ht := negRule_single (bp := bp)
      (hNm (by rw [resNegRules_def]; simp : resNegRule4 p ∈ _)) rfl
      (by simpa using h) (by rw [ppImpCons_subst]; exact hΛS.cons_mem hφ)
    rwa [ppImpCons_subst] at ht
  have hud7 (h : ppImpDown φ ∈ bp.T) : ppImpUp (ppImpNeg φ) ∈ bp.T := by
    have ht := negRule_single (bp := bp)
      (hNm (by rw [resNegRules_def]; simp : resNegRule7 p ∈ _)) rfl
      (by simpa using h) (by rw [ppImpUp_subst, ppImpNeg_subst]; exact hΛS.up_mem hneg)
    rwa [ppImpUp_subst, ppImpNeg_subst] at ht
  have hud8 (h : ppImpUp φ ∈ bp.T) : ppImpDown (ppImpNeg φ) ∈ bp.T := by
    have ht := negRule_single (bp := bp)
      (hNm (by rw [resNegRules_def]; simp : resNegRule8 p ∈ _)) rfl
      (by simpa using h) (by rw [ppImpDown_subst, ppImpNeg_subst]; exact hΛS.down_mem hneg)
    rwa [ppImpDown_subst, ppImpNeg_subst] at ht
  cases a
  · rw [ParadefiniteSix.inv_ef]; simp only [lamOf_ef] at ha
    have hr1 : resNegRule1 p ∈ R.schemas := hNm (by rw [resNegRules_def]; simp)
    change (⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpNeg (Term.var p)}⟩ :
      SetSetRule ppImpLang P) ∈ R.schemas at hr1
    have h12 := bp.rule_pair hr1 (fun _ ↦ φ)
      (fun γ hγ ↦ by rw [Set.mem_singleton_iff] at hγ; subst hγ; simpa using ha.2.2) rfl
      (by simpa using hΛS.mem hφ) (by simpa using hΛS.mem hneg)
    exact bpResVal_eq_et_iff.mpr ⟨hneg,
      by simpa using h12.resolve_left (by simpa using bp.not_mem_T_of_mem_F ha.2.1), hc3 ha.2.2⟩
  · rw [ParadefiniteSix.inv_f]; simp only [lamOf_f] at ha
    have hr6 := hNm (by rw [resNegRules_def]; simp : resNegRule6 p ∈ _)
    exact bpResVal_eq_t_iff.mpr ⟨⟨hneg, bp.mem_F_of_not_mem_T (hΛS.cons_mem hneg) fun h ↦
        bp.not_mem_T_of_mem_F ha.1.2 (hc4 h)⟩,
      bp.mem_F_of_not_mem_T (hΛS.down_mem hneg) fun h ↦ by
        have hu := negRule_single (bp := bp) hr6 rfl (by simpa using h)
          (by rw [ppImpUp_subst]; exact hΛS.up_mem hφ)
        rw [ppImpUp_subst] at hu; exact bp.not_mem_T_of_mem_F ha.2 hu⟩
  · rw [ParadefiniteSix.inv_n]; simp only [lamOf_n] at ha
    have hnegM : ppImpNeg φ ∈ lamMid Λ bp := ⟨⟨hneg, bp.mem_F_of_not_mem_T (hΛS.cons_mem hneg)
      fun h ↦ bp.not_mem_T_of_mem_F ha.1.1.2 (hc4 h)⟩, hud7 ha.1.2.2, hud8 ha.1.2.1⟩
    have heq := (ppImpCons_ppImpImp_mem_T_iff_equivDiamond hpq hD hΛS ha.1 hnegM).mp ha.1.2.2
    refine bpResVal_eq_n_iff.mpr ⟨hnegM, fun hB ↦ ha.2 ?_⟩
    have hne : (lamMid Λ bp).Nonempty := ⟨ppImpNeg φ, hnegM⟩
    rw [lamB_def] at hB ⊢; split_ifs at hB ⊢
    exact ⟨ha.1, equivDiamond_trans hpq hpr hqr hD hΛS hB.2 (equivDiamond_symm heq)⟩
  · rw [ParadefiniteSix.inv_b]; simp only [lamOf_b] at ha
    have hM := lamB_subset_lamMid Λ bp ha
    have hnegM : ppImpNeg φ ∈ lamMid Λ bp := ⟨⟨hneg, bp.mem_F_of_not_mem_T (hΛS.cons_mem hneg)
      fun h ↦ bp.not_mem_T_of_mem_F hM.1.2 (hc4 h)⟩, hud7 hM.2.2, hud8 hM.2.1⟩
    have heq := (ppImpCons_ppImpImp_mem_T_iff_equivDiamond hpq hD hΛS hM hnegM).mp hM.2.2
    have hne : (lamMid Λ bp).Nonempty := ⟨φ, hM⟩
    refine bpResVal_eq_b_iff.mpr ?_; rw [lamB_def] at ha ⊢; split_ifs at ha ⊢
    exact ⟨hnegM, equivDiamond_trans hpq hpr hqr hD hΛS ha.2 heq⟩
  · rw [ParadefiniteSix.inv_t]; simp only [lamOf_t] at ha
    have hr5 := hNm (by rw [resNegRules_def]; simp : resNegRule5 p ∈ _)
    exact (bpResVal_eq_f_iff hD hΛS).mpr ⟨⟨hneg, bp.mem_F_of_not_mem_T (hΛS.cons_mem hneg)
        fun h ↦ bp.not_mem_T_of_mem_F ha.1.2 (hc4 h)⟩,
      bp.mem_F_of_not_mem_T (hΛS.up_mem hneg) fun h ↦ by
        have hd := negRule_single (bp := bp) hr5 rfl (by simpa using h)
          (by rw [ppImpDown_subst]; exact hΛS.down_mem hφ)
        rw [ppImpDown_subst] at hd; exact bp.not_mem_T_of_mem_F ha.2 hd⟩
  · rw [ParadefiniteSix.inv_et]; simp only [lamOf_et] at ha
    have hr2 : resNegRule2 p ∈ R.schemas := hNm (by rw [resNegRules_def]; simp)
    change (⟨{ppImpCons (Term.var p), Term.var p, ppImpNeg (Term.var p)}, ∅⟩ :
      SetSetRule ppImpLang P) ∈ R.schemas at hr2
    have hnegF : ppImpNeg φ ∉ bp.T := fun hnegT ↦ bp.rule_empty hr2 (fun _ ↦ φ)
      (fun γ hγ ↦ by rcases hγ with rfl | rfl | rfl <;>
        simpa using (by first | exact ha.2.2 | exact ha.2.1 | exact hnegT)) rfl
    exact (bpResVal_eq_ef_iff hD hΛS hneg).mpr
      ⟨hneg, bp.mem_F_of_not_mem_T (hΛS.mem hneg) hnegF, hc3 ha.2.2⟩

/-- Homomorphism property of `bpResVal` for the consistency connective `∘` (`lem:cons`). -/
theorem bpResVal_realize_cons {p : P} (hC : (resConsCalc p).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hcons : ppImpCons φ ∈ Λ) :
    bpResVal Λ bp (ppImpCons φ) = PerfectParadefiniteAlgebra.cons (bpResVal Λ bp φ) := by
  classical
  have hcc : ppImpCons (ppImpCons φ) ∈ bp.T := by
    have ht := nullRule_single (bp := bp)
      (hC (by rw [resConsCalc_schemas, resConsRules_def]; simp : resConsRule1 p ∈ _)) rfl φ
      (by rw [ppImpCons_subst, ppImpCons_subst]; exact hΛS.cons_mem hcons)
    rwa [ppImpCons_subst, ppImpCons_subst] at ht
  by_cases hcT : ppImpCons φ ∈ bp.T
  · rw [bpResVal_eq_et_iff.mpr ⟨hcons, hcT, hcc⟩]
    by_cases hφT : φ ∈ bp.T
    · rw [bpResVal_eq_et_iff.mpr ⟨hφ, hφT, hcT⟩, ParadefiniteSix.cons_et]
    · rw [bpResVal_eq_ef_of_notMem_et_dia (fun h ↦ hφT h.2.1)
        (fun h ↦ bp.not_mem_T_of_mem_F h.2 hcT), ParadefiniteSix.cons_ef]
  · have hcF : ppImpCons φ ∈ bp.F := bp.mem_F_of_not_mem_T (hΛS.cons_mem hφ) hcT
    rw [bpResVal_eq_ef_of_notMem_et_dia (fun h ↦ hcT h.2.1)
      (fun h ↦ bp.not_mem_T_of_mem_F h.2 hcc), bpResVal_def]
    split_ifs with h1 h2 h3 h4 h5
    · exact absurd h1.2.2 hcT
    · exact ParadefiniteSix.cons_t.symm
    · exact ParadefiniteSix.cons_b.symm
    · exact ParadefiniteSix.cons_n.symm
    · exact ParadefiniteSix.cons_f.symm
    · exfalso; have hM : φ ∈ lamMid Λ bp := ⟨⟨hφ, hcF⟩,
        by_contra fun h ↦ h5 ⟨⟨hφ, hcF⟩, bp.mem_F_of_not_mem_T (hΛS.up_mem hφ) h⟩,
        by_contra fun h ↦ h2 ⟨⟨hφ, hcF⟩, bp.mem_F_of_not_mem_T (hΛS.down_mem hφ) h⟩⟩
      rw [lamMid_eq_union] at hM; rcases hM with h | h <;> first | exact h3 h | exact h4 h

/-- Homomorphism property of `bpResVal` for `⊤` (`lem:topbot`). -/
theorem bpResVal_realize_top
    (hTB : (resTopBotCalc : SetSetCalculus ppImpLang P).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) (htop : (ppImpTop : ppImpLang.Term P) ∈ Λ) :
    bpResVal Λ bp (ppImpTop : ppImpLang.Term P) = .et := by
  have hTBm {x : SetSetRule ppImpLang P} (hx : x ∈ resTopBotRules) : x ∈ R.schemas :=
    hTB (by rw [resTopBotCalc_schemas]; exact hx)
  have h1 : (ppImpTop : ppImpLang.Term P) ∈ bp.T := by
    have ht := nullRule_single (bp := bp)
      (hTBm (by rw [resTopBotRules_def]; simp : resTopBotRule1 ∈ _)) rfl
      ppImpTop (by rw [ppImpTop_subst]; exact hΛS.mem htop)
    rwa [ppImpTop_subst] at ht
  have h2 : ppImpCons (ppImpTop : ppImpLang.Term P) ∈ bp.T := by
    have hc := nullRule_single (bp := bp)
      (hTBm (by rw [resTopBotRules_def]; simp : resTopBotRule2 ∈ _)) rfl
      ppImpTop (by rw [ppImpCons_subst, ppImpTop_subst]; exact hΛS.cons_mem htop)
    rwa [ppImpCons_subst, ppImpTop_subst] at hc
  exact bpResVal_eq_et_iff.mpr ⟨htop, h1, h2⟩

/-- Homomorphism property of `bpResVal` for `⊥` (`lem:topbot`). -/
theorem bpResVal_realize_bot
    (hTB : (resTopBotCalc : SetSetCalculus ppImpLang P).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) (hbot : (ppImpBot : ppImpLang.Term P) ∈ Λ) :
    bpResVal Λ bp (ppImpBot : ppImpLang.Term P) = .ef := by
  have hr3 : (resTopBotRule3 : SetSetRule ppImpLang P) ∈ R.schemas :=
    hTB (by rw [resTopBotCalc_schemas, resTopBotRules_def]; simp)
  change (⟨{ppImpBot}, ∅⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr3
  have h1 : (ppImpBot : ppImpLang.Term P) ∉ bp.T := fun hbT ↦ bp.rule_empty hr3 (fun _ ↦ ppImpBot)
    (fun γ hγ ↦ by rw [Set.mem_singleton_iff] at hγ; subst hγ; rwa [ppImpBot_subst]) rfl
  have h2 : ppImpCons (ppImpBot : ppImpLang.Term P) ∈ bp.T := by
    have hc := nullRule_single (bp := bp)
      (hTB (by rw [resTopBotCalc_schemas, resTopBotRules_def]; simp : resTopBotRule4 ∈ _)) rfl
      ppImpBot (by rw [ppImpCons_subst, ppImpBot_subst]; exact hΛS.cons_mem hbot)
    rwa [ppImpCons_subst, ppImpBot_subst] at hc
  exact bpResVal_eq_ef_of_notMem_et_dia (fun h ↦ h1 h.2.1) (fun h ↦ bp.not_mem_T_of_mem_F h.2 h2)

end PartialValuation
end MatrixLogic
