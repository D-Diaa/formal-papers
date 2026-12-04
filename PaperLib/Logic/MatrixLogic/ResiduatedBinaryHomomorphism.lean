module

public import PaperLib.Logic.MatrixLogic.ResiduatedDiamondValuation

/-!
# Binary Connective Partial Homomorphism Lemmas for Residuated Paradefinite Calculi

Partial homomorphism lemmas showing that the bounded-partition valuation `MatrixLogic.bpResVal`
respects residuated implication (`⇒`), lattice conjunction (`∧`), and lattice disjunction (`∨`) on
any residuated $\Theta$-closed formula set `Λ` whenever the corresponding rule schemas belong to
the calculus. All results use standard Lean axioms.

## Main declarations

- `MatrixLogic.bpResVal_realize_imp`: homomorphism property for `ppImpImp`.
- `MatrixLogic.bpResVal_realize_and`: homomorphism property for `ppImpAnd`.
- `MatrixLogic.bpResVal_realize_or`: homomorphism property for `ppImpOr`.
-/

public section

open FirstOrder FirstOrder.Language Order

namespace MatrixLogic

section BinaryHomomorphism

variable {P : Type*} {R : SetSetCalculus ppImpLang P}
  {Λ S : Set (ppImpLang.Term P)} {bp : BoundedPartition R S}

private noncomputable def subst2 (p : P) (φ ψ : ppImpLang.Term P) : P → ppImpLang.Term P :=
  fun x ↦ by classical exact if x = p then φ else ψ

private theorem subst2_left (p : P) (φ ψ : ppImpLang.Term P) : subst2 p φ ψ p = φ := by
  classical simp [subst2]

private theorem subst2_right {p q : P} (hpq : p ≠ q) (φ ψ : ppImpLang.Term P) :
    subst2 p φ ψ q = ψ := by classical simp [subst2, hpq.symm]

private theorem r_null1 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {c : ppImpLang.Term P} (heq : r = ⟨∅, {c}⟩)
    (hcS : c.subst σ ∈ S) : c.subst σ ∈ bp.T := by
  subst heq; exact bp.rule_single hr σ (fun _ hγ ↦ False.elim hγ) rfl hcS

private theorem r_one1 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {a c : ppImpLang.Term P} (heq : r = ⟨{a}, {c}⟩)
    (haT : a.subst σ ∈ bp.T) (hcS : c.subst σ ∈ S) : c.subst σ ∈ bp.T := by
  subst heq
  exact bp.rule_single hr σ (fun γ hγ ↦ by rw [Set.mem_singleton_iff] at hγ; subst hγ; exact haT)
    rfl hcS

private theorem r_two1 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {a b c : ppImpLang.Term P} (heq : r = ⟨{a, b}, {c}⟩)
    (haT : a.subst σ ∈ bp.T) (hbT : b.subst σ ∈ bp.T) (hcS : c.subst σ ∈ S) :
    c.subst σ ∈ bp.T := by
  subst heq
  exact bp.rule_single hr σ (fun γ hγ ↦ by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ; rcases hγ with rfl | rfl <;> assumption)
    rfl hcS

private theorem r_three1 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {a b d c : ppImpLang.Term P} (heq : r = ⟨{a, b, d}, {c}⟩)
    (haT : a.subst σ ∈ bp.T) (hbT : b.subst σ ∈ bp.T) (hdT : d.subst σ ∈ bp.T)
    (hcS : c.subst σ ∈ S) : c.subst σ ∈ bp.T := by
  subst heq
  exact bp.rule_single hr σ (fun γ hγ ↦ by
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl | rfl <;> assumption) rfl hcS

private theorem r_one2 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {a c₁ c₂ : ppImpLang.Term P} (heq : r = ⟨{a}, {c₁, c₂}⟩)
    (haT : a.subst σ ∈ bp.T) (hc₁S : c₁.subst σ ∈ S) (hc₂S : c₂.subst σ ∈ S) :
    c₁.subst σ ∈ bp.T ∨ c₂.subst σ ∈ bp.T := by
  subst heq
  exact bp.rule_pair hr σ (fun γ hγ ↦ by rw [Set.mem_singleton_iff] at hγ; subst hγ; exact haT)
    rfl hc₁S hc₂S

private theorem r_two2 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {a b c₁ c₂ : ppImpLang.Term P} (heq : r = ⟨{a, b}, {c₁, c₂}⟩)
    (haT : a.subst σ ∈ bp.T) (hbT : b.subst σ ∈ bp.T)
    (hc₁S : c₁.subst σ ∈ S) (hc₂S : c₂.subst σ ∈ S) :
    c₁.subst σ ∈ bp.T ∨ c₂.subst σ ∈ bp.T := by
  subst heq
  exact bp.rule_pair hr σ (fun γ hγ ↦ by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ; rcases hγ with rfl | rfl <;> assumption)
    rfl hc₁S hc₂S

private theorem r_null3 {r : SetSetRule ppImpLang P} (hr : r ∈ R.schemas)
    (σ : P → ppImpLang.Term P) {c₁ c₂ c₃ : ppImpLang.Term P} (heq : r = ⟨∅, {c₁, c₂, c₃}⟩)
    (hc₁S : c₁.subst σ ∈ S) (hc₂S : c₂.subst σ ∈ S) (hc₃S : c₃.subst σ ∈ S) :
    c₁.subst σ ∈ bp.T ∨ c₂.subst σ ∈ bp.T ∨ c₃.subst σ ∈ bp.T := by
  subst heq; exact bp.rule_triple hr σ (fun _ hγ ↦ False.elim hγ) rfl hc₁S hc₂S hc₃S

/-! ### 1. Implication Rule Application Helpers (`R_⇒`) -/

section ImpRules

private theorem impR_mem {p q : P} (hI : (resImpCalc p q).schemas ⊆ R.schemas)
    {x : SetSetRule ppImpLang P} (hx : x ∈ resImpRules p q) : x ∈ R.schemas :=
  hI (by rw [resImpCalc_schemas]; exact hx)

private theorem impRule1_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (h1 : ppImpCons ψ ∈ bp.T) :
    ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule1 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

private theorem impRule2_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (himp : ppImpImp φ ψ ∈ Λ) (h1 : ψ ∈ bp.T) :
    ppImpImp φ ψ ∈ bp.T := by
  have hr : resImpRule2 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.mem himp)

private theorem impRule3_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (h1 : φ ∈ bp.T) (h2 : ppImpImp φ ψ ∈ bp.T) :
    ψ ∈ bp.T := by
  have hr : resImpRule3 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_right hpq] using hΛS.mem hψ)

private theorem impRule4_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : φ ∈ bp.T) (h3 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons ψ ∈ bp.T := by
  have hr : resImpRule4 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_right hpq] using r_three1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using h2)
    (by simpa [subst2_left, subst2_right hpq] using h3)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)

private theorem impRule5_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : φ ∈ bp.T) (h3 : ppImpDown (ppImpImp φ ψ) ∈ bp.T) :
    ppImpDown ψ ∈ bp.T := by
  have hr : resImpRule5 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_right hpq] using r_three1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using h2)
    (by simpa [subst2_left, subst2_right hpq] using h3)
    (by simpa [subst2_right hpq] using hΛS.down_mem hψ)

private theorem impRule6_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : φ ∈ bp.T) (h3 : ppImpUp (ppImpImp φ ψ) ∈ bp.T) :
    ppImpUp ψ ∈ bp.T := by
  have hr : resImpRule6 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_right hpq] using r_three1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using h2)
    (by simpa [subst2_left, subst2_right hpq] using h3)
    (by simpa [subst2_right hpq] using hΛS.up_mem hψ)

private theorem impRule7_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (himp : ppImpImp φ ψ ∈ Λ) (h1 : ppImpUp ψ ∈ bp.T) :
    ppImpUp (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule7 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.up_mem himp)

private theorem impRule8_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (himp : ppImpImp φ ψ ∈ Λ) (h1 : ppImpDown ψ ∈ bp.T) :
    ppImpDown (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule8 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.down_mem himp)

private theorem impRule9_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) :
    ppImpCons (ppImpImp ψ (ppImpImp φ ψ)) ∈ bp.T := by
  have hr : resImpRule9 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hψ himp)

private theorem impRule10_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (h1 : ppImpCons φ ∈ bp.T) :
    φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule10 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using hΛS.mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

private theorem impRule11_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) (h1 : ppImpCons φ ∈ bp.T) :
    φ ∈ bp.T ∨ ppImpImp φ ψ ∈ bp.T := by
  have hr : resImpRule11 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using hΛS.mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.mem himp)

private theorem impRule12_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons ψ ∈ bp.T) (h2 : ppImpImp φ ψ ∈ bp.T) :
    ψ ∈ bp.T ∨ ppImpCons φ ∈ bp.T := by
  have hr : resImpRule12 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_right hpq] using hΛS.mem hψ) (by simpa [subst2_left] using hΛS.cons_mem hφ)

private theorem impRule13_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ)
    (h1 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) : ppImpCons ψ ∈ bp.T ∨ ppImpImp φ ψ ∈ bp.T := by
  have hr : resImpRule13 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.mem himp)

private theorem impRule14_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) :
    ppImpDown φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T ∨
      ppImpCons (ppImpImp (ppImpImp φ ψ) ψ) ∈ bp.T := by
  have hr : resImpRule14 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null3 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using hΛS.down_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem himp hψ)

private theorem impRule15_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpUp φ ∈ bp.T) (h2 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpUp ψ ∈ bp.T := by
  have hr : resImpRule15 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_right hpq] using hΛS.up_mem hψ)

private theorem impRule16_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) (h1 : ppImpDown φ ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpUp (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule16 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.up_mem himp)

private theorem impRule17_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) :
    ppImpCons φ ∈ bp.T ∨ ppImpDown (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resImpRule17 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  have hconc : (resImpRule17 p q).conclusions =
      {ppImpCons (Term.var p), ppImpDown (ppImpImp (Term.var p) (Term.var q))} := rfl
  simpa [subst2_left, subst2_right hpq] using bp.rule_pair hr (subst2 p φ ψ)
    (fun _ hγ ↦ False.elim hγ) hconc (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.down_mem himp)

private theorem impRule18_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpUp φ ∈ bp.T) (h2 : ppImpCons (ppImpImp φ (ppImpImp φ ψ)) ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpUp ψ ∈ bp.T := by
  have hr : resImpRule18 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_right hpq] using hΛS.up_mem hψ)

private theorem impRule19_apply {p q : P} (hpq : p ≠ q)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ)
    (h1 : ppImpUp ψ ∈ bp.T) :
    ppImpCons (ppImpImp φ ψ) ∈ bp.T ∨ ppImpCons (ppImpImp (ppImpImp φ ψ) ψ) ∈ bp.T := by
  have hr : resImpRule19 p q ∈ R.schemas := impR_mem hI (by rw [resImpRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem himp hψ)

end ImpRules

/-! ### 2. Conjunction Rule Application Helpers (`R_∧`) -/

section AndRules

private theorem andR_mem {p q : P} (hA : (resAndCalc p q).schemas ⊆ R.schemas)
    {x : SetSetRule ppImpLang P} (hx : x ∈ resAndRules p q) : x ∈ R.schemas :=
  hA (by rw [resAndCalc_schemas]; exact hx)

private theorem andRule1_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : ppImpCons ψ ∈ bp.T) :
    ppImpCons (ppImpAnd φ ψ) ∈ bp.T := by
  have hr : resAndRule1 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_right hpq] using h2)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hand)

private theorem andRule2_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hand : ppImpAnd φ ψ ∈ Λ) (h1 : φ ∈ bp.T) (h2 : ψ ∈ bp.T) :
    ppImpAnd φ ψ ∈ bp.T := by
  have hr : resAndRule2 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_right hpq] using h2)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.mem hand)

private theorem andRule3_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (h1 : ppImpAnd φ ψ ∈ bp.T) : ψ ∈ bp.T := by
  have hr : resAndRule3 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_right hpq] using hΛS.mem hψ)

private theorem andRule4_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ)
    (h1 : φ ∈ bp.T) (h2 : ppImpCons (ppImpAnd φ ψ) ∈ bp.T) : ppImpCons ψ ∈ bp.T := by
  have hr : resAndRule4 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)

private theorem andRule5_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) : ppImpCons (ppImpImp ψ (ppImpAnd φ ψ)) ∈ bp.T := by
  have hr : resAndRule5 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hψ hand)

private theorem andRule6_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ) :
    ppImpCons (ppImpImp (ppImpAnd φ ψ) ψ) ∈ bp.T := by
  have hr : resAndRule6 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hand hψ)

private theorem andRule7_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (h1 : ppImpAnd φ ψ ∈ bp.T) : φ ∈ bp.T := by
  have hr : resAndRule7 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1) (by simpa [subst2_left] using hΛS.mem hφ)

private theorem andRule8_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ)
    (h1 : ψ ∈ bp.T) (h2 : ppImpCons (ppImpAnd φ ψ) ∈ bp.T) : ppImpCons φ ∈ bp.T := by
  have hr : resAndRule8 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)

private theorem andRule9_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons ψ ∈ bp.T) : ppImpCons (ppImpImp φ (ppImpAnd φ ψ)) ∈ bp.T := by
  have hr : resAndRule9 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hand)

private theorem andRule10_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ) :
    ppImpCons (ppImpImp (ppImpAnd φ ψ) φ) ∈ bp.T := by
  have hr : resAndRule10 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hand hφ)

private theorem andRule11_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) : φ ∈ bp.T ∨ ppImpCons (ppImpAnd φ ψ) ∈ bp.T := by
  have hr : resAndRule11 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using hΛS.mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hand)

private theorem andRule12_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons ψ ∈ bp.T) : ψ ∈ bp.T ∨ ppImpCons (ppImpAnd φ ψ) ∈ bp.T := by
  have hr : resAndRule12 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_right hpq] using hΛS.mem hψ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hand)

private theorem andRule13_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons (ppImpAnd φ ψ) ∈ bp.T) : ppImpCons φ ∈ bp.T ∨ ppImpCons ψ ∈ bp.T := by
  have hr : resAndRule13 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)

private theorem andRule14_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons (ppImpImp φ (ppImpAnd φ ψ)) ∈ bp.T := by
  have hr : resAndRule14 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hand)

private theorem andRule15_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ)
    (h1 : ppImpCons (ppImpImp ψ φ) ∈ bp.T) :
    ppImpCons (ppImpImp ψ (ppImpAnd φ ψ)) ∈ bp.T := by
  have hr : resAndRule15 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hψ hand)

private theorem andRule16_apply {p q : P} (hpq : p ≠ q)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpDown φ ∈ bp.T) (h2 : ppImpUp (ppImpAnd φ ψ) ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resAndRule16 p q ∈ R.schemas := andR_mem hA (by rw [resAndRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

end AndRules

/-! ### 3. Disjunction Rule Application Helpers (`R_∨`) -/

section OrRules

private theorem orR_mem {p q : P} (hO : (resOrCalc p q).schemas ⊆ R.schemas)
    {x : SetSetRule ppImpLang P} (hx : x ∈ resOrRules p q) : x ∈ R.schemas :=
  hO (by rw [resOrCalc_schemas]; exact hx)

private theorem orRule1_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : ppImpCons ψ ∈ bp.T) :
    ppImpCons (ppImpOr φ ψ) ∈ bp.T := by
  have hr : resOrRule1 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_right hpq] using h2)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hor)

private theorem orRule2_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) (h2 : ppImpOr φ ψ ∈ bp.T) : φ ∈ bp.T ∨ ψ ∈ bp.T := by
  have hr : resOrRule2 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.mem hφ) (by simpa [subst2_right hpq] using hΛS.mem hψ)

private theorem orRule3_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hor : ppImpOr φ ψ ∈ Λ) (h1 : ψ ∈ bp.T) : ppImpOr φ ψ ∈ bp.T := by
  have hr : resOrRule3 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.mem hor)

private theorem orRule4_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons (ppImpOr φ ψ) ∈ bp.T) : φ ∈ bp.T ∨ ppImpCons ψ ∈ bp.T := by
  have hr : resOrRule4 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1) (by simpa [subst2_left] using hΛS.mem hφ)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)

private theorem orRule5_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ) :
    ppImpCons (ppImpImp ψ (ppImpOr φ ψ)) ∈ bp.T := by
  have hr : resOrRule5 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hψ hor)

private theorem orRule6_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ppImpCons φ ∈ bp.T) :
    φ ∈ bp.T ∨ ppImpCons (ppImpImp (ppImpOr φ ψ) ψ) ∈ bp.T := by
  have hr : resOrRule6 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using hΛS.mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hor hψ)

private theorem orRule7_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hor : ppImpOr φ ψ ∈ Λ) (h1 : φ ∈ bp.T) : ppImpOr φ ψ ∈ bp.T := by
  have hr : resOrRule7 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left, subst2_right hpq] using hΛS.mem hor)

private theorem orRule8_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons (ppImpOr φ ψ) ∈ bp.T) : ψ ∈ bp.T ∨ ppImpCons φ ∈ bp.T := by
  have hr : resOrRule8 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_right hpq] using hΛS.mem hψ) (by simpa [subst2_left] using hΛS.cons_mem hφ)

private theorem orRule9_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ) :
    ppImpCons (ppImpImp φ (ppImpOr φ ψ)) ∈ bp.T := by
  have hr : resOrRule9 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_null1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hor)

private theorem orRule10_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ppImpCons ψ ∈ bp.T) :
    ψ ∈ bp.T ∨ ppImpCons (ppImpImp (ppImpOr φ ψ) φ) ∈ bp.T := by
  have hr : resOrRule10 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_right hpq] using hΛS.mem hψ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hor hφ)

private theorem orRule11_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : φ ∈ bp.T) (h2 : ppImpCons φ ∈ bp.T) : ppImpCons (ppImpOr φ ψ) ∈ bp.T := by
  have hr : resOrRule11 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left] using h1) (by simpa [subst2_left] using h2)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hor)

private theorem orRule12_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ψ ∈ bp.T) (h2 : ppImpCons ψ ∈ bp.T) : ppImpCons (ppImpOr φ ψ) ∈ bp.T := by
  have hr : resOrRule12 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_right hpq] using h2)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_mem hor)

private theorem orRule13_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpCons (ppImpOr φ ψ) ∈ bp.T) : ppImpCons φ ∈ bp.T ∨ ppImpCons ψ ∈ bp.T := by
  have hr : resOrRule13 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)

private theorem orRule14_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons (ppImpImp (ppImpOr φ ψ) ψ) ∈ bp.T := by
  have hr : resOrRule14 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hor hψ)

private theorem orRule15_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ)
    (h1 : ppImpCons (ppImpImp ψ φ) ∈ bp.T) :
    ppImpCons (ppImpImp (ppImpOr φ ψ) φ) ∈ bp.T := by
  have hr : resOrRule15 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_one1 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_left, subst2_right hpq] using h1)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hor hφ)

private theorem orRule16_apply {p q : P} (hpq : p ≠ q)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ)
    (h1 : ppImpUp ψ ∈ bp.T) (h2 : ppImpDown (ppImpOr φ ψ) ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T := by
  have hr : resOrRule16 p q ∈ R.schemas := orR_mem hO (by rw [resOrRules_def]; simp)
  simpa [subst2_left, subst2_right hpq] using r_two2 (bp := bp) hr (subst2 p φ ψ) rfl
    (by simpa [subst2_right hpq] using h1) (by simpa [subst2_left, subst2_right hpq] using h2)
    (by simpa [subst2_left] using hΛS.cons_mem hφ)
    (by simpa [subst2_left, subst2_right hpq] using hΛS.cons_imp_mem hφ hψ)

end OrRules

/-! ### 4. Main Binary Connective Partial Homomorphism Lemmas -/

private theorem eq_of_diamond_bicon {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {χ ψ : ppImpLang.Term P} (hχ : χ ∈ lamDiamond Λ bp) (hψ : ψ ∈ lamDiamond Λ bp)
    (h1 : ppImpCons (ppImpImp ψ χ) ∈ bp.T) (h2 : ppImpCons (ppImpImp χ ψ) ∈ bp.T) :
    bpResVal Λ bp χ = bpResVal Λ bp ψ :=
  le_antisymm ((bpResVal_le_iff_of_diamond hpq hpr hqr hD hΛS hχ hψ).mpr h2)
    ((bpResVal_le_iff_of_diamond hpq hpr hqr hD hΛS hψ hχ).mpr h1)

private theorem mem_lamDiamond_of_lamOf {a : ParadefiniteSix} (ha1 : a ≠ .ef) (ha2 : a ≠ .et)
    {φ : ppImpLang.Term P} (hφ : φ ∈ lamOf Λ bp a) : φ ∈ lamDiamond Λ bp := by
  cases a
  · exact absurd rfl ha1
  · exact hφ.1
  · exact hφ.1.1
  · exact (lamB_subset_lamMid Λ bp hφ).1
  · exact hφ.1
  · exact absurd rfl ha2

/-- Homomorphism property of `bpResVal` for residuated implication `⇒` (`lem:imp`). -/
theorem bpResVal_realize_imp {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hI : (resImpCalc p q).schemas ⊆ R.schemas)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ ψ : ppImpLang.Term P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (himp : ppImpImp φ ψ ∈ Λ) :
    bpResVal Λ bp (ppImpImp φ ψ) = bpResVal Λ bp φ ⇨ bpResVal Λ bp ψ := by
  classical
  obtain ⟨a, ha⟩ := exists_mem_lamOf (bp := bp) hΛS hφ
  obtain ⟨c, hc⟩ := exists_mem_lamOf (bp := bp) hΛS hψ
  rw [(bpResVal_eq_iff hD hΛS hφ a).mpr ha, (bpResVal_eq_iff hD hΛS hψ c).mpr hc]
  have hEt_sub (h1 : ppImpCons ψ ∈ bp.T) (h2 : ψ ∈ bp.T) :
      bpResVal Λ bp (ppImpImp φ ψ) = .et :=
    bpResVal_eq_et_iff.mpr ⟨himp, impRule2_apply hpq hI hΛS himp h2,
      impRule1_apply hpq hI hΛS hφ hψ h1⟩
  have hEf_left (h1 : ppImpCons φ ∈ bp.T) (h2 : φ ∈ bp.F) :
      bpResVal Λ bp (ppImpImp φ ψ) = .et :=
    bpResVal_eq_et_iff.mpr ⟨himp,
      (impRule11_apply hpq hI hΛS hφ himp h1).resolve_left (bp.not_mem_T_of_mem_F h2),
      (impRule10_apply hpq hI hΛS hφ hψ h1).resolve_left (bp.not_mem_T_of_mem_F h2)⟩
  have hEf_right (hcφ : ppImpCons φ ∈ bp.F) (h1 : ppImpCons ψ ∈ bp.T) (h2 : ψ ∈ bp.F) :
      bpResVal Λ bp (ppImpImp φ ψ) = .ef :=
    (bpResVal_eq_ef_iff hD hΛS himp).mpr ⟨himp,
      bp.mem_F_of_not_mem_T (hΛS.mem himp) fun himpT ↦
        (impRule12_apply hpq hI hΛS hφ hψ h1 himpT).elim
          (bp.not_mem_T_of_mem_F h2) (bp.not_mem_T_of_mem_F hcφ),
      impRule1_apply hpq hI hΛS hφ hψ h1⟩
  have hEt_dia (hφD : φ ∈ lamDiamond Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hle : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
      bpResVal Λ bp (ppImpImp φ ψ) = .et :=
    bpResVal_eq_et_iff.mpr ⟨himp,
      (impRule13_apply hpq hI hΛS hψ himp hle).resolve_left (bp.not_mem_T_of_mem_F hψD.2), hle⟩
  have hEt_mid (hφT : φ ∈ bp.T) (hφc : ppImpCons φ ∈ bp.T) (hψM : ψ ∈ lamMid Λ bp) :
      bpResVal Λ bp (ppImpImp φ ψ) = bpResVal Λ bp ψ := by
    have himpD : ppImpImp φ ψ ∈ lamDiamond Λ bp := ⟨himp, bp.mem_F_of_not_mem_T
      (hΛS.cons_mem himp) fun hcimp ↦ bp.not_mem_T_of_mem_F hψM.1.2
        (impRule4_apply hpq hI hΛS hψ hφc hφT hcimp)⟩
    have himpM : ppImpImp φ ψ ∈ lamMid Λ bp := ⟨himpD,
      impRule7_apply hpq hI hΛS himp hψM.2.1, impRule8_apply hpq hI hΛS himp hψM.2.2⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS himpD hψM.1
      (impRule9_apply hpq hI hΛS hψ himp)
      ((ppImpCons_ppImpImp_mem_T_iff_equivDiamond hpq hD hΛS hψM himpM).mp
        (impRule9_apply hpq hI hΛS hψ himp)).2.2.2
  have hT_dia (hφT : φ ∈ lamT Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hnle : ppImpCons (ppImpImp φ ψ) ∉ bp.T) :
      bpResVal Λ bp (ppImpImp φ ψ) = bpResVal Λ bp ψ := by
    have himpD : ppImpImp φ ψ ∈ lamDiamond Λ bp :=
      ⟨himp, bp.mem_F_of_not_mem_T (hΛS.cons_mem himp) hnle⟩
    rcases impRule14_apply hpq hI hΛS hφ hψ himp with h | h | h
    · exact absurd h (bp.not_mem_T_of_mem_F hφT.2)
    · exact absurd h hnle
    · exact eq_of_diamond_bicon hpq hpr hqr hD hΛS himpD hψD
        (impRule9_apply hpq hI hΛS hψ himp) h
  have hMid_f (hφM : φ ∈ lamMid Λ bp) (hψF : ψ ∈ lamF Λ bp) :
      ppImpImp φ ψ ∈ lamMid Λ bp ∧ ppImpCons (ppImpImp φ (ppImpImp φ ψ)) ∉ bp.T := by
    have hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun hcimp ↦
      (impRule15_apply hpq hI hΛS hφ hψ hφM.2.1 hcimp).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) (bp.not_mem_T_of_mem_F hψF.2)
    have himpD : ppImpImp φ ψ ∈ lamDiamond Λ bp :=
      ⟨himp, bp.mem_F_of_not_mem_T (hΛS.cons_mem himp) hn1⟩
    have hup : ppImpUp (ppImpImp φ ψ) ∈ bp.T :=
      (impRule16_apply hpq hI hΛS hφ himp hφM.2.2).resolve_left
        (bp.not_mem_T_of_mem_F hφM.1.2)
    have hdn : ppImpDown (ppImpImp φ ψ) ∈ bp.T :=
      (impRule17_apply hpq hI hΛS hφ himp).resolve_left (bp.not_mem_T_of_mem_F hφM.1.2)
    have hn2 : ppImpCons (ppImpImp φ (ppImpImp φ ψ)) ∉ bp.T := fun hc2 ↦
      (impRule18_apply hpq hI hΛS hφ hψ hφM.2.1 hc2).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) (bp.not_mem_T_of_mem_F hψF.2)
    exact ⟨⟨himpD, hup, hdn⟩, hn2⟩
  have hMid_inc (hφM : φ ∈ lamMid Λ bp) (hψM : ψ ∈ lamMid Λ bp)
      (hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T) :
      bpResVal Λ bp (ppImpImp φ ψ) = bpResVal Λ bp ψ := by
    have himpD : ppImpImp φ ψ ∈ lamDiamond Λ bp :=
      ⟨himp, bp.mem_F_of_not_mem_T (hΛS.cons_mem himp) hn1⟩
    have hc2 : ppImpCons (ppImpImp (ppImpImp φ ψ) ψ) ∈ bp.T :=
      (impRule19_apply hpq hI hΛS hφ hψ himp hψM.2.1).resolve_left hn1
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS himpD hψM.1
      (impRule9_apply hpq hI hΛS hψ himp) hc2
  by_cases haef : a = .ef
  · subst haef; simp only [lamOf_ef] at ha; rw [ParadefiniteSix.himp_ef]
    exact hEf_left ha.2.2 ha.2.1
  by_cases hcet : c = .et
  · subst hcet; simp only [lamOf_et] at hc
    have het : a ⇨ .et = .et := by cases a <;> rfl
    rw [het]; exact hEt_sub hc.2.2 hc.2.1
  by_cases hcef : c = .ef
  · subst hcef; simp only [lamOf_ef] at hc
    have hefr : a ⇨ .ef = .ef := by cases a <;> first | exact absurd rfl haef | rfl
    rw [hefr]
    by_cases haet : a = .et
    · subst haet; simp only [lamOf_et] at ha
      exact (bpResVal_eq_ef_iff hD hΛS himp).mpr ⟨himp, bp.mem_F_of_not_mem_T (hΛS.mem himp)
        fun himpT ↦ bp.not_mem_T_of_mem_F hc.2.1 (impRule3_apply hpq hI hΛS hψ ha.2.1 himpT),
        impRule1_apply hpq hI hΛS hφ hψ hc.2.2⟩
    · exact hEf_right (mem_lamDiamond_of_lamOf haef haet ha).2 hc.2.2 hc.2.1
  have hcD := mem_lamDiamond_of_lamOf hcef hcet hc
  by_cases haet : a = .et
  · subst haet; simp only [lamOf_et] at ha; rw [ParadefiniteSix.himp_et]
    rcases c with _ | _ | _ | _ | _ | _
    · exact absurd rfl hcef
    · have hc' : ψ ∈ lamF Λ bp := by simpa only [lamOf_f] using hc
      exact (bpResVal_eq_f_iff hD hΛS).mpr ⟨⟨himp, bp.mem_F_of_not_mem_T (hΛS.cons_mem himp)
        fun hcimp ↦ bp.not_mem_T_of_mem_F hc'.1.2
          (impRule4_apply hpq hI hΛS hψ ha.2.2 ha.2.1 hcimp)⟩,
        bp.mem_F_of_not_mem_T (hΛS.up_mem himp) fun huimp ↦
          bp.not_mem_T_of_mem_F hc'.2 (impRule6_apply hpq hI hΛS hψ ha.2.2 ha.2.1 huimp)⟩
    · have hc' : ψ ∈ lamN Λ bp := by simpa only [lamOf_n] using hc
      rw [hEt_mid ha.2.1 ha.2.2 hc'.1, bpResVal_eq_n_iff.mpr hc']
    · have hc' : ψ ∈ lamB Λ bp := by simpa only [lamOf_b] using hc
      rw [hEt_mid ha.2.1 ha.2.2 (lamB_subset_lamMid Λ bp hc'), bpResVal_eq_b_iff.mpr hc']
    · have hc' : ψ ∈ lamT Λ bp := by simpa only [lamOf_t] using hc
      exact bpResVal_eq_t_iff.mpr ⟨⟨himp, bp.mem_F_of_not_mem_T (hΛS.cons_mem himp)
        fun hcimp ↦ bp.not_mem_T_of_mem_F hc'.1.2
          (impRule4_apply hpq hI hΛS hψ ha.2.2 ha.2.1 hcimp)⟩,
        bp.mem_F_of_not_mem_T (hΛS.down_mem himp) fun hdimp ↦
          bp.not_mem_T_of_mem_F hc'.2 (impRule5_apply hpq hI hΛS hψ ha.2.2 ha.2.1 hdimp)⟩
    · exact absurd rfl hcet
  have haD := mem_lamDiamond_of_lamOf haef haet ha
  by_cases hle : a ≤ c
  · have het : a ⇨ c = .et := by
      cases a <;> cases c <;> first | exact absurd rfl haef | exact absurd rfl hcet |
        exact absurd hle (by decide) | rfl
    rw [het]
    exact hEt_dia haD hcD
      ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mp hle)
  have hnle : ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun h ↦
    hle ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mpr h)
  rcases a with _ | _ | _ | _ | _ | _
  · exact absurd rfl haef
  · exact absurd (by cases c <;> first | exact absurd rfl hcef | decide :
      ParadefiniteSix.f ≤ c) hle
  · have ha' : φ ∈ lamN Λ bp := by simpa only [lamOf_n] using ha
    rcases c with _ | _ | _ | _ | _ | _
    · exact absurd rfl hcef
    · have hc' : ψ ∈ lamF Λ bp := by simpa only [lamOf_f] using hc
      rw [ParadefiniteSix.himp_n_f]
      obtain ⟨himpM, hn2⟩ := hMid_f ha'.1 hc'
      refine bpResVal_eq_b_iff.mpr ?_
      rw [lamMid_eq_union] at himpM
      rcases himpM with hB | hN
      · exact hB
      · exact absurd (equivDiamond_of_mem_lamN hpq hpr hqr hD hΛS ha' hN).2.2.1 hn2
    · exact absurd le_rfl hle
    · have hc' : ψ ∈ lamB Λ bp := by simpa only [lamOf_b] using hc
      rw [ParadefiniteSix.himp_n_b, hMid_inc ha'.1 (lamB_subset_lamMid Λ bp hc') hnle,
        bpResVal_eq_b_iff.mpr hc']
    · exact absurd (by decide : ParadefiniteSix.n ≤ .t) hle
    · exact absurd rfl hcet
  · have ha' : φ ∈ lamB Λ bp := by simpa only [lamOf_b] using ha
    rcases c with _ | _ | _ | _ | _ | _
    · exact absurd rfl hcef
    · have hc' : ψ ∈ lamF Λ bp := by simpa only [lamOf_f] using hc
      rw [ParadefiniteSix.himp_b_f]
      obtain ⟨himpM, hn2⟩ := hMid_f (lamB_subset_lamMid Λ bp ha') hc'
      exact bpResVal_eq_n_iff.mpr ⟨himpM, fun hB ↦
        hn2 (equivDiamond_of_mem_lamB hpq hpr hqr hD hΛS ha' hB).2.2.1⟩
    · have hc' : ψ ∈ lamN Λ bp := by simpa only [lamOf_n] using hc
      rw [ParadefiniteSix.himp_b_n, hMid_inc (lamB_subset_lamMid Λ bp ha') hc'.1 hnle,
        bpResVal_eq_n_iff.mpr hc']
    · exact absurd le_rfl hle
    · exact absurd (by decide : ParadefiniteSix.b ≤ .t) hle
    · exact absurd rfl hcet
  · have ha' : φ ∈ lamT Λ bp := by simpa only [lamOf_t] using ha
    have htc : ParadefiniteSix.t ⇨ c = c := by
      cases c <;> first | exact absurd rfl hcef | exact absurd rfl hcet |
        exact absurd (by decide : ParadefiniteSix.t ≤ .t) hle | rfl
    rw [htc, hT_dia ha' hcD hnle]
    exact (bpResVal_eq_iff hD hΛS hψ c).mpr hc
  · exact absurd rfl haet

/-- Homomorphism property of `bpResVal` for conjunction `∧` (`lem:and`). -/
theorem bpResVal_realize_and {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hA : (resAndCalc p q).schemas ⊆ R.schemas)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ ψ : ppImpLang.Term P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hand : ppImpAnd φ ψ ∈ Λ) :
    bpResVal Λ bp (ppImpAnd φ ψ) = bpResVal Λ bp φ ⊓ bpResVal Λ bp ψ := by
  classical
  obtain ⟨a, ha⟩ := exists_mem_lamOf (bp := bp) hΛS hφ
  obtain ⟨c, hc⟩ := exists_mem_lamOf (bp := bp) hΛS hψ
  rw [(bpResVal_eq_iff hD hΛS hφ a).mpr ha, (bpResVal_eq_iff hD hΛS hψ c).mpr hc]
  have hEf_left (hcφ : ppImpCons φ ∈ bp.T) (hφF : φ ∈ bp.F) :
      bpResVal Λ bp (ppImpAnd φ ψ) = .ef :=
    (bpResVal_eq_ef_iff hD hΛS hand).mpr ⟨hand,
      bp.mem_F_of_not_mem_T (hΛS.mem hand) fun handT ↦
        bp.not_mem_T_of_mem_F hφF (andRule7_apply hpq hA hΛS hφ handT),
      (andRule11_apply hpq hA hΛS hφ hand hcφ).resolve_left (bp.not_mem_T_of_mem_F hφF)⟩
  have hEf_right (hcψ : ppImpCons ψ ∈ bp.T) (hψF : ψ ∈ bp.F) :
      bpResVal Λ bp (ppImpAnd φ ψ) = .ef :=
    (bpResVal_eq_ef_iff hD hΛS hand).mpr ⟨hand,
      bp.mem_F_of_not_mem_T (hΛS.mem hand) fun handT ↦
        bp.not_mem_T_of_mem_F hψF (andRule3_apply hpq hA hΛS hψ handT),
      (andRule12_apply hpq hA hΛS hψ hand hcψ).resolve_left (bp.not_mem_T_of_mem_F hψF)⟩
  have hEt_left (hφT : φ ∈ bp.T) (hcφ : ppImpCons φ ∈ bp.T) (hψD : ψ ∈ lamDiamond Λ bp) :
      bpResVal Λ bp (ppImpAnd φ ψ) = bpResVal Λ bp ψ := by
    have handD : ppImpAnd φ ψ ∈ lamDiamond Λ bp := ⟨hand, bp.mem_F_of_not_mem_T (hΛS.cons_mem hand)
      fun hcand ↦ bp.not_mem_T_of_mem_F hψD.2 (andRule4_apply hpq hA hΛS hψ hφT hcand)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS handD hψD
      (andRule5_apply hpq hA hΛS hψ hand hcφ) (andRule6_apply hpq hA hΛS hψ hand)
  have hEt_right (hφD : φ ∈ lamDiamond Λ bp) (hψT : ψ ∈ bp.T) (hcψ : ppImpCons ψ ∈ bp.T) :
      bpResVal Λ bp (ppImpAnd φ ψ) = bpResVal Λ bp φ := by
    have handD : ppImpAnd φ ψ ∈ lamDiamond Λ bp := ⟨hand, bp.mem_F_of_not_mem_T (hΛS.cons_mem hand)
      fun hcand ↦ bp.not_mem_T_of_mem_F hφD.2 (andRule8_apply hpq hA hΛS hφ hψT hcand)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS handD hφD
      (andRule9_apply hpq hA hΛS hφ hand hcψ) (andRule10_apply hpq hA hΛS hφ hand)
  have hDia_le (hφD : φ ∈ lamDiamond Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hle : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
      bpResVal Λ bp (ppImpAnd φ ψ) = bpResVal Λ bp φ := by
    have handD : ppImpAnd φ ψ ∈ lamDiamond Λ bp := ⟨hand, bp.mem_F_of_not_mem_T (hΛS.cons_mem hand)
      fun hcand ↦ (andRule13_apply hpq hA hΛS hφ hψ hcand).elim
        (bp.not_mem_T_of_mem_F hφD.2) (bp.not_mem_T_of_mem_F hψD.2)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS handD hφD
      (andRule14_apply hpq hA hΛS hφ hand hle) (andRule10_apply hpq hA hΛS hφ hand)
  have hDia_ge (hφD : φ ∈ lamDiamond Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hle : ppImpCons (ppImpImp ψ φ) ∈ bp.T) :
      bpResVal Λ bp (ppImpAnd φ ψ) = bpResVal Λ bp ψ := by
    have handD : ppImpAnd φ ψ ∈ lamDiamond Λ bp := ⟨hand, bp.mem_F_of_not_mem_T (hΛS.cons_mem hand)
      fun hcand ↦ (andRule13_apply hpq hA hΛS hφ hψ hcand).elim
        (bp.not_mem_T_of_mem_F hφD.2) (bp.not_mem_T_of_mem_F hψD.2)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS handD hψD
      (andRule15_apply hpq hA hΛS hψ hand hle) (andRule6_apply hpq hA hΛS hψ hand)
  have hMid_inc (hφM : φ ∈ lamMid Λ bp) (hψM : ψ ∈ lamMid Λ bp)
      (hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T) :
      bpResVal Λ bp (ppImpAnd φ ψ) = .f := by
    have handD : ppImpAnd φ ψ ∈ lamDiamond Λ bp := ⟨hand, bp.mem_F_of_not_mem_T (hΛS.cons_mem hand)
      fun hcand ↦ (andRule13_apply hpq hA hΛS hφ hψ hcand).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) (bp.not_mem_T_of_mem_F hψM.1.2)⟩
    exact (bpResVal_eq_f_iff hD hΛS).mpr ⟨handD, bp.mem_F_of_not_mem_T (hΛS.up_mem hand)
      fun huand ↦ (andRule16_apply hpq hA hΛS hφ hψ hφM.2.2 huand).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) hn1⟩
  by_cases haef : a = .ef
  · subst haef; simp only [lamOf_ef] at ha; rw [ParadefiniteSix.inf_ef_left]
    exact hEf_left ha.2.2 ha.2.1
  by_cases hcef : c = .ef
  · subst hcef; simp only [lamOf_ef] at hc; rw [ParadefiniteSix.inf_ef_right]
    exact hEf_right hc.2.2 hc.2.1
  by_cases haet : a = .et
  · subst haet; simp only [lamOf_et] at ha; rw [ParadefiniteSix.inf_et_left]
    by_cases hcet : c = .et
    · subst hcet; simp only [lamOf_et] at hc
      exact bpResVal_eq_et_iff.mpr ⟨hand, andRule2_apply hpq hA hΛS hand ha.2.1 hc.2.1,
        andRule1_apply hpq hA hΛS hand ha.2.2 hc.2.2⟩
    · exact (hEt_left ha.2.1 ha.2.2 (mem_lamDiamond_of_lamOf hcef hcet hc)).trans
        ((bpResVal_eq_iff hD hΛS hψ c).mpr hc)
  have haD := mem_lamDiamond_of_lamOf haef haet ha
  by_cases hcet : c = .et
  · subst hcet; simp only [lamOf_et] at hc; rw [ParadefiniteSix.inf_et_right]
    exact (hEt_right haD hc.2.1 hc.2.2).trans ((bpResVal_eq_iff hD hΛS hφ a).mpr ha)
  have hcD := mem_lamDiamond_of_lamOf hcef hcet hc
  by_cases hle : a ≤ c
  · rw [inf_eq_left.mpr hle]
    exact (hDia_le haD hcD
      ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mp hle)).trans
      ((bpResVal_eq_iff hD hΛS hφ a).mpr ha)
  by_cases hge : c ≤ a
  · rw [inf_eq_right.mpr hge]
    exact (hDia_ge haD hcD
      ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS hcef hcet haef haet hc ha).mp hge)).trans
      ((bpResVal_eq_iff hD hΛS hψ c).mpr hc)
  have hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun h ↦
    hle ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mpr h)
  rcases a with _ | _ | _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ | _ | _ <;> first
    | exact absurd rfl haef | exact absurd rfl haet
    | exact absurd rfl hcef | exact absurd rfl hcet
    | exact absurd (by decide) hle | exact absurd (by decide) hge
    | exact hMid_inc ha.1 (lamB_subset_lamMid Λ bp hc) hn1
    | exact hMid_inc (lamB_subset_lamMid Λ bp ha) hc.1 hn1

/-- Homomorphism property of `bpResVal` for disjunction `∨` (`lem:or`). -/
theorem bpResVal_realize_or {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hO : (resOrCalc p q).schemas ⊆ R.schemas)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed Λ S) {φ ψ : ppImpLang.Term P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hor : ppImpOr φ ψ ∈ Λ) :
    bpResVal Λ bp (ppImpOr φ ψ) = bpResVal Λ bp φ ⊔ bpResVal Λ bp ψ := by
  classical
  obtain ⟨a, ha⟩ := exists_mem_lamOf (bp := bp) hΛS hφ
  obtain ⟨c, hc⟩ := exists_mem_lamOf (bp := bp) hΛS hψ
  rw [(bpResVal_eq_iff hD hΛS hφ a).mpr ha, (bpResVal_eq_iff hD hΛS hψ c).mpr hc]
  have hEt_left (hφT : φ ∈ bp.T) (hcφ : ppImpCons φ ∈ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = .et :=
    bpResVal_eq_et_iff.mpr ⟨hor, orRule7_apply hpq hO hΛS hor hφT,
      orRule11_apply hpq hO hΛS hor hφT hcφ⟩
  have hEt_right (hψT : ψ ∈ bp.T) (hcψ : ppImpCons ψ ∈ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = .et :=
    bpResVal_eq_et_iff.mpr ⟨hor, orRule3_apply hpq hO hΛS hor hψT,
      orRule12_apply hpq hO hΛS hor hψT hcψ⟩
  have hEf_left (hφF : φ ∈ bp.F) (hcφ : ppImpCons φ ∈ bp.T) (hψD : ψ ∈ lamDiamond Λ bp) :
      bpResVal Λ bp (ppImpOr φ ψ) = bpResVal Λ bp ψ := by
    have horD : ppImpOr φ ψ ∈ lamDiamond Λ bp := ⟨hor, bp.mem_F_of_not_mem_T (hΛS.cons_mem hor)
      fun hcor ↦ (orRule4_apply hpq hO hΛS hφ hψ hcor).elim
        (bp.not_mem_T_of_mem_F hφF) (bp.not_mem_T_of_mem_F hψD.2)⟩
    have hc2 : ppImpCons (ppImpImp (ppImpOr φ ψ) ψ) ∈ bp.T :=
      (orRule6_apply hpq hO hΛS hφ hψ hor hcφ).resolve_left (bp.not_mem_T_of_mem_F hφF)
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS horD hψD
      (orRule5_apply hpq hO hΛS hψ hor) hc2
  have hEf_right (hφD : φ ∈ lamDiamond Λ bp) (hψF : ψ ∈ bp.F) (hcψ : ppImpCons ψ ∈ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = bpResVal Λ bp φ := by
    have horD : ppImpOr φ ψ ∈ lamDiamond Λ bp := ⟨hor, bp.mem_F_of_not_mem_T (hΛS.cons_mem hor)
      fun hcor ↦ (orRule8_apply hpq hO hΛS hφ hψ hcor).elim
        (bp.not_mem_T_of_mem_F hψF) (bp.not_mem_T_of_mem_F hφD.2)⟩
    have hc2 : ppImpCons (ppImpImp (ppImpOr φ ψ) φ) ∈ bp.T :=
      (orRule10_apply hpq hO hΛS hφ hψ hor hcψ).resolve_left (bp.not_mem_T_of_mem_F hψF)
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS horD hφD
      (orRule9_apply hpq hO hΛS hφ hor) hc2
  have hDia_le (hφD : φ ∈ lamDiamond Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hle : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = bpResVal Λ bp ψ := by
    have horD : ppImpOr φ ψ ∈ lamDiamond Λ bp := ⟨hor, bp.mem_F_of_not_mem_T (hΛS.cons_mem hor)
      fun hcor ↦ (orRule13_apply hpq hO hΛS hφ hψ hcor).elim
        (bp.not_mem_T_of_mem_F hφD.2) (bp.not_mem_T_of_mem_F hψD.2)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS horD hψD
      (orRule5_apply hpq hO hΛS hψ hor) (orRule14_apply hpq hO hΛS hψ hor hle)
  have hDia_ge (hφD : φ ∈ lamDiamond Λ bp) (hψD : ψ ∈ lamDiamond Λ bp)
      (hle : ppImpCons (ppImpImp ψ φ) ∈ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = bpResVal Λ bp φ := by
    have horD : ppImpOr φ ψ ∈ lamDiamond Λ bp := ⟨hor, bp.mem_F_of_not_mem_T (hΛS.cons_mem hor)
      fun hcor ↦ (orRule13_apply hpq hO hΛS hφ hψ hcor).elim
        (bp.not_mem_T_of_mem_F hφD.2) (bp.not_mem_T_of_mem_F hψD.2)⟩
    exact eq_of_diamond_bicon hpq hpr hqr hD hΛS horD hφD
      (orRule9_apply hpq hO hΛS hφ hor) (orRule15_apply hpq hO hΛS hφ hor hle)
  have hMid_inc (hφM : φ ∈ lamMid Λ bp) (hψM : ψ ∈ lamMid Λ bp)
      (hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T) :
      bpResVal Λ bp (ppImpOr φ ψ) = .t := by
    have horD : ppImpOr φ ψ ∈ lamDiamond Λ bp := ⟨hor, bp.mem_F_of_not_mem_T (hΛS.cons_mem hor)
      fun hcor ↦ (orRule13_apply hpq hO hΛS hφ hψ hcor).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) (bp.not_mem_T_of_mem_F hψM.1.2)⟩
    exact bpResVal_eq_t_iff.mpr ⟨horD, bp.mem_F_of_not_mem_T (hΛS.down_mem hor)
      fun hdor ↦ (orRule16_apply hpq hO hΛS hφ hψ hψM.2.1 hdor).elim
        (bp.not_mem_T_of_mem_F hφM.1.2) hn1⟩
  by_cases haet : a = .et
  · subst haet; simp only [lamOf_et] at ha; rw [ParadefiniteSix.sup_et_left]
    exact hEt_left ha.2.1 ha.2.2
  by_cases hcet : c = .et
  · subst hcet; simp only [lamOf_et] at hc; rw [ParadefiniteSix.sup_et_right]
    exact hEt_right hc.2.1 hc.2.2
  by_cases haef : a = .ef
  · subst haef; simp only [lamOf_ef] at ha; rw [ParadefiniteSix.sup_ef_left]
    by_cases hcef : c = .ef
    · subst hcef; simp only [lamOf_ef] at hc
      exact (bpResVal_eq_ef_iff hD hΛS hor).mpr ⟨hor, bp.mem_F_of_not_mem_T (hΛS.mem hor)
        fun horT ↦ (orRule2_apply hpq hO hΛS hφ hψ ha.2.2 horT).elim
          (bp.not_mem_T_of_mem_F ha.2.1) (bp.not_mem_T_of_mem_F hc.2.1),
        orRule1_apply hpq hO hΛS hor ha.2.2 hc.2.2⟩
    · exact (hEf_left ha.2.1 ha.2.2 (mem_lamDiamond_of_lamOf hcef hcet hc)).trans
        ((bpResVal_eq_iff hD hΛS hψ c).mpr hc)
  have haD := mem_lamDiamond_of_lamOf haef haet ha
  by_cases hcef : c = .ef
  · subst hcef; simp only [lamOf_ef] at hc; rw [ParadefiniteSix.sup_ef_right]
    exact (hEf_right haD hc.2.1 hc.2.2).trans ((bpResVal_eq_iff hD hΛS hφ a).mpr ha)
  have hcD := mem_lamDiamond_of_lamOf hcef hcet hc
  by_cases hle : a ≤ c
  · rw [sup_eq_right.mpr hle]
    exact (hDia_le haD hcD
      ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mp hle)).trans
      ((bpResVal_eq_iff hD hΛS hψ c).mpr hc)
  by_cases hge : c ≤ a
  · rw [sup_eq_left.mpr hge]
    exact (hDia_ge haD hcD
      ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS hcef hcet haef haet hc ha).mp hge)).trans
      ((bpResVal_eq_iff hD hΛS hφ a).mpr ha)
  have hn1 : ppImpCons (ppImpImp φ ψ) ∉ bp.T := fun h ↦
    hle ((le_iff_ppImpCons_ppImpImp_mem_T hpq hpr hqr hD hΛS haef haet hcef hcet ha hc).mpr h)
  rcases a with _ | _ | _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ | _ | _ <;> first
    | exact absurd rfl haef | exact absurd rfl haet
    | exact absurd rfl hcef | exact absurd rfl hcet
    | exact absurd (by decide) hle | exact absurd (by decide) hge
    | exact hMid_inc ha.1 (lamB_subset_lamMid Λ bp hc) hn1
    | exact hMid_inc (lamB_subset_lamMid Λ bp ha) hc.1 hn1

end BinaryHomomorphism

end MatrixLogic
