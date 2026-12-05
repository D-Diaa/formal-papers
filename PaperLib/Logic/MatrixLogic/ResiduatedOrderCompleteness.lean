module

public import PaperLib.Logic.MatrixLogic.ResiduatedBinaryHomomorphism
public import PaperLib.Logic.MatrixLogic.Disjunction

/-!
# Order-Preserving and Prime-Filter Completeness for Residuated Paradefinite Calculi

Completeness, $\Theta$-analyticity, and $\textsc{Set-Fmla}$ companion completeness for the
residuated six-valued paradefinite calculi `MatrixLogic.resUpCalc` ($\mathsf{R}_{\mathsf{up}}$)
and `MatrixLogic.resLeqCalc` ($\mathsf{R}_{\leq}$) over `MatrixLogic.ppImpLang`:

1. **Filter extraction (`specificrules`)**: `MatrixLogic.bpResVal_filter_up` shows that under
   `resDiamondCalc`, `resRuleDAnd`, and `resRuleDLeq`, the partial valuation `bpResVal` separates
   `Λ ∩ bp.T` from `Λ \ bp.T` via a proper principal filter `Set.Ici a` (`a ≠ .ef`). Adding
   `resRuleDNotTopT` yields `MatrixLogic.bpResVal_filter_prime` for a prime filter `D` of
   `ParadefiniteSix`.
2. **Valuation extension & Set-Set completeness/analyticity**: extending `bpResVal` on variables to
   all of `ppImpLang.Term P` preserves values on subterm-closed sets `Λ`, yielding
   `MatrixLogic.bpResVal_realize_eq`, `MatrixLogic.resUpCalc_sem_implies_bounded`,
   `MatrixLogic.resUpCalc_complete_and_analytic`, `MatrixLogic.resLeqCalc_sem_implies_bounded`, and
   `MatrixLogic.resLeqCalc_complete_and_analytic`.
3. **$\textsc{Set-Fmla}$ companion completeness**: `MatrixLogic.resLeqCalc_vars_subset`,
   `MatrixLogic.ppSixResImpPrimeSetFmla_hasDisjProp`, and Shoesmith–Smiley disjunction-lifting
   completeness `MatrixLogic.resLeqCalc_disjLift_eq`.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open FirstOrder FirstOrder.Language Order

namespace MatrixLogic

/-! ### 1. Filter Extraction (`specificrules`) -/

section FilterExtraction

variable {P : Type*} {R : SetSetCalculus ppImpLang P}
  {Λ S : Set (ppImpLang.Term P)} {bp : BoundedPartition R S}

private noncomputable def subst3 (p q : P) (φ ψ χ : ppImpLang.Term P) : P → ppImpLang.Term P :=
  fun x ↦ by classical exact if x = p then φ else if x = q then ψ else χ

private theorem subst3_left (p q : P) (φ ψ χ : ppImpLang.Term P) :
    subst3 p q φ ψ χ p = φ := by classical simp [subst3]

private theorem subst3_mid {p q : P} (hpq : p ≠ q) (φ ψ χ : ppImpLang.Term P) :
    subst3 p q φ ψ χ q = ψ := by classical simp [subst3, hpq.symm]

private theorem subst3_right {p q r : P} (hpr : p ≠ r) (hqr : q ≠ r)
    (φ ψ χ : ppImpLang.Term P) : subst3 p q φ ψ χ r = χ := by
  classical simp [subst3, hpr.symm, hqr.symm]

private noncomputable def subst2 (p : P) (φ ψ : ppImpLang.Term P) : P → ppImpLang.Term P :=
  fun x ↦ by classical exact if x = p then φ else ψ

private theorem subst2_left (p : P) (φ ψ : ppImpLang.Term P) : subst2 p φ ψ p = φ := by
  classical simp [subst2]

private theorem subst2_right {p q : P} (hpq : p ≠ q) (φ ψ : ppImpLang.Term P) :
    subst2 p φ ψ q = ψ := by classical simp [subst2, hpq.symm]

private theorem ruleDAnd_apply {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : resRuleDAnd p q r ∈ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ θ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hθ : θ ∈ Λ)
    (h1 : φ ∈ bp.T) (h2 : ppImpDown φ ∈ bp.T) (h3 : ψ ∈ bp.T) :
    ppImpCons φ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T ∨
      ppImpCons θ ∈ bp.T ∨ θ ∈ bp.T := by
  change (⟨{Term.var p, ppImpDown (Term.var p), Term.var q},
    {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
     ppImpCons (Term.var r), Term.var r}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst3_left, subst3_mid hpq, subst3_right hpr hqr] using bp.rule_quad hr
    (subst3 p q φ ψ θ)
    (fun γ hγ ↦ by
      rcases hγ with rfl | rfl | rfl <;>
        simpa [subst3_left, subst3_mid hpq] using (by first | exact h1 | exact h2 | exact h3))
    rfl (by simpa [subst3_left] using hΛS.cons_mem hφ)
    (by simpa [subst3_left, subst3_mid hpq] using hΛS.cons_imp_mem hφ hψ)
    (by simpa [subst3_right hpr hqr] using hΛS.cons_mem hθ)
    (by simpa [subst3_right hpr hqr] using hΛS.mem hθ)

private theorem ruleDLeq_apply {p q : P} (hpq : p ≠ q)
    (hr : resRuleDLeq p q ∈ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hψ : ψ ∈ Λ)
    (h1 : φ ∈ bp.T) (h2 : ppImpCons (ppImpImp φ ψ) ∈ bp.T) :
    ppImpCons ψ ∈ bp.T ∨ ψ ∈ bp.T := by
  change (⟨{Term.var p, ppImpCons (ppImpImp (Term.var p) (Term.var q))},
    {ppImpCons (Term.var q), Term.var q}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst2_left, subst2_right hpq] using bp.rule_pair hr (subst2 p φ ψ)
    (fun γ hγ ↦ by
      rcases hγ with rfl | rfl <;>
        simpa [subst2_left, subst2_right hpq] using (by first | exact h1 | exact h2))
    rfl (by simpa [subst2_right hpq] using hΛS.cons_mem hψ)
    (by simpa [subst2_right hpq] using hΛS.mem hψ)

private theorem ruleDNotTopT_apply {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : resRuleDNotTopT p q r ∈ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ θ : ppImpLang.Term P} (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) (hθ : θ ∈ Λ)
    (h1 : θ ∈ bp.T) (h2 : ppImpUp ψ ∈ bp.T) :
    ppImpDown θ ∈ bp.T ∨ ppImpCons (ppImpImp φ ψ) ∈ bp.T ∨ φ ∈ bp.T ∨ ψ ∈ bp.T := by
  change (⟨{Term.var r, ppImpUp (Term.var q)},
    {ppImpDown (Term.var r), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
     Term.var p, Term.var q}⟩ : SetSetRule ppImpLang P) ∈ R.schemas at hr
  simpa [subst3_left, subst3_mid hpq, subst3_right hpr hqr] using bp.rule_quad hr
    (subst3 p q φ ψ θ)
    (fun γ hγ ↦ by
      rcases hγ with rfl | rfl <;>
        simpa [subst3_mid hpq, subst3_right hpr hqr] using (by first | exact h1 | exact h2))
    rfl (by simpa [subst3_right hpr hqr] using hΛS.down_mem hθ)
    (by simpa [subst3_left, subst3_mid hpq] using hΛS.cons_imp_mem hφ hψ)
    (by simpa [subst3_left] using hΛS.mem hφ)
    (by simpa [subst3_mid hpq] using hΛS.mem hψ)

private theorem mem_diamond_of_mem_T (hΛS : IsResThetaClosed Λ S)
    {φ : ppImpLang.Term P} (hφΛ : φ ∈ Λ) (hφT : φ ∈ bp.T)
    (hneEt : bpResVal Λ bp φ ≠ .et) : φ ∈ lamDiamond Λ bp := by
  refine ⟨hφΛ, bp.mem_F_of_not_mem_T (hΛS.cons_mem hφΛ) fun hc ↦ ?_⟩
  exact hneEt (bpResVal_eq_et_iff.mpr ⟨hφΛ, hφT, hc⟩)

private theorem ne_ef_of_mem_T {p q r : P}
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ : ppImpLang.Term P} (hφΛ : φ ∈ Λ) (hφT : φ ∈ bp.T) :
    bpResVal Λ bp φ ≠ .ef := fun hef ↦
  bp.not_mem_T_of_mem_F ((bpResVal_eq_ef_iff hD hΛS hφΛ).mp hef).2.1 hφT

private theorem step_II_mem_T {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hDLeq : resRuleDLeq p q ∈ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ : ppImpLang.Term P} (hφΛ : φ ∈ Λ) (hψΛ : ψ ∈ Λ)
    (hφT : φ ∈ bp.T) (hle : bpResVal Λ bp φ ≤ bpResVal Λ bp ψ) : ψ ∈ bp.T := by
  by_cases hφEt : bpResVal Λ bp φ = .et
  · have hψEt : bpResVal Λ bp ψ = .et := by
      rw [hφEt, ← ParadefiniteSix.top_eq, top_le_iff, ParadefiniteSix.top_eq] at hle
      exact hle
    exact (bpResVal_eq_et_iff.mp hψEt).2.1
  · by_cases hψEt : bpResVal Λ bp ψ = .et
    · exact (bpResVal_eq_et_iff.mp hψEt).2.1
    · have hφD := mem_diamond_of_mem_T hΛS hφΛ hφT hφEt
      have hψneEf : bpResVal Λ bp ψ ≠ .ef := fun hef ↦ by
        rw [hef, ← ParadefiniteSix.bot_eq, le_bot_iff, ParadefiniteSix.bot_eq] at hle
        exact ne_ef_of_mem_T hD hΛS hφΛ hφT hle
      have hψD : ψ ∈ lamDiamond Λ bp :=
        (bpResVal_mem_diamond_iff (bp := bp) hD hΛS).mp ⟨hψneEf, hψEt⟩
      have hcimp : ppImpCons (ppImpImp φ ψ) ∈ bp.T :=
        (bpResVal_le_iff_of_diamond hpq hpr hqr hD hΛS hφD hψD).mp hle
      rcases ruleDLeq_apply hpq hDLeq hΛS hψΛ hφT hcimp with hc | hψT
      · exact False.elim (bp.not_mem_T_of_mem_F hψD.2 hc)
      · exact hψT

private theorem pair_f_of_both_neither {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hDAnd : resRuleDAnd p q r ∈ R.schemas) (hΛS : IsResThetaClosed Λ S)
    {φ ψ θ : ppImpLang.Term P} (hφΛ : φ ∈ Λ) (hψΛ : ψ ∈ Λ) (hθΛ : θ ∈ Λ)
    (hφT : φ ∈ bp.T) (hψT : ψ ∈ bp.T)
    (hφv : bpResVal Λ bp φ = .b) (hψv : bpResVal Λ bp ψ = .n)
    (hθv : bpResVal Λ bp θ = .f) : θ ∈ bp.T := by
  have hφB := bpResVal_eq_b_iff.mp hφv
  have hψN := bpResVal_eq_n_iff.mp hψv
  have hφM := lamB_subset_lamMid Λ bp hφB
  have hθF := (bpResVal_eq_f_iff hD hΛS).mp hθv
  have hnimp := (not_ppImpCons_ppImpImp_mem_T_of_mem_lamB_lamN
    hpq hpr hqr hD hΛS hφB hψN).1
  rcases ruleDAnd_apply hpq hpr hqr hDAnd hΛS hφΛ hψΛ hθΛ hφT hφM.2.2 hψT with
    hcφ | hcimp | hcθ | hθT
  · exact False.elim (bp.not_mem_T_of_mem_F hφM.1.2 hcφ)
  · exact False.elim (hnimp hcimp)
  · exact False.elim (bp.not_mem_T_of_mem_F hθF.1.2 hcθ)
  · exact hθT

/-- Filter extraction for `resUpCalc` (`specificrules`, part 1): if `R` contains `resDiamondCalc`,
`resRuleDAnd`, and `resRuleDLeq`, and `(Λ, S)` is residuated `Θ`-closed, then
`(bpResVal Λ bp) '' (Λ ∩ bp.T)` is the trace on `(bpResVal Λ bp) '' Λ` of a proper principal
filter `Set.Ici a` with `a ≠ .ef`. -/
theorem bpResVal_filter_up {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hDAnd : resRuleDAnd p q r ∈ R.schemas) (hDLeq : resRuleDLeq p q ∈ R.schemas)
    (hΛS : IsResThetaClosed Λ S) :
    ∃ a : ParadefiniteSix, a ≠ .ef ∧
      (bpResVal Λ bp) '' (Λ ∩ bp.T) = Set.Ici a ∩ (bpResVal Λ bp) '' Λ := by
  classical
  let hasVal : ParadefiniteSix → Prop := fun x ↦ ∃ φ ∈ Λ ∩ bp.T, bpResVal Λ bp φ = x
  let a : ParadefiniteSix :=
    if hasVal .f ∨ (hasVal .b ∧ hasVal .n) then .f
    else if hasVal .b then .b
    else if hasVal .n then .n
    else if hasVal .t then .t
    else .et
  have ha_ne : a ≠ .ef := by
    dsimp only [a]; split_ifs <;> decide
  refine ⟨a, ha_ne, ?_⟩
  ext x
  constructor
  · rintro ⟨φ, ⟨hφΛ, hφT⟩, rfl⟩
    refine ⟨?_, ⟨φ, hφΛ, rfl⟩⟩
    change a ≤ bpResVal Λ bp φ
    have hne_ef := ne_ef_of_mem_T hD hΛS hφΛ hφT
    dsimp only [a]
    split_ifs with h1 h2 h3 h4
    · cases h : bpResVal Λ bp φ <;> first | exact absurd h hne_ef | decide
    · push Not at h1
      have hnb : ¬ hasVal .n := fun hn ↦ h1.2 h2 hn
      cases h : bpResVal Λ bp φ <;> first
        | exact absurd h hne_ef
        | exact False.elim (h1.1 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (hnb ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | decide
    · push Not at h1
      cases h : bpResVal Λ bp φ <;> first
        | exact absurd h hne_ef
        | exact False.elim (h1.1 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h2 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | decide
    · push Not at h1
      cases h : bpResVal Λ bp φ <;> first
        | exact absurd h hne_ef
        | exact False.elim (h1.1 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h3 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h2 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | decide
    · push Not at h1
      cases h : bpResVal Λ bp φ <;> first
        | exact absurd h hne_ef
        | exact False.elim (h1.1 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h3 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h2 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | exact False.elim (h4 ⟨φ, ⟨hφΛ, hφT⟩, h⟩)
        | decide
  · rintro ⟨hxIci, θ, hθΛ, rfl⟩
    change a ≤ bpResVal Λ bp θ at hxIci
    have hθT : θ ∈ bp.T := by
      dsimp only [a] at hxIci
      split_ifs at hxIci with h1 h2 h3 h4
      · rcases h1 with ⟨φ, ⟨hφΛ, hφT⟩, hφv⟩ | ⟨⟨φ₁, ⟨h₁Λ, h₁T⟩, h₁v⟩, ⟨φ₂, ⟨h₂Λ, h₂T⟩, h₂v⟩⟩
        · exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS hφΛ hθΛ hφT (hφv ▸ hxIci)
        · cases hθv : bpResVal Λ bp θ
          · rw [hθv] at hxIci; exact absurd hxIci (by decide)
          · exact pair_f_of_both_neither hpq hpr hqr hD hDAnd hΛS h₁Λ h₂Λ hθΛ h₁T h₂T h₁v h₂v hθv
          · exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS h₂Λ hθΛ h₂T
              (by rw [h₂v, hθv])
          · exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS h₁Λ hθΛ h₁T
              (by rw [h₁v, hθv])
          · exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS h₁Λ hθΛ h₁T
              (by rw [h₁v, hθv]; decide)
          · exact (bpResVal_eq_et_iff.mp hθv).2.1
      · obtain ⟨φ, ⟨hφΛ, hφT⟩, hφv⟩ := h2
        exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS hφΛ hθΛ hφT (hφv ▸ hxIci)
      · obtain ⟨φ, ⟨hφΛ, hφT⟩, hφv⟩ := h3
        exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS hφΛ hθΛ hφT (hφv ▸ hxIci)
      · obtain ⟨φ, ⟨hφΛ, hφT⟩, hφv⟩ := h4
        exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS hφΛ hθΛ hφT (hφv ▸ hxIci)
      · have hθEt : bpResVal Λ bp θ = .et := by
          rw [← ParadefiniteSix.top_eq, top_le_iff, ParadefiniteSix.top_eq] at hxIci
          exact hxIci
        exact (bpResVal_eq_et_iff.mp hθEt).2.1
    exact ⟨θ, ⟨hθΛ, hθT⟩, rfl⟩

/-- Filter extraction for `resLeqCalc` (`specificrules`, part 2): if `R` also contains
`resRuleDNotTopT p q r`, then `(bpResVal Λ bp) '' (Λ ∩ bp.T)` is the trace on
`(bpResVal Λ bp) '' Λ` of a prime filter `D` of `ParadefiniteSix`. -/
theorem bpResVal_filter_prime {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hD : (resDiamondCalc p q r).schemas ⊆ R.schemas)
    (hDAnd : resRuleDAnd p q r ∈ R.schemas) (hDLeq : resRuleDLeq p q ∈ R.schemas)
    (hDNotTopT : resRuleDNotTopT p q r ∈ R.schemas)
    (hΛS : IsResThetaClosed Λ S) :
    ∃ D : Set ParadefiniteSix, Order.IsPrimeFilter D ∧
      (bpResVal Λ bp) '' (Λ ∩ bp.T) = D ∩ (bpResVal Λ bp) '' Λ := by
  classical
  obtain ⟨a, ha_ne, ha_eq⟩ := bpResVal_filter_up (bp := bp) hpq hpr hqr hD hDAnd hDLeq hΛS
  rcases a with _ | _ | _ | _ | _ | _
  · exact absurd rfl ha_ne
  · exact ⟨Set.Ici .f, (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))),
      ha_eq⟩
  · exact ⟨Set.Ici .n, (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      ha_eq⟩
  · exact ⟨Set.Ici .b, (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inl rfl)), ha_eq⟩
  · by_cases hB : ∃ φ ∈ Λ, bpResVal Λ bp φ = .b
    · by_cases hN : ∃ ψ ∈ Λ, bpResVal Λ bp ψ = .n
      · obtain ⟨φ, hφΛ, hφv⟩ := hB
        obtain ⟨ψ, hψΛ, hψv⟩ := hN
        by_cases hT : ∃ θ ∈ Λ, bpResVal Λ bp θ = .t
        · obtain ⟨θ, hθΛ, hθv⟩ := hT
          exfalso
          have hφB := bpResVal_eq_b_iff.mp hφv
          have hψN := bpResVal_eq_n_iff.mp hψv
          have hθT_lam := bpResVal_eq_t_iff.mp hθv
          have hθmem : bpResVal Λ bp θ ∈ Set.Ici ParadefiniteSix.t ∩ (bpResVal Λ bp) '' Λ :=
            ⟨Set.mem_Ici.mpr hθv.ge, ⟨θ, hθΛ, rfl⟩⟩
          rw [← ha_eq] at hθmem
          rcases hθmem with ⟨θ', ⟨hθ'Λ, hθ'T⟩, hθ'eq⟩
          have hθT : θ ∈ bp.T := by
            by_cases hθ'Et : bpResVal Λ bp θ' = .et
            · rw [hθ'Et, hθv] at hθ'eq; exact absurd hθ'eq (by decide)
            · exact step_II_mem_T hpq hpr hqr hD hDLeq hΛS hθ'Λ hθΛ hθ'T hθ'eq.le
          have hφnT : φ ∉ bp.T := fun hφT ↦ by
            have hmem : bpResVal Λ bp φ ∈ (bpResVal Λ bp) '' (Λ ∩ bp.T) :=
              ⟨φ, ⟨hφΛ, hφT⟩, rfl⟩
            rw [ha_eq, Set.mem_inter_iff, Set.mem_Ici, hφv] at hmem
            exact absurd hmem.1 (by decide)
          have hψnT : ψ ∉ bp.T := fun hψT ↦ by
            have hmem : bpResVal Λ bp ψ ∈ (bpResVal Λ bp) '' (Λ ∩ bp.T) :=
              ⟨ψ, ⟨hψΛ, hψT⟩, rfl⟩
            rw [ha_eq, Set.mem_inter_iff, Set.mem_Ici, hψv] at hmem
            exact absurd hmem.1 (by decide)
          have hnimp := (not_ppImpCons_ppImpImp_mem_T_of_mem_lamB_lamN
            hpq hpr hqr hD hΛS hφB hψN).1
          rcases ruleDNotTopT_apply hpq hpr hqr hDNotTopT hΛS hφΛ hψΛ hθΛ hθT hψN.1.2.1 with
            hdnθ | hcimp | hφT | hψT
          · exact bp.not_mem_T_of_mem_F hθT_lam.2 hdnθ
          · exact hnimp hcimp
          · exact hφnT hφT
          · exact hψnT hψT
        · refine ⟨Set.Ici .et,
            (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inl rfl), ?_⟩
          rw [ha_eq]
          ext y
          refine ⟨?_, fun ⟨hy, h⟩ ↦ ⟨le_trans (by decide : ParadefiniteSix.t ≤ .et) hy, h⟩⟩
          rintro ⟨hy, θ, hθΛ, rfl⟩
          refine ⟨?_, ⟨θ, hθΛ, rfl⟩⟩
          cases h : bpResVal Λ bp θ <;> first
            | (rw [h] at hy; exact absurd hy (by decide))
            | exact False.elim (hT ⟨θ, hθΛ, h⟩)
            | decide
      · refine ⟨Set.Ici .n,
          (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        rw [ha_eq]
        ext y
        refine ⟨fun ⟨hy, h⟩ ↦ ⟨le_trans (by decide : ParadefiniteSix.n ≤ .t) hy, h⟩, ?_⟩
        rintro ⟨hy, ψ, hψΛ, rfl⟩
        refine ⟨?_, ⟨ψ, hψΛ, rfl⟩⟩
        cases h : bpResVal Λ bp ψ <;> first
          | (rw [h] at hy; exact absurd hy (by decide))
          | exact False.elim (hN ⟨ψ, hψΛ, h⟩)
          | decide
    · refine ⟨Set.Ici .b,
        (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inl rfl)), ?_⟩
      rw [ha_eq]
      ext y
      refine ⟨fun ⟨hy, h⟩ ↦ ⟨le_trans (by decide : ParadefiniteSix.b ≤ .t) hy, h⟩, ?_⟩
      rintro ⟨hy, φ, hφΛ, rfl⟩
      refine ⟨?_, ⟨φ, hφΛ, rfl⟩⟩
      cases h : bpResVal Λ bp φ <;> first
        | (rw [h] at hy; exact absurd hy (by decide))
        | exact False.elim (hB ⟨φ, hφΛ, h⟩)
        | decide
  · exact ⟨Set.Ici .et, (ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inl rfl), ha_eq⟩

end FilterExtraction

/-! ### 2. Valuation Extension and Set-Set Completeness / Analyticity -/

section CompletenessAndAnalyticity

variable {P : Type*}

private theorem subterm_arg {L : Language} {Q : Type*} {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term Q} {Λ : Set (L.Term Q)} (h : Term.func f ts ∈ Term.setSubtermClosure Λ)
    (i : Fin n) : ts i ∈ Term.setSubtermClosure Λ :=
  Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) h

private theorem func0_bot_eq (ts : Fin 0 → ppImpLang.Term P) :
    Term.func (L := ppImpLang) (l := 0) BLNullOp.bot ts = ppImpBot :=
  congrArg (Term.func (L := ppImpLang) (l := 0) BLNullOp.bot) (Matrix.empty_eq _)

private theorem func0_top_eq (ts : Fin 0 → ppImpLang.Term P) :
    Term.func (L := ppImpLang) (l := 0) BLNullOp.top ts = ppImpTop :=
  congrArg (Term.func (L := ppImpLang) (l := 0) BLNullOp.top) (Matrix.empty_eq _)

private theorem func1_eq (f : ppImpLang.Functions 1) (ts : Fin 1 → ppImpLang.Term P) :
    Term.func (L := ppImpLang) (l := 1) f ts = Term.func (L := ppImpLang) (l := 1) f ![ts 0] :=
  congrArg (Term.func (L := ppImpLang) (l := 1) f) (funext fun i ↦ by fin_cases i; rfl)

private theorem func2_eq (f : ppImpLang.Functions 2) (ts : Fin 2 → ppImpLang.Term P) :
    Term.func (L := ppImpLang) (l := 2) f ts =
      Term.func (L := ppImpLang) (l := 2) f ![ts 0, ts 1] :=
  congrArg (Term.func (L := ppImpLang) (l := 2) f) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem mem_resUpCalc_diamond {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resDiamondRules p q r) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))

private theorem mem_resUpCalc_imp {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resImpRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))

private theorem mem_resUpCalc_neg {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resNegRules p) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))

private theorem mem_resUpCalc_cons {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resConsRules p) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

private theorem mem_resUpCalc_and {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resAndRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inl (Or.inr h)))

private theorem mem_resUpCalc_or {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resOrRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inl (Or.inr h))

private theorem mem_resUpCalc_topBot {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ (resTopBotRules : Set (SetSetRule ppImpLang P))) :
    rl ∈ (resUpCalc p q r).schemas :=
  (resUpCalc_schemas p q r) ▸ Or.inl (Or.inr h)

/-- Valuation extension lemma: for any calculus `R` containing `resUpCalc p q r` (`p, q, r`
pairwise distinct) and any bounded partition `bp` of `R` on `S` with `(Λ, S)` residuated
`Θ`-closed where `Λ = Term.setSubtermClosure U`, extending `bpResVal Λ bp` on variables to all
formulas yields a `ParadefiniteSix`-valuation agreeing with `bpResVal Λ bp` on `Λ`. -/
theorem bpResVal_realize_eq {R : SetSetCalculus ppImpLang P} {S U : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hUp : (resUpCalc p q r).schemas ⊆ R.schemas)
    (hΛS : IsResThetaClosed (Term.setSubtermClosure U) S) :
    let Λ := Term.setSubtermClosure U
    let v : P → ParadefiniteSix := fun x ↦
      by classical exact if Term.var x ∈ Λ then bpResVal Λ bp (Term.var x) else .ef
    ∀ φ ∈ Λ, φ.realize v = bpResVal Λ bp φ := by
  classical
  intro Λ v φ hφ
  have hD : (resDiamondCalc p q r).schemas ⊆ R.schemas :=
    fun _ h ↦ hUp (mem_resUpCalc_diamond h)
  have hI : (resImpCalc p q).schemas ⊆ R.schemas := fun _ h ↦ hUp (mem_resUpCalc_imp h)
  have hN : (resNegCalc p).schemas ⊆ R.schemas := fun _ h ↦ hUp (mem_resUpCalc_neg h)
  have hC : (resConsCalc p).schemas ⊆ R.schemas := fun _ h ↦ hUp (mem_resUpCalc_cons h)
  have hA : (resAndCalc p q).schemas ⊆ R.schemas := fun _ h ↦ hUp (mem_resUpCalc_and h)
  have hO : (resOrCalc p q).schemas ⊆ R.schemas := fun _ h ↦ hUp (mem_resUpCalc_or h)
  have hTB : (resTopBotCalc : SetSetCalculus ppImpLang P).schemas ⊆ R.schemas :=
    fun _ h ↦ hUp (mem_resUpCalc_topBot h)
  induction φ with
  | var x =>
    simp only [Term.realize_var, v, hφ, ↓reduceIte]
  | func f ts ih =>
    rename_i n
    match n, f with
    | 0, BLNullOp.bot =>
      rw [func0_bot_eq ts] at hφ ⊢
      rw [realize_ppImpBot, bpResVal_realize_bot hTB hΛS hφ, ParadefiniteSix.bot_eq]
    | 0, BLNullOp.top =>
      rw [func0_top_eq ts] at hφ ⊢
      rw [realize_ppImpTop, bpResVal_realize_top hTB hΛS hφ, ParadefiniteSix.top_eq]
    | 1, PPUnaryOp.neg =>
      have h0 := subterm_arg hφ 0
      rw [func1_eq PPUnaryOp.neg ts] at hφ ⊢
      rw [← ppImpNeg_def, realize_ppImpNeg, ih 0 h0,
        bpResVal_realize_neg hpq hpr hqr hN hD hΛS h0 hφ]
    | 1, PPUnaryOp.cons =>
      have h0 := subterm_arg hφ 0
      rw [func1_eq PPUnaryOp.cons ts] at hφ ⊢
      rw [← ppImpCons_def, realize_ppImpCons, ih 0 h0, bpResVal_realize_cons hC hΛS h0 hφ]
    | 2, DMImpBinOp.and =>
      have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      rw [func2_eq DMImpBinOp.and ts] at hφ ⊢
      rw [← ppImpAnd_def, realize_ppImpAnd, ih 0 h0, ih 1 h1,
        bpResVal_realize_and hpq hpr hqr hA hD hΛS h0 h1 hφ]
    | 2, DMImpBinOp.or =>
      have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      rw [func2_eq DMImpBinOp.or ts] at hφ ⊢
      rw [← ppImpOr_def, realize_ppImpOr, ih 0 h0, ih 1 h1,
        bpResVal_realize_or hpq hpr hqr hO hD hΛS h0 h1 hφ]
    | 2, DMImpBinOp.imp =>
      have h0 := subterm_arg hφ 0; have h1 := subterm_arg hφ 1
      rw [func2_eq DMImpBinOp.imp ts] at hφ ⊢
      rw [← ppImpImp_def, realize_ppImpImp, ih 0 h0, ih 1 h1,
        bpResVal_realize_imp hpq hpr hqr hI hD hΛS h0 h1 hφ]
    | _ + 3, f => nomatch f

private theorem bpResVal_bounded_contradiction {R : SetSetCalculus ppImpLang P}
    {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ Δ : Set (ppImpLang.Term P)}
    (hfin : R.IsFinitary) (hUp : (resUpCalc p q r).schemas ⊆ R.schemas)
    (hnot : ¬SetSetProvableIn R (resThetaClosure Γ Δ) Γ Δ)
    (hexD : ∀ (S : Set (ppImpLang.Term P)) (bp : BoundedPartition R S),
      IsResThetaClosed (Term.setSubtermClosure (Γ ∪ Δ)) S →
      ∃ D : Set ParadefiniteSix,
        bpResVal (Term.setSubtermClosure (Γ ∪ Δ)) bp ''
          (Term.setSubtermClosure (Γ ∪ Δ) ∩ bp.T) =
          D ∩ bpResVal (Term.setSubtermClosure (Γ ∪ Δ)) bp ''
            Term.setSubtermClosure (Γ ∪ Δ) ∧
        ∀ v : P → ParadefiniteSix,
          (∀ γ ∈ Γ, γ.realize v ∈ D) → ∃ δ ∈ Δ, δ.realize v ∈ D) :
    False := by
  classical
  let Λ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := resThetaClosure Γ Δ
  obtain ⟨bp, hΓT, hΔF⟩ := exists_bounded_partition hfin
    (subset_resThetaClosure_left (Γ := Γ) (Δ := Δ))
    (subset_resThetaClosure_right (Γ := Γ) (Δ := Δ)) hnot
  have hΛS : IsResThetaClosed Λ S := isResThetaClosed_resThetaClosure Γ Δ
  have hD : (resDiamondCalc p q r).schemas ⊆ R.schemas :=
    fun _ h ↦ hUp (mem_resUpCalc_diamond h)
  obtain ⟨D, hD_eq, hsem⟩ := hexD S bp hΛS
  let v : P → ParadefiniteSix := fun x ↦
    if Term.var x ∈ Λ then bpResVal Λ bp (Term.var x) else .ef
  have hreal : ∀ φ ∈ Λ, φ.realize v = bpResVal Λ bp φ :=
    bpResVal_realize_eq bp hpq hpr hqr hUp hΛS
  obtain ⟨δ, hδΔ, hδD⟩ := hsem v fun γ hγΓ ↦ by
    have hγΛ : γ ∈ Λ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl hγΓ)
    rw [hreal γ hγΛ]
    have him : bpResVal Λ bp γ ∈ (bpResVal Λ bp) '' (Λ ∩ bp.T) :=
      ⟨γ, ⟨hγΛ, hΓT hγΓ⟩, rfl⟩
    rw [hD_eq] at him
    exact him.1
  have hδΛ : δ ∈ Λ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr hδΔ)
  rw [hreal δ hδΛ] at hδD
  have him : bpResVal Λ bp δ ∈ D ∩ (bpResVal Λ bp) '' Λ :=
    ⟨hδD, ⟨δ, hδΛ, rfl⟩⟩
  rw [← hD_eq] at him
  rcases him with ⟨δ', ⟨hδ'Λ, hδ'T⟩, hδ'eq⟩
  have hδT : δ ∈ bp.T := by
    by_cases hδ'Et : bpResVal Λ bp δ' = .et
    · rw [hδ'Et] at hδ'eq
      exact (bpResVal_eq_et_iff.mp hδ'eq.symm).2.1
    · exact step_II_mem_T hpq hpr hqr hD (hUp (resRuleDLeq_mem_resUpCalc p q r)) hΛS
        hδ'Λ hδΛ hδ'T hδ'eq.le
  exact bp.hdisj δ ⟨hδT, hΔF hδΔ⟩

/-- Bounded completeness for `resUpCalc p q r` (`p, q, r` pairwise distinct): every semantic
consequence of `ppSixResImpProperPrincipalRel P` admits a proof inside `resThetaClosure Γ Δ`. -/
theorem resUpCalc_sem_implies_bounded {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ Δ : Set (ppImpLang.Term P)} (hM : ppSixResImpProperPrincipalRel P Γ Δ) :
    SetSetProvableIn (resUpCalc p q r) (resThetaClosure Γ Δ) Γ Δ := by
  by_contra hnot
  refine bpResVal_bounded_contradiction hpq hpr hqr
    (resUpCalc_isFinitary p q r) Set.Subset.rfl hnot fun S bp hΛS ↦ ?_
  obtain ⟨a, ha_ne, ha_eq⟩ := bpResVal_filter_up (bp := bp) hpq hpr hqr
    (fun _ h ↦ mem_resUpCalc_diamond h)
    (resRuleDAnd_mem_resUpCalc p q r) (resRuleDLeq_mem_resUpCalc p q r) hΛS
  rw [ppSixResImpProperPrincipalRel_iff] at hM
  have hMa := hM a ha_ne
  rw [LogicalMatrix.setSetRel_iff] at hMa
  simp only [ppSixResImpMatrix_designated] at hMa
  exact ⟨Set.Ici a, ha_eq, hMa⟩

/-- **Completeness and Analyticity of `resUpCalc` (`the:axiomatizations-leq-up`, part 1)**:
for pairwise distinct `p, q, r : P`, `resUpCalc p q r` axiomatizes
`ppSixResImpProperPrincipalRel P` and is `resTheta`-analytic. -/
theorem resUpCalc_complete_and_analytic {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SetSetProvable (resUpCalc p q r) = ppSixResImpProperPrincipalRel P ∧
      (resUpCalc p q r).IsMultiThetaAnalytic resTheta := by
  have hsound : ∀ Γ Δ : Set (ppImpLang.Term P),
      SetSetProvable (resUpCalc p q r) Γ Δ → ppSixResImpProperPrincipalRel P Γ Δ := by
    intro Γ Δ hprov a ha_ne
    exact SetSetCalculus.sound (resUpCalc_sound_principal p q r ha_ne) hprov
  refine ⟨?_, ?_⟩
  · ext Γ Δ
    refine ⟨hsound Γ Δ, fun hM ↦ ?_⟩
    obtain ⟨d⟩ := resUpCalc_sem_implies_bounded hpq hpr hqr hM
    exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩
  · intro Γ Δ hprov
    exact resUpCalc_sem_implies_bounded hpq hpr hqr (hsound Γ Δ hprov)

/-- Bounded completeness for `resLeqCalc p q r` (`p, q, r` pairwise distinct): every semantic
consequence of `ppSixResImpPrimeRel P` admits a proof inside `resThetaClosure Γ Δ`. -/
theorem resLeqCalc_sem_implies_bounded {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {Γ Δ : Set (ppImpLang.Term P)} (hM : ppSixResImpPrimeRel P Γ Δ) :
    SetSetProvableIn (resLeqCalc p q r) (resThetaClosure Γ Δ) Γ Δ := by
  by_contra hnot
  have hUp := resUpCalc_schemas_subset_resLeqCalc p q r
  refine bpResVal_bounded_contradiction hpq hpr hqr
    (resLeqCalc_isFinitary p q r) hUp hnot fun S bp hΛS ↦ ?_
  obtain ⟨D, hD_prime, hD_eq⟩ := bpResVal_filter_prime (bp := bp) hpq hpr hqr
    (fun _ h ↦ hUp (mem_resUpCalc_diamond h))
    (hUp (resRuleDAnd_mem_resUpCalc p q r)) (hUp (resRuleDLeq_mem_resUpCalc p q r))
    (resRuleDNotTopT_mem_resLeqCalc p q r) hΛS
  rw [ppSixResImpPrimeRel_iff] at hM
  have hMD := hM D hD_prime
  rw [LogicalMatrix.setSetRel_iff] at hMD
  simp only [ppSixResImpMatrix_designated] at hMD
  exact ⟨D, hD_eq, hMD⟩

/-- **Completeness and Analyticity of `resLeqCalc` (`the:axiomatizations-leq-up`, part 2)**:
for pairwise distinct `p, q, r : P`, `resLeqCalc p q r` axiomatizes `ppSixResImpPrimeRel P`
and is `resTheta`-analytic. -/
theorem resLeqCalc_complete_and_analytic {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    SetSetProvable (resLeqCalc p q r) = ppSixResImpPrimeRel P ∧
      (resLeqCalc p q r).IsMultiThetaAnalytic resTheta := by
  have hsound : ∀ Γ Δ : Set (ppImpLang.Term P),
      SetSetProvable (resLeqCalc p q r) Γ Δ → ppSixResImpPrimeRel P Γ Δ := by
    intro Γ Δ hprov D hD_prime
    exact SetSetCalculus.sound (resLeqCalc_sound_prime p q r hD_prime) hprov
  refine ⟨?_, ?_⟩
  · ext Γ Δ
    refine ⟨hsound Γ Δ, fun hM ↦ ?_⟩
    obtain ⟨d⟩ := resLeqCalc_sem_implies_bounded hpq hpr hqr hM
    exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩
  · intro Γ Δ hprov
    exact resLeqCalc_sem_implies_bounded hpq hpr hqr (hsound Γ Δ hprov)

end CompletenessAndAnalyticity

/-! ### 3. `Set-Fmla` Companion Completeness via Disjunction Lifting -/

section SetFmlaCompanion

variable {P : Type*}

private def evalFin3 (p q r : P) : ppImpLang.Term (Fin 3) → ppImpLang.Term P
  | .var 0 => Term.var p
  | .var 1 => Term.var q
  | .var 2 => Term.var r
  | .func (l := 0) BLNullOp.bot _ => ppImpBot
  | .func (l := 0) BLNullOp.top _ => ppImpTop
  | .func (l := 1) PPUnaryOp.neg ts => ppImpNeg (evalFin3 p q r (ts 0))
  | .func (l := 1) PPUnaryOp.cons ts => ppImpCons (evalFin3 p q r (ts 0))
  | .func (l := 2) DMImpBinOp.and ts =>
      ppImpAnd (evalFin3 p q r (ts 0)) (evalFin3 p q r (ts 1))
  | .func (l := 2) DMImpBinOp.or ts =>
      ppImpOr (evalFin3 p q r (ts 0)) (evalFin3 p q r (ts 1))
  | .func (l := 2) DMImpBinOp.imp ts =>
      ppImpImp (evalFin3 p q r (ts 0)) (evalFin3 p q r (ts 1))
  | .func (l := _ + 3) f _ => nomatch f

private theorem vars_func_zero {P : Type*} {f : ppImpLang.Functions 0}
    {ts : Fin 0 → ppImpLang.Term P} {S : Set P} :
    (Term.func f ts).vars ⊆ S := by
  intro x hx
  rw [Term.vars_func, Set.mem_iUnion] at hx
  rcases hx with ⟨i, _⟩
  exact Fin.elim0 i

private theorem vars_func_one {P : Type*} {f : ppImpLang.Functions 1}
    {ts : Fin 1 → ppImpLang.Term P} {S : Set P} (h0 : (ts 0).vars ⊆ S) :
    (Term.func f ts).vars ⊆ S := by
  intro x hx
  rw [Term.vars_func, Set.mem_iUnion] at hx
  rcases hx with ⟨i, hi⟩
  fin_cases i
  exact h0 hi

private theorem vars_func_two {P : Type*} {f : ppImpLang.Functions 2}
    {ts : Fin 2 → ppImpLang.Term P} {S : Set P}
    (h0 : (ts 0).vars ⊆ S) (h1 : (ts 1).vars ⊆ S) :
    (Term.func f ts).vars ⊆ S := by
  intro x hx
  rw [Term.vars_func, Set.mem_iUnion] at hx
  rcases hx with ⟨i, hi⟩
  fin_cases i
  · exact h0 hi
  · exact h1 hi

private theorem evalFin3_vars_subset (p q r : P) (t : ppImpLang.Term (Fin 3)) :
    (evalFin3 p q r t).vars ⊆ ({p, q, r} : Set P) := by
  induction t with
  | var i =>
    fin_cases i
    · change (Term.var p).vars ⊆ ({p, q, r} : Set P)
      rw [Term.vars_var]
      simp
    · change (Term.var q).vars ⊆ ({p, q, r} : Set P)
      rw [Term.vars_var]
      simp
    · change (Term.var r).vars ⊆ ({p, q, r} : Set P)
      rw [Term.vars_var]
      simp
  | func f ts ih =>
    rename_i n
    match n, f with
    | 0, BLNullOp.bot => exact vars_func_zero
    | 0, BLNullOp.top => exact vars_func_zero
    | 1, PPUnaryOp.neg => exact vars_func_one (ih 0)
    | 1, PPUnaryOp.cons => exact vars_func_one (ih 0)
    | 2, DMImpBinOp.and => exact vars_func_two (ih 0) (ih 1)
    | 2, DMImpBinOp.or => exact vars_func_two (ih 0) (ih 1)
    | 2, DMImpBinOp.imp => exact vars_func_two (ih 0) (ih 1)
    | _ + 3, f => nomatch f

private def listToSet {α : Type*} : List α → Set α
  | [] => ∅
  | [a] => {a}
  | a :: b :: t => insert a (listToSet (b :: t))

private theorem mem_listToSet {α : Type*} (l : List α) (x : α) :
    x ∈ listToSet l ↔ x ∈ l := by
  induction l with
  | nil => simp [listToSet]
  | cons a t ih =>
    cases t with
    | nil => simp [listToSet]
    | cons b t' => simp [listToSet, ih]

private def instFinRule (p q r : P)
    (pr co : List (ppImpLang.Term (Fin 3))) : SetSetRule ppImpLang P :=
  ⟨listToSet (pr.map (evalFin3 p q r)), listToSet (co.map (evalFin3 p q r))⟩

private theorem instFinRule_vars_subset (p q r : P)
    (pr co : List (ppImpLang.Term (Fin 3)))
    {φ : ppImpLang.Term P}
    (hφ : φ ∈ (instFinRule p q r pr co).premises ∪ (instFinRule p q r pr co).conclusions) :
    φ.vars ⊆ ({p, q, r} : Set P) := by
  rcases hφ with h | h <;> rw [instFinRule, mem_listToSet, List.mem_map] at h <;>
    rcases h with ⟨t, _, rfl⟩ <;> exact evalFin3_vars_subset p q r t

private theorem instFinRule_mem_list {p q r : P} {rl : SetSetRule ppImpLang P}
    {rs : List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3)))}
    (h : rl ∈ listToSet (rs.map fun x ↦ instFinRule p q r x.1 x.2)) :
    ∃ x ∈ rs, rl = instFinRule p q r x.1 x.2 := by
  rw [mem_listToSet, List.mem_map] at h
  rcases h with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

private abbrev x0 : ppImpLang.Term (Fin 3) := Term.var 0

private abbrev x1 : ppImpLang.Term (Fin 3) := Term.var 1

private abbrev x2 : ppImpLang.Term (Fin 3) := Term.var 2

private abbrev fC := @ppImpCons (Fin 3)

private abbrev fI := @ppImpImp (Fin 3)

private abbrev fN := @ppImpNeg (Fin 3)

private abbrev fA := @ppImpAnd (Fin 3)

private abbrev fO := @ppImpOr (Fin 3)

private abbrev fU := @ppImpUp (Fin 3)

private abbrev fD := @ppImpDown (Fin 3)

private abbrev fB : ppImpLang.Term (Fin 3) := ppImpBot

private abbrev fT : ppImpLang.Term (Fin 3) := ppImpTop

private def resDiamondList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([], [fU x0, fD x0]), ([], [fC (fI x0 x0)]),
    ([fC (fI x0 x1), fC (fI x1 x2)], [fC x1, fC (fI x0 x2)]),
    ([], [fD x0, fC x1, fC (fI x1 x0)]), ([], [fU x0, fC (fI x0 x1)]),
    ([fU x0, fC (fI x0 x1)], [fC x0, fU x1]), ([fD x1, fC (fI x0 x1)], [fC x1, fD x0]),
    ([fU x0, fD x1, fC (fI x0 x1)], [fC x1, fC (fI x1 x0)]),
    ([fD x0, fU x2], [fC x0, fC (fI x0 x1), fC (fI x0 x2), fC (fI x1 x2)]) ]

private def resImpList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([fC x1], [fC (fI x0 x1)]), ([x1], [fI x0 x1]), ([x0, fI x0 x1], [x1]),
    ([fC x0, x0, fC (fI x0 x1)], [fC x1]), ([fC x0, x0, fD (fI x0 x1)], [fD x1]),
    ([fC x0, x0, fU (fI x0 x1)], [fU x1]), ([fU x1], [fU (fI x0 x1)]),
    ([fD x1], [fD (fI x0 x1)]), ([], [fC (fI x1 (fI x0 x1))]),
    ([fC x0], [x0, fC (fI x0 x1)]), ([fC x0], [x0, fI x0 x1]),
    ([fC x1, fI x0 x1], [x1, fC x0]), ([fC (fI x0 x1)], [fC x1, fI x0 x1]),
    ([], [fD x0, fC (fI x0 x1), fC (fI (fI x0 x1) x1)]),
    ([fU x0, fC (fI x0 x1)], [fC x0, fU x1]), ([fD x0], [fC x0, fU (fI x0 x1)]),
    ([], [fC x0, fD (fI x0 x1)]), ([fU x0, fC (fI x0 (fI x0 x1))], [fC x0, fU x1]),
    ([fU x1], [fC (fI x0 x1), fC (fI (fI x0 x1) x1)]) ]

private def resNegList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([fC x0], [x0, fN x0]), ([fC x0, x0, fN x0], []), ([fC x0], [fC (fN x0)]),
    ([fC (fN x0)], [fC x0]), ([fU (fN x0)], [fD x0]), ([fD (fN x0)], [fU x0]),
    ([fD x0], [fU (fN x0)]), ([fU x0], [fD (fN x0)]) ]

private def resConsList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([], [fC (fC x0)]) ]

private def resTopBotList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([], [fT]), ([], [fC fT]), ([fB], []), ([], [fC fB]) ]

private def resAndList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([fC x0, fC x1], [fC (fA x0 x1)]), ([x0, x1], [fA x0 x1]), ([fA x0 x1], [x1]),
    ([x0, fC (fA x0 x1)], [fC x1]), ([fC x0], [fC (fI x1 (fA x0 x1))]),
    ([], [fC (fI (fA x0 x1) x1)]), ([fA x0 x1], [x0]), ([x1, fC (fA x0 x1)], [fC x0]),
    ([fC x1], [fC (fI x0 (fA x0 x1))]), ([], [fC (fI (fA x0 x1) x0)]),
    ([fC x0], [x0, fC (fA x0 x1)]), ([fC x1], [x1, fC (fA x0 x1)]),
    ([fC (fA x0 x1)], [fC x0, fC x1]), ([fC (fI x0 x1)], [fC (fI x0 (fA x0 x1))]),
    ([fC (fI x1 x0)], [fC (fI x1 (fA x0 x1))]),
    ([fD x0, fU (fA x0 x1)], [fC x0, fC (fI x0 x1)]) ]

private def resOrList :
    List (List (ppImpLang.Term (Fin 3)) × List (ppImpLang.Term (Fin 3))) :=
  [ ([fC x0, fC x1], [fC (fO x0 x1)]), ([fC x0, fO x0 x1], [x0, x1]), ([x1], [fO x0 x1]),
    ([fC (fO x0 x1)], [x0, fC x1]), ([], [fC (fI x1 (fO x0 x1))]),
    ([fC x0], [x0, fC (fI (fO x0 x1) x1)]), ([x0], [fO x0 x1]),
    ([fC (fO x0 x1)], [x1, fC x0]), ([], [fC (fI x0 (fO x0 x1))]),
    ([fC x1], [x1, fC (fI (fO x0 x1) x0)]), ([x0, fC x0], [fC (fO x0 x1)]),
    ([x1, fC x1], [fC (fO x0 x1)]), ([fC (fO x0 x1)], [fC x0, fC x1]),
    ([fC (fI x0 x1)], [fC (fI (fO x0 x1) x1)]), ([fC (fI x1 x0)], [fC (fI (fO x0 x1) x0)]),
    ([fU x1, fD (fO x0 x1)], [fC x0, fC (fI x0 x1)]) ]

private theorem resDiamondRules_eq_listToSet (p q r : P) :
    resDiamondRules p q r = listToSet (resDiamondList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resImpRules_eq_listToSet (p q r : P) :
    resImpRules p q = listToSet (resImpList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resNegRules_eq_listToSet (p q r : P) :
    resNegRules p = listToSet (resNegList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resConsRules_eq_listToSet (p q r : P) :
    resConsRules p = listToSet (resConsList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resTopBotRules_eq_listToSet (p q r : P) :
    resTopBotRules = listToSet (resTopBotList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resAndRules_eq_listToSet (p q r : P) :
    resAndRules p q = listToSet (resAndList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

private theorem resOrRules_eq_listToSet (p q r : P) :
    resOrRules p q = listToSet (resOrList.map fun x ↦ instFinRule p q r x.1 x.2) :=
  rfl

/-- Every variable occurring in any premise or conclusion of any rule schema of `resLeqCalc p q r`
belongs to `{p, q, r}`. -/
theorem resLeqCalc_vars_subset (p q r : P) :
    ∀ rl ∈ (resLeqCalc p q r).schemas, ∀ φ ∈ rl.premises ∪ rl.conclusions,
      φ.vars ⊆ ({p, q, r} : Set P) := by
  intro rl hrl φ hφ
  have hex : ∃ pr co, rl = instFinRule p q r pr co := by
    simp only [resLeqCalc_schemas, resUpCalc_schemas, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
    rcases hrl with (((((((h | h) | h) | h) | h) | h) | h) | (rfl | rfl)) | rfl
    · rw [resDiamondRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resImpRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resNegRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resConsRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resAndRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resOrRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · rw [resTopBotRules_eq_listToSet p q r] at h
      obtain ⟨⟨pr, co⟩, _, rfl⟩ := instFinRule_mem_list h; exact ⟨pr, co, rfl⟩
    · exact ⟨[x0, fD x0, x1], [fC x0, fC (fI x0 x1), fC x2, x2], rfl⟩
    · exact ⟨[x0, fC (fI x0 x1)], [fC x1, x1], rfl⟩
    · exact ⟨[x2, fU x1], [fD x2, fC (fI x0 x1), x0, x1], rfl⟩
  rcases hex with ⟨pr, co, rfl⟩
  exact instFinRule_vars_subset p q r pr co hφ

/-- The $\textsc{Set-Fmla}$ companion `ppSixResImpPrimeSetFmla P` satisfies the disjunction
property `(disj)` with respect to `ppSixResImpOrTerm`. -/
theorem ppSixResImpPrimeSetFmla_hasDisjProp (P : Type*) :
    HasDisjProp ppSixResImpOrTerm (ppSixResImpPrimeSetFmla P) := by
  rw [hasDisjProp_iff]
  intro Γ φ ψ γ
  simp only [ppSixResImpPrimeSetFmla_iff, ppSixResImpPrimeRel_iff,
    LogicalMatrix.setSetRel_iff, Set.mem_singleton_iff, exists_eq_left,
    ppSixResImpOrTerm_applyBin, ppSixResImpMatrix_designated]
  constructor
  · rintro ⟨hL, hR⟩ D hD v hv
    have hΓ : ∀ ξ ∈ Γ, ξ.realize v ∈ D := fun ξ hξ ↦ hv ξ (Set.mem_insert_of_mem _ hξ)
    have hor : φ.realize v ⊔ ψ.realize v ∈ D := by
      simpa only [realize_ppImpOr] using hv (ppImpOr φ ψ) (Set.mem_insert _ _)
    rcases hD.mem_or_mem_of_sup_mem hor with hφ | hψ
    · exact hL D hD v fun ξ hξ ↦ hξ.elim (fun heq ↦ heq ▸ hφ) (hΓ ξ)
    · exact hR D hD v fun ξ hξ ↦ hξ.elim (fun heq ↦ heq ▸ hψ) (hΓ ξ)
  · intro h
    refine ⟨fun D hD v hφΓ ↦ h D hD v fun ξ hξ ↦ ?_,
      fun D hD v hψΓ ↦ h D hD v fun ξ hξ ↦ ?_⟩
    · rcases hξ with rfl | hξΓ
      · rw [realize_ppImpOr]
        exact hD.isUpperSet le_sup_left (hφΓ φ (Set.mem_insert _ _))
      · exact hφΓ ξ (Set.mem_insert_of_mem _ hξΓ)
    · rcases hξ with rfl | hξΓ
      · rw [realize_ppImpOr]
        exact hD.isUpperSet le_sup_right (hψΓ ψ (Set.mem_insert _ _))
      · exact hψΓ ξ (Set.mem_insert_of_mem _ hξΓ)

/-- **Shoesmith–Smiley $\textsc{Set-Fmla}$ Companion Completeness (`sec:set-fmla-axiomat`)**:
for pairwise distinct `p, q, r : P`, `p₀ ∉ {p, q, r}`, and pairwise distinct `p₁, p₂, p₃ : P`,
the disjunction lifting `(resLeqCalc p q r).disjLift ppSixResImpOrTerm p₀ p₁ p₂ p₃` axiomatizes
`ppSixResImpPrimeSetFmla P`. -/
theorem resLeqCalc_disjLift_eq {p₀ p₁ p₂ p₃ p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp₀p : p₀ ≠ p) (hp₀q : p₀ ≠ q) (hp₀r : p₀ ≠ r)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    SetFmlaProvable ((resLeqCalc p q r).disjLift ppSixResImpOrTerm p₀ p₁ p₂ p₃) =
      ppSixResImpPrimeSetFmla P := by
  have hp₀ : ∀ rl ∈ (resLeqCalc p q r).schemas,
      ∀ φ ∈ rl.premises ∪ rl.conclusions, p₀ ∉ φ.vars := fun rl hrl φ hφ hmem ↦ by
    have hsub := resLeqCalc_vars_subset p q r rl hrl φ hφ hmem
    rcases hsub with rfl | rfl | rfl
    · exact hp₀p rfl
    · exact hp₀q rfl
    · exact hp₀r rfl
  exact setFmlaProvable_disjLift_eq_companion (resLeqCalc_isFinitary p q r)
    (resLeqCalc_complete_and_analytic hpq hpr hqr).1 hp₀ h12 h13 h23
    (ppSixResImpPrimeSetFmla_hasDisjProp P)

end SetFmlaCompanion

end MatrixLogic
