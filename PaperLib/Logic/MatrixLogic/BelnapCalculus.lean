module

public import PaperLib.Logic.MatrixLogic.ParadefiniteLanguages

/-!
# Bounded Lindenbaum Extension and Analytic Calculus for Dunn–Belnap FDE

Bounded Lindenbaum maximal partition lemma inside a subformula closure and the 18-rule
$\{p, {\sim}p\}$-analytic $\textsc{Set-Set}$ Hilbert-style calculus `MatrixLogic.fdeCalc`
for four-valued Dunn–Belnap First-Degree Entailment (`MatrixLogic.fdeMatrix`), together with
soundness, completeness, analyticity, and sample derivations under standard Lean axioms.

## Main declarations

- **Bounded Lindenbaum partition**:
  `MatrixLogic.BoundedPartition`, `MatrixLogic.exists_bounded_partition`.
- **Analytic FDE calculus**:
  `MatrixLogic.fdeRule1` through `MatrixLogic.fdeRule18`, `MatrixLogic.fdeCalc`,
  `MatrixLogic.fdeCalc_isFinitary`, `MatrixLogic.fdeCalc_sound`,
  `MatrixLogic.fdeCalc_complete_and_analytic`, `MatrixLogic.fdeCalc_deMorgan_and_left`,
  `MatrixLogic.fdeCalc_deMorgan_and_right`, `MatrixLogic.fdeCalc_or_bot_left`,
  `MatrixLogic.fdeCalc_or_bot_right`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### 4. Lindenbaum Extension Inside a Subformula Bound -/

section LindenbaumBounded

/-- A partition `(T, F)` of a subformula-closed set `S` closed under `R`-rules. -/
structure BoundedPartition {L : Language.{u, v}} {P : Type w}
    (R : SetSetCalculus L P) (S : Set (L.Term P)) where
  /-- The set of true formulas inside `S`. -/
  T : Set (L.Term P)
  /-- The set of false formulas inside `S`. -/
  F : Set (L.Term P)
  /-- Containment of `T` in `S`. -/
  hTS : T ⊆ S
  /-- Containment of `F` in `S`. -/
  hFS : F ⊆ S
  /-- Completeness of `(T, F)` on `S`. -/
  hcomp : ∀ φ ∈ S, φ ∈ T ∨ φ ∈ F
  /-- Disjointness of `T` and `F`. -/
  hdisj : ∀ φ : L.Term P, ¬ (φ ∈ T ∧ φ ∈ F)
  /-- Rule soundness inside `S`. -/
  hrule : ∀ r ∈ R.schemas, ∀ σ : P → L.Term P,
    (∀ γ ∈ r.premises, γ.subst σ ∈ T) →
    (∀ δ ∈ r.conclusions, δ.subst σ ∈ S) →
    ∃ δ ∈ r.conclusions, δ.subst σ ∈ T

theorem BoundedPartition.rule_single {L : Language.{u, v}} {P : Type w}
    {R : SetSetCalculus L P} {S : Set (L.Term P)} (bp : BoundedPartition R S)
    {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    {δ₀ : L.Term P} (hconc : r.conclusions = {δ₀}) (hS : δ₀.subst σ ∈ S) :
    δ₀.subst σ ∈ bp.T := by
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule r hr σ hpre (fun δ hδ ↦ by
    rw [hconc, Set.mem_singleton_iff] at hδ; subst hδ; exact hS)
  rw [hconc, Set.mem_singleton_iff] at hδ; subst hδ; exact hδT

theorem BoundedPartition.rule_pair {L : Language.{u, v}} {P : Type w}
    {R : SetSetCalculus L P} {S : Set (L.Term P)} (bp : BoundedPartition R S)
    {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    {δ₁ δ₂ : L.Term P} (hconc : r.conclusions = {δ₁, δ₂})
    (hS₁ : δ₁.subst σ ∈ S) (hS₂ : δ₂.subst σ ∈ S) :
    δ₁.subst σ ∈ bp.T ∨ δ₂.subst σ ∈ bp.T := by
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule r hr σ hpre (fun δ hδ ↦ by
    rw [hconc, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl <;> assumption)
  rw [hconc, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  rcases hδ with rfl | rfl
  · exact Or.inl hδT
  · exact Or.inr hδT

theorem BoundedPartition.rule_empty {L : Language.{u, v}} {P : Type w}
    {R : SetSetCalculus L P} {S : Set (L.Term P)} (bp : BoundedPartition R S)
    {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ : P → L.Term P)
    (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ bp.T)
    (hconc : r.conclusions = ∅) : False := by
  obtain ⟨_, hδ, _⟩ := bp.hrule r hr σ hpre (fun _ hδ ↦ by rw [hconc] at hδ; exact False.elim hδ)
  rw [hconc] at hδ; exact hδ

theorem exists_bounded_partition
    {L : Language.{u, v}} {P : Type w} {R : SetSetCalculus L P} (hfin : R.IsFinitary)
    {S Γ Δ : Set (L.Term P)} (hΓS : Γ ⊆ S) (hΔS : Δ ⊆ S)
    (hnot : ¬ SetSetProvableIn R S Γ Δ) :
    ∃ bp : BoundedPartition R S, Γ ⊆ bp.T ∧ Δ ⊆ bp.F := by
  classical
  let Pairs := {p : Set (L.Term P) × Set (L.Term P) //
    Γ ⊆ p.1 ∧ Δ ⊆ p.2 ∧ p.1 ⊆ S ∧ p.2 ⊆ S ∧ ¬ SetSetProvableIn R S p.1 p.2}
  let rel : Pairs → Pairs → Prop := fun p q ↦ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  have hrel_trans : ∀ {a b c : Pairs}, rel a b → rel b c → rel a c :=
    fun hab hbc ↦ ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  have hchain : ∀ c : Set Pairs, IsChain rel c → ∃ ub : Pairs, ∀ p ∈ c, rel p ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let T : Set (L.Term P) := ⋃ p ∈ c, p.1.1
      let F : Set (L.Term P) := ⋃ p ∈ c, p.1.2
      obtain ⟨p₀, hp₀⟩ := hne
      have hΓT : Γ ⊆ T := p₀.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.1) hp₀)
      have hΔF : Δ ⊆ F := p₀.2.2.1.trans (Set.subset_biUnion_of_mem (u := fun p ↦ p.1.2) hp₀)
      have hTS : T ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.1
      have hFS : F ⊆ S := Set.iUnion₂_subset fun p _ ↦ p.2.2.2.2.1
      have hTF : ¬ SetSetProvableIn R S T F := by
        rintro ⟨d⟩
        obtain ⟨T₀, F₀, hT₀, hF₀, ⟨d₀⟩⟩ := d.finitary hfin
        have hex_fin : ∀ (s : Finset (L.Term P)) (f : Pairs → Set (L.Term P)),
            (∀ p q, rel p q → f p ⊆ f q) →
            ↑s ⊆ ⋃ p ∈ c, f p → ∃ q ∈ c, ↑s ⊆ f q := by
          intro s f hmono hs
          induction s using Finset.induction_on with
          | empty => exact ⟨p₀, hp₀, by simp⟩
          | @insert a s' _ ih =>
            rw [Finset.coe_insert, Set.insert_subset_iff] at hs
            obtain ⟨q₁, hq₁c, hq₁sub⟩ := ih hs.2
            have ha_mem : a ∈ ⋃ p ∈ c, f p := hs.1
            simp only [Set.mem_iUnion, exists_prop] at ha_mem
            rcases ha_mem with ⟨q₂, hq₂c, haq₂⟩
            rcases hc.total hq₁c hq₂c with h12 | h21
            · refine ⟨q₂, hq₂c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨haq₂, hq₁sub.trans (hmono q₁ q₂ h12)⟩
            · refine ⟨q₁, hq₁c, ?_⟩
              rw [Finset.coe_insert, Set.insert_subset_iff]
              exact ⟨hmono q₂ q₁ h21 haq₂, hq₁sub⟩
        obtain ⟨q₁, hq₁c, hq₁sub⟩ := hex_fin T₀ (fun p ↦ p.1.1) (fun _ _ hpq ↦ hpq.1) hT₀
        obtain ⟨q₂, hq₂c, hq₂sub⟩ := hex_fin F₀ (fun p ↦ p.1.2) (fun _ _ hpq ↦ hpq.2) hF₀
        rcases hc.total hq₁c hq₂c with h12 | h21
        · exact q₂.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl (hq₁sub.trans h12.1) hq₂sub⟩
        · exact q₁.2.2.2.2.2 ⟨d₀.weaken Set.Subset.rfl hq₁sub (hq₂sub.trans h21.2)⟩
      exact ⟨⟨(T, F), hΓT, hΔF, hTS, hFS, hTF⟩, fun p hp ↦
        ⟨Set.subset_biUnion_of_mem (u := fun q ↦ q.1.1) hp,
         Set.subset_biUnion_of_mem (u := fun q ↦ q.1.2) hp⟩⟩
    · refine ⟨⟨(Γ, Δ), Set.Subset.rfl, Set.Subset.rfl, hΓS, hΔS, hnot⟩, fun p hp ↦ ?_⟩
      exact False.elim (hne ⟨p, hp⟩)
  obtain ⟨⟨⟨T, F⟩, hΓT, hΔF, hTS, hFS, hnotTF⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded (r := rel) hchain hrel_trans
  have hcomplete : ∀ φ ∈ S, φ ∈ T ∨ φ ∈ F := by
    intro φ hφS
    by_cases hT : SetSetProvableIn R S (insert φ T) F
    · by_cases hF : SetSetProvableIn R S T (insert φ F)
      · exact False.elim (hnotTF (SetSetProvableIn.cut hT hF))
      · right
        have hle : rel ⟨(T, F), hΓT, hΔF, hTS, hFS, hnotTF⟩
            ⟨(T, insert φ F), hΓT, hΔF.trans (Set.subset_insert φ F),
             hTS, Set.insert_subset hφS hFS, hF⟩ :=
          ⟨Set.Subset.rfl, Set.subset_insert φ F⟩
        exact (hmax _ hle).2 (Set.mem_insert φ F)
    · left
      have hle : rel ⟨(T, F), hΓT, hΔF, hTS, hFS, hnotTF⟩
          ⟨(insert φ T, F), hΓT.trans (Set.subset_insert φ T), hΔF,
           Set.insert_subset hφS hTS, hFS, hT⟩ :=
        ⟨Set.subset_insert φ T, Set.Subset.rfl⟩
      exact (hmax _ hle).1 (Set.mem_insert φ T)
  have hdisj : ∀ φ : L.Term P, ¬ (φ ∈ T ∧ φ ∈ F) := fun φ ⟨hφT, hφF⟩ ↦
    hnotTF ⟨SetSetDerivIn.overlap ⟨φ, hφT, hφF⟩⟩
  refine ⟨⟨T, F, hTS, hFS, hcomplete, hdisj, fun r hr σ hpre hS ↦ ?_⟩, hΓT, hΔF⟩
  by_contra hno
  push Not at hno
  have hF : ∀ δ ∈ r.conclusions, δ.subst σ ∈ F := fun δ hδ ↦
    (hcomplete (δ.subst σ) (hS δ hδ)).resolve_left (hno δ hδ)
  exact hnotTF ⟨SetSetDerivIn.step r σ hr hpre hS
    fun δ hδ ↦ SetSetDerivIn.overlap ⟨δ.subst σ, Set.mem_insert _ _, hF δ hδ⟩⟩

end LindenbaumBounded


/-! ### 2. Analytic Set-Set Calculus for Dunn–Belnap FDE -/

section FDECalculus

variable {P : Type*}

/-- Rule $\mathsf{r}_1$: $\varnothing \triangleright \{\top\}$. -/
@[expose] def fdeRule1 : SetSetRule deMorganLang P := ⟨∅, {dmTop}⟩

/-- Rule $\mathsf{r}_2$: $\{{\sim}\top\} \triangleright \varnothing$. -/
@[expose] def fdeRule2 : SetSetRule deMorganLang P := ⟨{dmNeg dmTop}, ∅⟩

/-- Rule $\mathsf{r}_3$: $\varnothing \triangleright \{{\sim}\bot\}$. -/
@[expose] def fdeRule3 : SetSetRule deMorganLang P := ⟨∅, {dmNeg dmBot}⟩

/-- Rule $\mathsf{r}_4$: $\{\bot\} \triangleright \varnothing$. -/
@[expose] def fdeRule4 : SetSetRule deMorganLang P := ⟨{dmBot}, ∅⟩

/-- Rule $\mathsf{r}_5$: $\{p\} \triangleright \{{\sim}{\sim}p\}$. -/
@[expose] def fdeRule5 (p : P) : SetSetRule deMorganLang P :=
  ⟨{Term.var p}, {dmNeg (dmNeg (Term.var p))}⟩

/-- Rule $\mathsf{r}_6$: $\{{\sim}{\sim}p\} \triangleright \{p\}$. -/
@[expose] def fdeRule6 (p : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (dmNeg (Term.var p))}, {Term.var p}⟩

/-- Rule $\mathsf{r}_7$: $\{p \land q\} \triangleright \{p\}$. -/
@[expose] def fdeRule7 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmAnd (Term.var p) (Term.var q)}, {Term.var p}⟩

/-- Rule $\mathsf{r}_8$: $\{p \land q\} \triangleright \{q\}$. -/
@[expose] def fdeRule8 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmAnd (Term.var p) (Term.var q)}, {Term.var q}⟩

/-- Rule $\mathsf{r}_9$: $\{p, q\} \triangleright \{p \land q\}$. -/
@[expose] def fdeRule9 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{Term.var p, Term.var q}, {dmAnd (Term.var p) (Term.var q)}⟩

/-- Rule $\mathsf{r}_{10}$: $\{{\sim}p\} \triangleright \{{\sim}(p \land q)\}$. -/
@[expose] def fdeRule10 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (Term.var p)}, {dmNeg (dmAnd (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{11}$: $\{{\sim}q\} \triangleright \{{\sim}(p \land q)\}$. -/
@[expose] def fdeRule11 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (Term.var q)}, {dmNeg (dmAnd (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{12}$: $\{{\sim}(p \land q)\} \triangleright \{{\sim}p, {\sim}q\}$. -/
@[expose] def fdeRule12 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (dmAnd (Term.var p) (Term.var q))}, {dmNeg (Term.var p), dmNeg (Term.var q)}⟩

/-- Rule $\mathsf{r}_{13}$: $\{p\} \triangleright \{p \lor q\}$. -/
@[expose] def fdeRule13 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{Term.var p}, {dmOr (Term.var p) (Term.var q)}⟩

/-- Rule $\mathsf{r}_{14}$: $\{q\} \triangleright \{p \lor q\}$. -/
@[expose] def fdeRule14 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{Term.var q}, {dmOr (Term.var p) (Term.var q)}⟩

/-- Rule $\mathsf{r}_{15}$: $\{p \lor q\} \triangleright \{p, q\}$. -/
@[expose] def fdeRule15 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmOr (Term.var p) (Term.var q)}, {Term.var p, Term.var q}⟩

/-- Rule $\mathsf{r}_{16}$: $\{{\sim}p, {\sim}q\} \triangleright \{{\sim}(p \lor q)\}$. -/
@[expose] def fdeRule16 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (Term.var p), dmNeg (Term.var q)}, {dmNeg (dmOr (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{17}$: $\{{\sim}(p \lor q)\} \triangleright \{{\sim}p\}$. -/
@[expose] def fdeRule17 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (dmOr (Term.var p) (Term.var q))}, {dmNeg (Term.var p)}⟩

/-- Rule $\mathsf{r}_{18}$: $\{{\sim}(p \lor q)\} \triangleright \{{\sim}q\}$. -/
@[expose] def fdeRule18 (p q : P) : SetSetRule deMorganLang P :=
  ⟨{dmNeg (dmOr (Term.var p) (Term.var q))}, {dmNeg (Term.var q)}⟩

/-- The 18-rule $\{p, {\sim}p\}$-analytic $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathcal{B}}$
for Dunn–Belnap FDE over schema variables `p q : P`. -/
@[expose] def fdeCalc (p q : P) : SetSetCalculus deMorganLang P where
  schemas :=
    {fdeRule1, fdeRule2, fdeRule3, fdeRule4, fdeRule5 p, fdeRule6 p,
     fdeRule7 p q, fdeRule8 p q, fdeRule9 p q, fdeRule10 p q, fdeRule11 p q, fdeRule12 p q,
     fdeRule13 p q, fdeRule14 p q, fdeRule15 p q, fdeRule16 p q, fdeRule17 p q, fdeRule18 p q}

theorem fdeCalc_def (p q : P) :
    fdeCalc p q =
      ⟨{fdeRule1, fdeRule2, fdeRule3, fdeRule4, fdeRule5 p, fdeRule6 p,
        fdeRule7 p q, fdeRule8 p q, fdeRule9 p q, fdeRule10 p q, fdeRule11 p q, fdeRule12 p q,
        fdeRule13 p q, fdeRule14 p q, fdeRule15 p q,
        fdeRule16 p q, fdeRule17 p q, fdeRule18 p q}⟩ := rfl

@[simp] theorem fdeCalc_schemas (p q : P) :
    (fdeCalc p q).schemas =
      {fdeRule1, fdeRule2, fdeRule3, fdeRule4, fdeRule5 p, fdeRule6 p,
       fdeRule7 p q, fdeRule8 p q, fdeRule9 p q, fdeRule10 p q, fdeRule11 p q, fdeRule12 p q,
       fdeRule13 p q, fdeRule14 p q, fdeRule15 p q,
       fdeRule16 p q, fdeRule17 p q, fdeRule18 p q} := rfl

private theorem finite_pair {α : Type*} (a b : α) : ({a, b} : Set α).Finite :=
  (Set.finite_singleton b).insert a

private theorem finite_triple {α : Type*} (a b c : α) : ({a, b, c} : Set α).Finite :=
  ((Set.finite_singleton c).insert b).insert a

/-- `fdeCalc p q` is finitary. -/
theorem fdeCalc_isFinitary (p q : P) : (fdeCalc p q).IsFinitary := by
  intro r hr
  simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact ⟨Set.finite_empty, Set.finite_singleton _⟩
    | exact ⟨Set.finite_singleton _, Set.finite_empty⟩
    | exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
    | exact ⟨finite_pair _ _, Set.finite_singleton _⟩
    | exact ⟨Set.finite_singleton _, finite_pair _ _⟩

private def isFdeDesig (x : DeMorganDiamond) : Bool := x.snd

private theorem mem_fdeMatrix_designated_eq (x : DeMorganDiamond) :
    x ∈ fdeMatrix.designated ↔ isFdeDesig x = true :=
  mem_fdeMatrix_designated_iff x

private theorem fde_check2 (prem conc : List (deMorganLang.Term (Fin 2)))
    (hdec : ∀ a y : DeMorganDiamond,
      (prem.all fun γ ↦ isFdeDesig (γ.realize ![a, y])) = true →
      (conc.any fun δ ↦ isFdeDesig (δ.realize ![a, y])) = true)
    (p q : P) :
    fdeMatrix.setSetRel P
      {γ | ∃ γ₀ ∈ prem, γ = γ₀.subst ![Term.var p, Term.var q]}
      {δ | ∃ δ₀ ∈ conc, δ = δ₀.subst ![Term.var p, Term.var q]} := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  have hsub : (fun a : Fin 2 ↦
      Term.realize v ((![Term.var p, Term.var q] : Fin 2 → deMorganLang.Term P) a)) =
      ![v p, v q] :=
    funext fun i ↦ by fin_cases i <;> simp
  have hpre : (prem.all fun γ ↦ isFdeDesig (γ.realize ![v p, v q])) = true := by
    rw [List.all_eq_true]
    intro γ hγ
    rw [← mem_fdeMatrix_designated_eq]
    have hvγ := hv (γ.subst ![Term.var p, Term.var q]) ⟨γ, hγ, rfl⟩
    rw [Term.realize_subst, hsub] at hvγ
    exact hvγ
  obtain ⟨δ, hδ, hδD⟩ := List.any_eq_true.mp (hdec (v p) (v q) hpre)
  refine ⟨δ.subst ![Term.var p, Term.var q], ⟨δ, hδ, rfl⟩, ?_⟩
  rw [Term.realize_subst, hsub, mem_fdeMatrix_designated_eq]
  exact hδD

/-- `fdeCalc p q` is sound with respect to `fdeMatrix`. -/
theorem fdeCalc_sound (p q : P) : (fdeCalc p q).SoundForMatrix fdeMatrix := by
  intro r hr
  simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · convert fde_check2 [] [dmTop] (by decide) p q using 1 <;> ext <;> simp [fdeRule1]
  · convert fde_check2 [dmNeg dmTop] [] (by decide) p q using 1 <;> ext <;> simp [fdeRule2]
  · convert fde_check2 [] [dmNeg dmBot] (by decide) p q using 1 <;> ext <;> simp [fdeRule3]
  · convert fde_check2 [dmBot] [] (by decide) p q using 1 <;> ext <;> simp [fdeRule4]
  · convert fde_check2 [Term.var 0] [dmNeg (dmNeg (Term.var 0))] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule5]
  · convert fde_check2 [dmNeg (dmNeg (Term.var 0))] [Term.var 0] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule6]
  · convert fde_check2 [dmAnd (Term.var 0) (Term.var 1)] [Term.var 0] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule7]
  · convert fde_check2 [dmAnd (Term.var 0) (Term.var 1)] [Term.var 1] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule8]
  · convert fde_check2 [Term.var 0, Term.var 1] [dmAnd (Term.var 0) (Term.var 1)]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule9, or_comm]
  · convert fde_check2 [dmNeg (Term.var 0)] [dmNeg (dmAnd (Term.var 0) (Term.var 1))]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule10]
  · convert fde_check2 [dmNeg (Term.var 1)] [dmNeg (dmAnd (Term.var 0) (Term.var 1))]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule11]
  · convert fde_check2 [dmNeg (dmAnd (Term.var 0) (Term.var 1))]
      [dmNeg (Term.var 0), dmNeg (Term.var 1)] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule12, or_comm]
  · convert fde_check2 [Term.var 0] [dmOr (Term.var 0) (Term.var 1)] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule13]
  · convert fde_check2 [Term.var 1] [dmOr (Term.var 0) (Term.var 1)] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule14]
  · convert fde_check2 [dmOr (Term.var 0) (Term.var 1)] [Term.var 0, Term.var 1]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule15, or_comm]
  · convert fde_check2 [dmNeg (Term.var 0), dmNeg (Term.var 1)]
      [dmNeg (dmOr (Term.var 0) (Term.var 1))] (by decide) p q using 1 <;>
      ext <;> simp [fdeRule16, or_comm]
  · convert fde_check2 [dmNeg (dmOr (Term.var 0) (Term.var 1))] [dmNeg (Term.var 0)]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule17]
  · convert fde_check2 [dmNeg (dmOr (Term.var 0) (Term.var 1))] [dmNeg (Term.var 1)]
      (by decide) p q using 1 <;> ext <;> simp [fdeRule18]

/-- Term-level De Morgan connectives in an arbitrary language `L`. -/
structure DeMorganOps (L : Language.{0, 0}) (P : Type*) where
  /-- Bottom constant term. -/
  bot : L.Term P
  /-- Top constant term. -/
  top : L.Term P
  /-- De Morgan negation constructor. -/
  neg : L.Term P → L.Term P
  /-- Conjunction constructor. -/
  and : L.Term P → L.Term P → L.Term P
  /-- Disjunction constructor. -/
  or : L.Term P → L.Term P → L.Term P

/-- Closure of a truth set `T` on a subformula-closed set `Γ₀` under the De Morgan FDE truth
conditions. -/
structure DeMorganClosed {L : Language.{0, 0}} {P : Type*}
    (ops : DeMorganOps L P) (Γ₀ T : Set (L.Term P)) where
  /-- `⊥` is not in `T`. -/
  bot_not_mem : ops.bot ∉ T
  /-- `∼⊥` is in `T` whenever `⊥ ∈ Γ₀`. -/
  neg_bot_mem : ops.bot ∈ Γ₀ → ops.neg ops.bot ∈ T
  /-- `⊤` is in `T` whenever `⊤ ∈ Γ₀`. -/
  top_mem : ops.top ∈ Γ₀ → ops.top ∈ T
  /-- `∼⊤` is not in `T`. -/
  neg_top_not_mem : ops.neg ops.top ∉ T
  /-- Double negation elimination/introduction inside `Γ₀`. -/
  neg_neg_iff : ∀ {φ}, φ ∈ Γ₀ → ops.neg φ ∈ Γ₀ → (φ ∈ T ↔ ops.neg (ops.neg φ) ∈ T)
  /-- Conjunction truth condition inside `Γ₀`. -/
  and_iff : ∀ {φ ψ}, φ ∈ Γ₀ → ψ ∈ Γ₀ → ops.and φ ψ ∈ Γ₀ → (ops.and φ ψ ∈ T ↔ φ ∈ T ∧ ψ ∈ T)
  /-- Negated conjunction truth condition inside `Γ₀`. -/
  neg_and_iff : ∀ {φ ψ}, φ ∈ Γ₀ → ψ ∈ Γ₀ → ops.and φ ψ ∈ Γ₀ →
    (ops.neg (ops.and φ ψ) ∈ T ↔ ops.neg φ ∈ T ∨ ops.neg ψ ∈ T)
  /-- Disjunction truth condition inside `Γ₀`. -/
  or_iff : ∀ {φ ψ}, φ ∈ Γ₀ → ψ ∈ Γ₀ → ops.or φ ψ ∈ Γ₀ → (ops.or φ ψ ∈ T ↔ φ ∈ T ∨ ψ ∈ T)
  /-- Negated disjunction truth condition inside `Γ₀`. -/
  neg_or_iff : ∀ {φ ψ}, φ ∈ Γ₀ → ψ ∈ Γ₀ → ops.or φ ψ ∈ Γ₀ →
    (ops.neg (ops.or φ ψ) ∈ T ↔ ops.neg φ ∈ T ∧ ops.neg ψ ∈ T)

/-- Any bounded maximal partition of a calculus containing an embedded copy of `fdeCalc p q`
satisfies `DeMorganClosed` on every subformula-closed `Γ₀ ⊆ S` whose negations lie in `S`. -/
theorem mk_deMorganClosed {L : Language.{0, 0}} {P : Type*}
    {R : SetSetCalculus L P} {S : Set (L.Term P)} (bp : BoundedPartition R S)
    {p q : P} (hpq : p ≠ q) (F : deMorganLang →ᴸ L) (ops : DeMorganOps L P)
    (hembed : ∀ r ∈ (fdeCalc p q).schemas, r.mapLanguage F ∈ R.schemas)
    (hF_bot : F.onTerm (dmBot : deMorganLang.Term P) = ops.bot)
    (hF_top : F.onTerm (dmTop : deMorganLang.Term P) = ops.top)
    (hF_neg : ∀ t : deMorganLang.Term P, F.onTerm (dmNeg t) = ops.neg (F.onTerm t))
    (hF_and : ∀ t₁ t₂ : deMorganLang.Term P,
      F.onTerm (dmAnd t₁ t₂) = ops.and (F.onTerm t₁) (F.onTerm t₂))
    (hF_or : ∀ t₁ t₂ : deMorganLang.Term P,
      F.onTerm (dmOr t₁ t₂) = ops.or (F.onTerm t₁) (F.onTerm t₂))
    (hs_bot : ∀ τ : P → L.Term P, ops.bot.subst τ = ops.bot)
    (hs_top : ∀ τ : P → L.Term P, ops.top.subst τ = ops.top)
    (hs_neg : ∀ (φ : L.Term P) (τ : P → L.Term P), (ops.neg φ).subst τ = ops.neg (φ.subst τ))
    (hs_and : ∀ (φ ψ : L.Term P) (τ : P → L.Term P),
      (ops.and φ ψ).subst τ = ops.and (φ.subst τ) (ψ.subst τ))
    (hs_or : ∀ (φ ψ : L.Term P) (τ : P → L.Term P),
      (ops.or φ ψ).subst τ = ops.or (φ.subst τ) (ψ.subst τ))
    {Γ₀ : Set (L.Term P)} (hΓ₀S : Γ₀ ⊆ S)
    (hnegS : ∀ {φ : L.Term P}, φ ∈ Γ₀ → ops.neg φ ∈ S) :
    DeMorganClosed ops Γ₀ bp.T := by
  classical
  let σ₁ : L.Term P → P → L.Term P := fun ψ _ ↦ ψ
  let σ₂ : L.Term P → L.Term P → P → L.Term P := fun ψ₁ ψ₂ x ↦ if x = p then ψ₁ else ψ₂
  have hσ₂_p : ∀ ψ₁ ψ₂, σ₂ ψ₁ ψ₂ p = ψ₁ := fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ₂_q : ∀ ψ₁ ψ₂, σ₂ ψ₁ ψ₂ q = ψ₂ := fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  have hr_mem : ∀ {r}, r ∈ (fdeCalc p q).schemas → r.mapLanguage F ∈ R.schemas :=
    fun hr ↦ hembed _ hr
  refine
    { bot_not_mem := fun hT ↦
        bp.rule_empty (r := fdeRule4.mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ ops.bot)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule4, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_bot, hs_bot]; exact hT)
          (by simp [fdeRule4])
      neg_bot_mem := fun hφ ↦ by
        have h := bp.rule_single (r := fdeRule3.mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ ops.bot)
          (fun γ hγ ↦ by simp [fdeRule3] at hγ)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule3, Set.image_singleton]; rfl)
          (by rw [hF_neg, hF_bot, hs_neg, hs_bot]; exact hnegS hφ)
        rwa [hF_neg, hF_bot, hs_neg, hs_bot] at h
      top_mem := fun hφ ↦ by
        have h := bp.rule_single (r := fdeRule1.mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ ops.top)
          (fun γ hγ ↦ by simp [fdeRule1] at hγ)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule1, Set.image_singleton]; rfl)
          (by rw [hF_top, hs_top]; exact hΓ₀S hφ)
        rwa [hF_top, hs_top] at h
      neg_top_not_mem := fun hT ↦
        bp.rule_empty (r := fdeRule2.mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ ops.top)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule2, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_neg, hF_top, hs_neg, hs_top]; exact hT)
          (by simp [fdeRule2])
      neg_neg_iff := fun {φ} h0 hφ ↦ ⟨fun hT ↦ by
        have h := bp.rule_single (r := (fdeRule5 p).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ φ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule5, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; exact hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule5, Set.image_singleton]; rfl)
          (by rw [hF_neg, hF_neg, hs_neg, hs_neg]; exact hnegS hφ)
        rwa [hF_neg, hF_neg, hs_neg, hs_neg] at h, fun hT ↦ by
        have h := bp.rule_single (r := (fdeRule6 p).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₁ φ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule6, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_neg, hF_neg, hs_neg, hs_neg]; exact hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule6, Set.image_singleton]; rfl)
          (by simpa [σ₁] using hΓ₀S h0)
        simpa [σ₁] using h⟩
      and_iff := fun {φ ψ} h0 h1 hφ ↦ ⟨fun hT ↦ ⟨by
        have h := bp.rule_single (r := (fdeRule7 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule7, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_and]; simpa [hs_and, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule7, Set.image_singleton]; rfl)
          (by simpa [hσ₂_p] using hΓ₀S h0)
        simpa [hσ₂_p] using h, by
        have h := bp.rule_single (r := (fdeRule8 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule8, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_and]; simpa [hs_and, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule8, Set.image_singleton]; rfl)
          (by simpa [hσ₂_q] using hΓ₀S h1)
        simpa [hσ₂_q] using h⟩, fun ⟨hT0, hT1⟩ ↦ by
        have h := bp.rule_single (r := (fdeRule9 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule9, Set.mem_image,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with ⟨_, rfl | rfl, rfl⟩
            · simpa [hσ₂_p] using hT0
            · simpa [hσ₂_q] using hT1)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule9, Set.image_singleton]; rfl)
          (by rw [hF_and]; simpa [hs_and, hσ₂_p, hσ₂_q] using hΓ₀S hφ)
        rw [hF_and] at h; simpa [hs_and, hσ₂_p, hσ₂_q] using h⟩
      neg_and_iff := fun {φ ψ} h0 h1 hφ ↦ ⟨fun hT ↦ by
        have h := bp.rule_pair (r := (fdeRule12 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule12, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_neg, hF_and]; simpa [hs_neg, hs_and, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule12, Set.image_insert_eq,
                Set.image_singleton]; rfl)
          (by rw [hF_neg]; simpa [hs_neg, hσ₂_p] using hnegS h0)
          (by rw [hF_neg]; simpa [hs_neg, hσ₂_q] using hnegS h1)
        rw [hF_neg, hF_neg] at h; simpa [hs_neg, hσ₂_p, hσ₂_q] using h, fun hT ↦ by
        rcases hT with hT0 | hT1
        · have h := bp.rule_single (r := (fdeRule10 p q).mapLanguage F)
            (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
            (fun γ hγ ↦ by
              simp only [SetSetRule.mapLanguage_premises, fdeRule10, Set.image_singleton,
                Set.mem_singleton_iff] at hγ
              subst hγ; rw [hF_neg]; simpa [hs_neg, hσ₂_p] using hT0)
            (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule10, Set.image_singleton]; rfl)
            (by rw [hF_neg, hF_and]; simpa [hs_neg, hs_and, hσ₂_p, hσ₂_q] using hnegS hφ)
          rw [hF_neg, hF_and] at h; simpa [hs_neg, hs_and, hσ₂_p, hσ₂_q] using h
        · have h := bp.rule_single (r := (fdeRule11 p q).mapLanguage F)
            (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
            (fun γ hγ ↦ by
              simp only [SetSetRule.mapLanguage_premises, fdeRule11, Set.image_singleton,
                Set.mem_singleton_iff] at hγ
              subst hγ; rw [hF_neg]; simpa [hs_neg, hσ₂_q] using hT1)
            (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule11, Set.image_singleton]; rfl)
            (by rw [hF_neg, hF_and]; simpa [hs_neg, hs_and, hσ₂_p, hσ₂_q] using hnegS hφ)
          rw [hF_neg, hF_and] at h; simpa [hs_neg, hs_and, hσ₂_p, hσ₂_q] using h⟩
      or_iff := fun {φ ψ} h0 h1 hφ ↦ ⟨fun hT ↦ by
        have h := bp.rule_pair (r := (fdeRule15 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule15, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_or]; simpa [hs_or, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule15, Set.image_insert_eq,
                Set.image_singleton]; rfl)
          (by simpa [hσ₂_p] using hΓ₀S h0) (by simpa [hσ₂_q] using hΓ₀S h1)
        simpa [hσ₂_p, hσ₂_q] using h, fun hT ↦ by
        rcases hT with hT0 | hT1
        · have h := bp.rule_single (r := (fdeRule13 p q).mapLanguage F)
            (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
            (fun γ hγ ↦ by
              simp only [SetSetRule.mapLanguage_premises, fdeRule13, Set.image_singleton,
                Set.mem_singleton_iff] at hγ
              subst hγ; simpa [hσ₂_p] using hT0)
            (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule13, Set.image_singleton]; rfl)
            (by rw [hF_or]; simpa [hs_or, hσ₂_p, hσ₂_q] using hΓ₀S hφ)
          rw [hF_or] at h; simpa [hs_or, hσ₂_p, hσ₂_q] using h
        · have h := bp.rule_single (r := (fdeRule14 p q).mapLanguage F)
            (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
            (fun γ hγ ↦ by
              simp only [SetSetRule.mapLanguage_premises, fdeRule14, Set.image_singleton,
                Set.mem_singleton_iff] at hγ
              subst hγ; simpa [hσ₂_q] using hT1)
            (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule14, Set.image_singleton]; rfl)
            (by rw [hF_or]; simpa [hs_or, hσ₂_p, hσ₂_q] using hΓ₀S hφ)
          rw [hF_or] at h; simpa [hs_or, hσ₂_p, hσ₂_q] using h⟩
      neg_or_iff := fun {φ ψ} h0 h1 hφ ↦ ⟨fun hT ↦ ⟨by
        have h := bp.rule_single (r := (fdeRule17 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule17, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_neg, hF_or]; simpa [hs_neg, hs_or, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule17, Set.image_singleton]; rfl)
          (by rw [hF_neg]; simpa [hs_neg, hσ₂_p] using hnegS h0)
        rw [hF_neg] at h; simpa [hs_neg, hσ₂_p] using h, by
        have h := bp.rule_single (r := (fdeRule18 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule18, Set.image_singleton,
              Set.mem_singleton_iff] at hγ
            subst hγ; rw [hF_neg, hF_or]; simpa [hs_neg, hs_or, hσ₂_p, hσ₂_q] using hT)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule18, Set.image_singleton]; rfl)
          (by rw [hF_neg]; simpa [hs_neg, hσ₂_q] using hnegS h1)
        rw [hF_neg] at h; simpa [hs_neg, hσ₂_q] using h⟩, fun ⟨hT0, hT1⟩ ↦ by
        have h := bp.rule_single (r := (fdeRule16 p q).mapLanguage F)
          (hr_mem (by simp [fdeCalc_def])) (σ₂ φ ψ)
          (fun γ hγ ↦ by
            simp only [SetSetRule.mapLanguage_premises, fdeRule16, Set.mem_image,
              Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
            rcases hγ with ⟨_, rfl | rfl, rfl⟩
            · rw [hF_neg]; simpa [hs_neg, hσ₂_p] using hT0
            · rw [hF_neg]; simpa [hs_neg, hσ₂_q] using hT1)
          (by simp only [SetSetRule.mapLanguage_conclusions, fdeRule16, Set.image_singleton]; rfl)
          (by rw [hF_neg, hF_or]; simpa [hs_neg, hs_or, hσ₂_p, hσ₂_q] using hnegS hφ)
        rw [hF_neg, hF_or] at h; simpa [hs_neg, hs_or, hσ₂_p, hσ₂_q] using h⟩ }

private theorem fdeCalc_sem_implies_bounded {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (deMorganLang.Term P)} (hM : fdeMatrix.setSetRel P Γ Δ) :
    SetSetProvableIn (fdeCalc p q)
      (Term.sepSubtermClosure {Term.var (), dmNeg (Term.var ())} (Γ ∪ Δ)) Γ Δ := by
  classical
  let Θ : Set (deMorganLang.Term Unit) := {Term.var (), dmNeg (Term.var ())}
  let Γ₀ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
  by_contra hnot
  have hΓ₀S : Γ₀ ⊆ S := Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ)
  have hΓS : Γ ⊆ S := (Set.subset_union_left.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S
  have hΔS : Δ ⊆ S := (Set.subset_union_right.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S
  obtain ⟨bp, hΓT, hΔF⟩ := exists_bounded_partition (fdeCalc_isFinitary p q) hΓS hΔS hnot
  have hnegS : ∀ {φ : deMorganLang.Term P}, φ ∈ Γ₀ → dmNeg φ ∈ S := fun {φ} hφ ↦ by
    have happ : (dmNeg (Term.var () : deMorganLang.Term Unit)).applyUnary φ = dmNeg φ := by
      simp only [Term.applyUnary_def, dmNeg_subst]; rfl
    exact Or.inr ⟨dmNeg (Term.var ()), Or.inr rfl, φ, hφ, happ.symm⟩
  have hcl := mk_deMorganClosed bp hpq (LHom.id deMorganLang)
    ⟨dmBot, dmTop, dmNeg, dmAnd, dmOr⟩
    (fun r hr ↦ by simpa [SetSetRule.mapLanguage_def] using hr)
    (by simp [LHom.id_onTerm]) (by simp [LHom.id_onTerm]) (fun _ ↦ by simp [LHom.id_onTerm])
    (fun _ _ ↦ by simp [LHom.id_onTerm]) (fun _ _ ↦ by simp [LHom.id_onTerm])
    dmBot_subst dmTop_subst dmNeg_subst dmAnd_subst dmOr_subst hΓ₀S hnegS
  let val : P → DeMorganDiamond :=
    fun x ↦ ⟨!(decide (dmNeg (Term.var x) ∈ bp.T)), decide (Term.var x ∈ bp.T)⟩
  have hreal : ∀ φ ∈ Γ₀,
      φ.realize val = ⟨!(decide (dmNeg φ ∈ bp.T)), decide (φ ∈ bp.T)⟩ := by
    intro φ hφ
    induction φ with
    | var x => rfl
    | func f ts ih =>
      rename_i n
      match n, f with
      | 0, BLNullOp.bot =>
        have hbot_eq : Term.func (L := deMorganLang) (l := 0) BLNullOp.bot ts = dmBot :=
          congrArg (Term.func (L := deMorganLang) (l := 0) BLNullOp.bot) (Matrix.empty_eq _)
        rw [hbot_eq] at hφ ⊢
        simp only [realize_dmBot, hcl.bot_not_mem, hcl.neg_bot_mem hφ, decide_false, decide_true,
          Bool.not_true]
        decide
      | 0, BLNullOp.top =>
        have htop_eq : Term.func (L := deMorganLang) (l := 0) BLNullOp.top ts = dmTop :=
          congrArg (Term.func (L := deMorganLang) (l := 0) BLNullOp.top) (Matrix.empty_eq _)
        rw [htop_eq] at hφ ⊢
        simp only [realize_dmTop, hcl.top_mem hφ, hcl.neg_top_not_mem, decide_true, decide_false,
          Bool.not_false]
        decide
      | 1, DMUnaryOp.neg =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have hneg_eq : Term.func (L := deMorganLang) (l := 1) DMUnaryOp.neg ts = dmNeg (ts 0) :=
          congrArg (Term.func (L := deMorganLang) (l := 1) DMUnaryOp.neg)
            (funext fun i ↦ by fin_cases i; rfl)
        rw [hneg_eq] at hφ ⊢
        rw [realize_dmNeg, ih 0 h0]
        have hnn : decide (dmNeg (dmNeg (ts 0)) ∈ bp.T) = decide (ts 0 ∈ bp.T) := by
          simp [hcl.neg_neg_iff h0 hφ]
        rw [hnn]
        cases decide (dmNeg (ts 0) ∈ bp.T) <;> cases decide (ts 0 ∈ bp.T) <;> decide
      | 2, BLBinOp.and =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have h1 : ts 1 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl _⟩)) hφ
        have hand_eq : Term.func (L := deMorganLang) (l := 2) BLBinOp.and ts =
            dmAnd (ts 0) (ts 1) :=
          congrArg (Term.func (L := deMorganLang) (l := 2) BLBinOp.and)
            (funext fun i ↦ by fin_cases i <;> rfl)
        rw [hand_eq] at hφ ⊢
        rw [realize_dmAnd, ih 0 h0, ih 1 h1]
        have hand_dec : decide (dmAnd (ts 0) (ts 1) ∈ bp.T) =
            (decide (ts 0 ∈ bp.T) && decide (ts 1 ∈ bp.T)) := by
          by_cases a0 : ts 0 ∈ bp.T <;> by_cases a1 : ts 1 ∈ bp.T <;>
            simp [hcl.and_iff h0 h1 hφ, a0, a1]
        have hnand_dec : decide (dmNeg (dmAnd (ts 0) (ts 1)) ∈ bp.T) =
            (decide (dmNeg (ts 0) ∈ bp.T) || decide (dmNeg (ts 1) ∈ bp.T)) := by
          by_cases b0 : dmNeg (ts 0) ∈ bp.T <;> by_cases b1 : dmNeg (ts 1) ∈ bp.T <;>
            simp [hcl.neg_and_iff h0 h1 hφ, b0, b1]
        rw [hand_dec, hnand_dec]
        cases decide (dmNeg (ts 0) ∈ bp.T) <;> cases decide (dmNeg (ts 1) ∈ bp.T) <;>
          cases decide (ts 0 ∈ bp.T) <;> cases decide (ts 1 ∈ bp.T) <;> decide
      | 2, BLBinOp.or =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have h1 : ts 1 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl _⟩)) hφ
        have hor_eq : Term.func (L := deMorganLang) (l := 2) BLBinOp.or ts =
            dmOr (ts 0) (ts 1) :=
          congrArg (Term.func (L := deMorganLang) (l := 2) BLBinOp.or)
            (funext fun i ↦ by fin_cases i <;> rfl)
        rw [hor_eq] at hφ ⊢
        rw [realize_dmOr, ih 0 h0, ih 1 h1]
        have hor_dec : decide (dmOr (ts 0) (ts 1) ∈ bp.T) =
            (decide (ts 0 ∈ bp.T) || decide (ts 1 ∈ bp.T)) := by
          by_cases a0 : ts 0 ∈ bp.T <;> by_cases a1 : ts 1 ∈ bp.T <;>
            simp [hcl.or_iff h0 h1 hφ, a0, a1]
        have hnor_dec : decide (dmNeg (dmOr (ts 0) (ts 1)) ∈ bp.T) =
            (decide (dmNeg (ts 0) ∈ bp.T) && decide (dmNeg (ts 1) ∈ bp.T)) := by
          by_cases b0 : dmNeg (ts 0) ∈ bp.T <;> by_cases b1 : dmNeg (ts 1) ∈ bp.T <;>
            simp [hcl.neg_or_iff h0 h1 hφ, b0, b1]
        rw [hor_dec, hnor_dec]
        cases decide (dmNeg (ts 0) ∈ bp.T) <;> cases decide (dmNeg (ts 1) ∈ bp.T) <;>
          cases decide (ts 0 ∈ bp.T) <;> cases decide (ts 1 ∈ bp.T) <;> decide
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM val fun γ hγ ↦ by
    have hγ₀ : γ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl hγ)
    rw [hreal γ hγ₀, mem_fdeMatrix_designated_iff]
    exact decide_eq_true (hΓT hγ)
  have hδ₀ : δ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr hδΔ)
  rw [hreal δ hδ₀, mem_fdeMatrix_designated_iff] at hδD
  exact bp.hdisj δ ⟨of_decide_eq_true hδD, hΔF hδΔ⟩

/-- Completeness and $\{p, {\sim}p\}$-analyticity of `fdeCalc p q` (`p ≠ q`) with respect to
`fdeMatrix`. -/
theorem fdeCalc_complete_and_analytic {p q : P} (hpq : p ≠ q) :
    SetSetProvable (fdeCalc p q) = fdeMatrix.setSetRel P ∧
      (fdeCalc p q).IsThetaAnalytic {Term.var (), dmNeg (Term.var ())} := by
  have hsound := fdeCalc_sound p q
  refine ⟨?_, ?_⟩
  · ext Γ Δ
    exact ⟨fun h ↦ SetSetCalculus.sound hsound h, fun h ↦ by
      obtain ⟨d⟩ := fdeCalc_sem_implies_bounded hpq h
      exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩⟩
  · intro Γ Δ hprov
    exact fdeCalc_sem_implies_bounded hpq (SetSetCalculus.sound hsound hprov)

private theorem fdeCalc_step1 {p q : P} {Γ Δ : Set (deMorganLang.Term P)}
    (r : SetSetRule deMorganLang P) (hr : r ∈ (fdeCalc p q).schemas)
    (σ : P → deMorganLang.Term P) (hpre : ∀ γ ∈ r.premises, γ.subst σ ∈ Γ)
    (hconc : ∀ δ ∈ r.conclusions, SetSetDerivIn (fdeCalc p q) Set.univ (insert (δ.subst σ) Γ) Δ) :
    SetSetProvable (fdeCalc p q) Γ Δ :=
  ⟨SetSetDerivIn.step r σ hr hpre (fun _ _ ↦ trivial) hconc⟩

/-- Derivation in `fdeCalc` of `{~(φ ∧ ψ)} ▷ {~φ ∨ ~ψ}` (`p ≠ q`). -/
theorem fdeCalc_deMorgan_and_left {p q : P} (hpq : p ≠ q) (φ ψ : deMorganLang.Term P) :
    SetSetProvable (fdeCalc p q) {dmNeg (dmAnd φ ψ)} {dmOr (dmNeg φ) (dmNeg ψ)} := by
  classical
  let σ : P → deMorganLang.Term P := fun x ↦ if x = p then φ else ψ
  have hσp : σ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσq : σ q = ψ := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  let σ' : P → deMorganLang.Term P := fun x ↦ if x = p then dmNeg φ else dmNeg ψ
  have hσ'p : σ' p = dmNeg φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ'q : σ' q = dmNeg ψ := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  refine fdeCalc_step1 (fdeRule12 p q)
    (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) σ
    (fun γ hγ ↦ by
      simp only [fdeRule12, Set.mem_singleton_iff] at hγ; subst hγ
      simp only [dmNeg_subst, dmAnd_subst, Term.subst, hσp, hσq, Set.mem_singleton_iff])
    fun δ hδ ↦ ?_
  simp only [fdeRule12, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  by_cases hδ1 : δ = dmNeg (Term.var p)
  · subst hδ1
    refine SetSetDerivIn.step (fdeRule13 p q) σ'
      (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (fun γ hγ ↦ by
        simp only [fdeRule13, Set.mem_singleton_iff] at hγ; subst hγ
        simp only [Term.subst, hσ'p, dmNeg_subst, hσp, Set.mem_insert_iff, true_or])
      (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    simp only [fdeRule13, Set.mem_singleton_iff] at hδ'; subst hδ'
    exact SetSetDerivIn.overlap ⟨dmOr (dmNeg φ) (dmNeg ψ),
      by simp only [dmOr_subst, Term.subst, hσ'p, hσ'q, Set.mem_insert_iff, true_or], rfl⟩
  · have hδ2 : δ = dmNeg (Term.var q) := hδ.resolve_left hδ1
    subst hδ2
    refine SetSetDerivIn.step (fdeRule14 p q) σ'
      (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (fun γ hγ ↦ by
        simp only [fdeRule14, Set.mem_singleton_iff] at hγ; subst hγ
        simp only [Term.subst, hσ'q, dmNeg_subst, hσq, Set.mem_insert_iff, true_or])
      (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    simp only [fdeRule14, Set.mem_singleton_iff] at hδ'; subst hδ'
    exact SetSetDerivIn.overlap ⟨dmOr (dmNeg φ) (dmNeg ψ),
      by simp only [dmOr_subst, Term.subst, hσ'p, hσ'q, Set.mem_insert_iff, true_or], rfl⟩

/-- Derivation in `fdeCalc` of `{~φ ∨ ~ψ} ▷ {~(φ ∧ ψ)}` (`p ≠ q`). -/
theorem fdeCalc_deMorgan_and_right {p q : P} (hpq : p ≠ q) (φ ψ : deMorganLang.Term P) :
    SetSetProvable (fdeCalc p q) {dmOr (dmNeg φ) (dmNeg ψ)} {dmNeg (dmAnd φ ψ)} := by
  classical
  let σ : P → deMorganLang.Term P := fun x ↦ if x = p then dmNeg φ else dmNeg ψ
  have hσp : σ p = dmNeg φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσq : σ q = dmNeg ψ := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  let σ' : P → deMorganLang.Term P := fun x ↦ if x = p then φ else ψ
  have hσ'p : σ' p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ'q : σ' q = ψ := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  refine fdeCalc_step1 (fdeRule15 p q)
    (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) σ
    (fun γ hγ ↦ by
      simp only [fdeRule15, Set.mem_singleton_iff] at hγ; subst hγ
      simp only [dmOr_subst, Term.subst, hσp, hσq, Set.mem_singleton_iff])
    fun δ hδ ↦ ?_
  simp only [fdeRule15, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  by_cases hδ1 : δ = Term.var p
  · subst hδ1
    refine SetSetDerivIn.step (fdeRule10 p q) σ'
      (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (fun γ hγ ↦ by
        simp only [fdeRule10, Set.mem_singleton_iff] at hγ; subst hγ
        simp only [dmNeg_subst, Term.subst, hσ'p, hσp, Set.mem_insert_iff, true_or])
      (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    simp only [fdeRule10, Set.mem_singleton_iff] at hδ'; subst hδ'
    exact SetSetDerivIn.overlap ⟨dmNeg (dmAnd φ ψ),
      by simp only [dmNeg_subst, dmAnd_subst, Term.subst, hσ'p, hσ'q, Set.mem_insert_iff, true_or],
      rfl⟩
  · have hδ2 : δ = Term.var q := hδ.resolve_left hδ1
    subst hδ2
    refine SetSetDerivIn.step (fdeRule11 p q) σ'
      (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (fun γ hγ ↦ by
        simp only [fdeRule11, Set.mem_singleton_iff] at hγ; subst hγ
        simp only [dmNeg_subst, Term.subst, hσ'q, hσq, Set.mem_insert_iff, true_or])
      (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    simp only [fdeRule11, Set.mem_singleton_iff] at hδ'; subst hδ'
    exact SetSetDerivIn.overlap ⟨dmNeg (dmAnd φ ψ),
      by simp only [dmNeg_subst, dmAnd_subst, Term.subst, hσ'p, hσ'q, Set.mem_insert_iff, true_or],
      rfl⟩

/-- Derivation in `fdeCalc` of `{φ ∨ ⊥} ▷ {φ, χ}` (`p ≠ q`). -/
theorem fdeCalc_or_bot_left {p q : P} (hpq : p ≠ q) (φ χ : deMorganLang.Term P) :
    SetSetProvable (fdeCalc p q) {dmOr φ dmBot} {φ, χ} := by
  classical
  let σ : P → deMorganLang.Term P := fun x ↦ if x = p then φ else dmBot
  have hσp : σ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσq : σ q = dmBot := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  refine fdeCalc_step1 (fdeRule15 p q)
    (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) σ
    (fun γ hγ ↦ by
      simp only [fdeRule15, Set.mem_singleton_iff] at hγ; subst hγ
      simp only [dmOr_subst, Term.subst, hσp, hσq, Set.mem_singleton_iff])
    fun δ hδ ↦ ?_
  simp only [fdeRule15, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  by_cases hδ1 : δ = Term.var p
  · subst hδ1
    exact SetSetDerivIn.overlap ⟨φ,
      by simp only [Term.subst, hσp, Set.mem_insert_iff, true_or], Or.inl rfl⟩
  · have hδ2 : δ = Term.var q := hδ.resolve_left hδ1
    subst hδ2
    exact SetSetDerivIn.discont fdeRule4 σ
      (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (fun γ hγ ↦ by
        simp only [fdeRule4, Set.mem_singleton_iff] at hγ; subst hγ
        simp only [dmBot_subst, Term.subst, hσq, Set.mem_insert_iff, true_or]) rfl

/-- Derivation in `fdeCalc` of `{φ, χ} ▷ {φ ∨ ⊥}` (`p ≠ q`). -/
theorem fdeCalc_or_bot_right {p q : P} (hpq : p ≠ q) (φ χ : deMorganLang.Term P) :
    SetSetProvable (fdeCalc p q) {φ, χ} {dmOr φ dmBot} := by
  classical
  let σ : P → deMorganLang.Term P := fun x ↦ if x = p then φ else dmBot
  have hσp : σ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσq : σ q = dmBot := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  refine fdeCalc_step1 (fdeRule13 p q)
    (by simp only [fdeCalc_def, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) σ
    (fun γ hγ ↦ by
      simp only [fdeRule13, Set.mem_singleton_iff] at hγ; subst hγ
      simp only [Term.subst, hσp, Set.mem_insert_iff, true_or])
    fun δ hδ ↦ ?_
  simp only [fdeRule13, Set.mem_singleton_iff] at hδ; subst hδ
  exact SetSetDerivIn.overlap ⟨dmOr φ dmBot,
    by simp only [dmOr_subst, Term.subst, hσp, hσq, Set.mem_insert_iff, true_or], rfl⟩

end FDECalculus


end MatrixLogic
