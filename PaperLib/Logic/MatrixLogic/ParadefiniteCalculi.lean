module

public import PaperLib.Logic.MatrixLogic.BelnapCalculus

/-!
# Analytic Set-Set Calculus for Six-Valued Perfect Paradefinite Logic

The 37-rule $\{p, {\sim}p, {\circ}p\}$-analytic $\textsc{Set-Set}$ Hilbert-style calculus
`MatrixLogic.ppCalc` for the six-valued perfect paradefinite matrix `MatrixLogic.ppSixMatrix`,
together with finitariness, soundness, completeness, and analyticity proofs under standard
Lean axioms.

## Main declarations

- `MatrixLogic.ppRule19` through `MatrixLogic.ppRule37`, `MatrixLogic.ppCalc`,
  `MatrixLogic.ppCalc_isFinitary`, `MatrixLogic.ppCalc_sound`,
  `MatrixLogic.ppCalc_complete_and_analytic`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### 6. Analytic Set-Set Calculus for Six-Valued Perfect Paradefinite Logic -/

section PPCalculus

variable {P : Type*}

/-- Rule $\mathsf{r}_{19}$: $\varnothing \triangleright \{{\circ}\bot\}$. -/
@[expose] def ppRule19 : SetSetRule ppLang P := ⟨∅, {ppCons ppBot}⟩

/-- Rule $\mathsf{r}_{20}$: $\varnothing \triangleright \{{\circ}\top\}$. -/
@[expose] def ppRule20 : SetSetRule ppLang P := ⟨∅, {ppCons ppTop}⟩

/-- Rule $\mathsf{r}_{21}$: $\varnothing \triangleright \{{\circ}{\circ}p\}$. -/
@[expose] def ppRule21 (p : P) : SetSetRule ppLang P := ⟨∅, {ppCons (ppCons (Term.var p))}⟩

/-- Rule $\mathsf{r}_{22}$: $\{{\circ}p\} \triangleright \{{\circ}{\sim}p\}$. -/
@[expose] def ppRule22 (p : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p)}, {ppCons (ppNeg (Term.var p))}⟩

/-- Rule $\mathsf{r}_{23}$: $\{{\circ}{\sim}p\} \triangleright \{{\circ}p\}$. -/
@[expose] def ppRule23 (p : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppNeg (Term.var p))}, {ppCons (Term.var p)}⟩

/-- Rule $\mathsf{r}_{24}$: $\{{\circ}p\} \triangleright \{p, {\sim}p\}$. -/
@[expose] def ppRule24 (p : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p)}, {Term.var p, ppNeg (Term.var p)}⟩

/-- Rule $\mathsf{r}_{25}$: $\{{\circ}p, p, {\sim}p\} \triangleright \varnothing$. -/
@[expose] def ppRule25 (p : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p), Term.var p, ppNeg (Term.var p)}, ∅⟩

/-- Rule $\mathsf{r}_{26}$: $\{{\circ}p\} \triangleright \{{\circ}(p \land q), p\}$. -/
@[expose] def ppRule26 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p)}, {ppCons (ppAnd (Term.var p) (Term.var q)), Term.var p}⟩

/-- Rule $\mathsf{r}_{27}$: $\{{\circ}q\} \triangleright \{{\circ}(p \land q), q\}$. -/
@[expose] def ppRule27 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var q)}, {ppCons (ppAnd (Term.var p) (Term.var q)), Term.var q}⟩

/-- Rule $\mathsf{r}_{28}$: $\{{\circ}(p \land q), q\} \triangleright \{{\circ}p\}$. -/
@[expose] def ppRule28 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppAnd (Term.var p) (Term.var q)), Term.var q}, {ppCons (Term.var p)}⟩

/-- Rule $\mathsf{r}_{29}$: $\{{\circ}(p \land q), p\} \triangleright \{{\circ}q\}$. -/
@[expose] def ppRule29 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppAnd (Term.var p) (Term.var q)), Term.var p}, {ppCons (Term.var q)}⟩

/-- Rule $\mathsf{r}_{30}$: $\{{\circ}p, {\circ}q\} \triangleright \{{\circ}(p \land q)\}$. -/
@[expose] def ppRule30 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p), ppCons (Term.var q)}, {ppCons (ppAnd (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{31}$: $\{{\circ}(p \land q)\} \triangleright \{{\circ}p, {\circ}q\}$. -/
@[expose] def ppRule31 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppAnd (Term.var p) (Term.var q))}, {ppCons (Term.var p), ppCons (Term.var q)}⟩

/-- Rule $\mathsf{r}_{32}$: $\{{\circ}p, {\circ}q\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def ppRule32 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p), ppCons (Term.var q)}, {ppCons (ppOr (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{33}$: $\{{\circ}(p \lor q)\} \triangleright \{{\circ}p, {\circ}q\}$. -/
@[expose] def ppRule33 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppOr (Term.var p) (Term.var q))}, {ppCons (Term.var p), ppCons (Term.var q)}⟩

/-- Rule $\mathsf{r}_{34}$: $\{{\circ}p, p\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def ppRule34 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var p), Term.var p}, {ppCons (ppOr (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{35}$: $\{{\circ}q, q\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def ppRule35 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (Term.var q), Term.var q}, {ppCons (ppOr (Term.var p) (Term.var q))}⟩

/-- Rule $\mathsf{r}_{36}$: $\{{\circ}(p \lor q)\} \triangleright \{{\circ}p, q\}$. -/
@[expose] def ppRule36 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppOr (Term.var p) (Term.var q))}, {ppCons (Term.var p), Term.var q}⟩

/-- Rule $\mathsf{r}_{37}$: $\{{\circ}(p \lor q)\} \triangleright \{{\circ}q, p\}$. -/
@[expose] def ppRule37 (p q : P) : SetSetRule ppLang P :=
  ⟨{ppCons (ppOr (Term.var p) (Term.var q))}, {ppCons (Term.var q), Term.var p}⟩

/-- The 37-rule $\{p, {\sim}p, {\circ}p\}$-analytic $\textsc{Set-Set}$ calculus
$\mathsf{R}_{\mathcal{PP}^{\rhd}_{\le}}$ for the six-valued perfect paradefinite matrix
over schema variables `p q : P`. -/
@[expose] def ppCalc (p q : P) : SetSetCalculus ppLang P where
  schemas :=
    (SetSetRule.mapLanguage dmToPP '' (fdeCalc p q).schemas) ∪
      {ppRule19, ppRule20, ppRule21 p, ppRule22 p, ppRule23 p, ppRule24 p, ppRule25 p,
       ppRule26 p q, ppRule27 p q, ppRule28 p q, ppRule29 p q, ppRule30 p q, ppRule31 p q,
       ppRule32 p q, ppRule33 p q, ppRule34 p q, ppRule35 p q, ppRule36 p q, ppRule37 p q}

theorem ppCalc_def (p q : P) :
    ppCalc p q =
      ⟨(SetSetRule.mapLanguage dmToPP '' (fdeCalc p q).schemas) ∪
        {ppRule19, ppRule20, ppRule21 p, ppRule22 p, ppRule23 p, ppRule24 p, ppRule25 p,
         ppRule26 p q, ppRule27 p q, ppRule28 p q, ppRule29 p q, ppRule30 p q, ppRule31 p q,
         ppRule32 p q, ppRule33 p q, ppRule34 p q, ppRule35 p q, ppRule36 p q, ppRule37 p q}⟩ := rfl

@[simp] theorem ppCalc_schemas (p q : P) :
    (ppCalc p q).schemas =
      (SetSetRule.mapLanguage dmToPP '' (fdeCalc p q).schemas) ∪
        {ppRule19, ppRule20, ppRule21 p, ppRule22 p, ppRule23 p, ppRule24 p, ppRule25 p,
         ppRule26 p q, ppRule27 p q, ppRule28 p q, ppRule29 p q, ppRule30 p q, ppRule31 p q,
         ppRule32 p q, ppRule33 p q, ppRule34 p q, ppRule35 p q, ppRule36 p q, ppRule37 p q} := rfl

/-- `ppCalc p q` is finitary. -/
theorem ppCalc_isFinitary (p q : P) : (ppCalc p q).IsFinitary := by
  intro r hr
  rw [ppCalc_def] at hr
  rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
  · obtain ⟨hp, hc⟩ := fdeCalc_isFinitary p q r₀ hr₀
    exact ⟨hp.image _, hc.image _⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact ⟨Set.finite_empty, Set.finite_singleton _⟩
      | exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
      | exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩
      | exact ⟨((Set.finite_singleton _).insert _).insert _, Set.finite_empty⟩
      | exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩

private def sixToDM : Order.ParadefiniteSix → DeMorganDiamond
  | .ef => ⊥ | .f => ⊥ | .n => PaperLib.DeMorganDiamond.atomA
  | .b => PaperLib.DeMorganDiamond.atomB | .t => ⊤ | .et => ⊤

private theorem sixToDM_designated_iff (x : Order.ParadefiniteSix) :
    sixToDM x ∈ fdeMatrix.designated ↔ x ∈ ppSixMatrix.designated := by
  cases x <;>
    simp only [sixToDM, fdeMatrix_designated, ppSixMatrix_designated,
      Order.ParadefiniteSix.mem_upsetB_iff, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    decide

private theorem sixToDM_realize (v : P → Order.ParadefiniteSix) (t : deMorganLang.Term P) :
    sixToDM ((dmToPP.onTerm t).realize v) = t.realize (sixToDM ∘ v) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    rename_i n
    match n, f with
    | 0, BLNullOp.bot => rfl
    | 0, BLNullOp.top => rfl
    | 1, DMUnaryOp.neg =>
      have h0 := ih 0
      change sixToDM (InvolutionLattice.inv ((dmToPP.onTerm (ts 0)).realize v)) =
        InvolutionLattice.inv ((ts 0).realize (sixToDM ∘ v))
      rw [← h0]; cases (dmToPP.onTerm (ts 0)).realize v <;> rfl
    | 2, BLBinOp.and =>
      have h0 := ih 0; have h1 := ih 1
      change sixToDM ((dmToPP.onTerm (ts 0)).realize v ⊓ (dmToPP.onTerm (ts 1)).realize v) =
        (ts 0).realize (sixToDM ∘ v) ⊓ (ts 1).realize (sixToDM ∘ v)
      rw [← h0, ← h1]
      cases (dmToPP.onTerm (ts 0)).realize v <;> cases (dmToPP.onTerm (ts 1)).realize v <;> rfl
    | 2, BLBinOp.or =>
      have h0 := ih 0; have h1 := ih 1
      change sixToDM ((dmToPP.onTerm (ts 0)).realize v ⊔ (dmToPP.onTerm (ts 1)).realize v) =
        (ts 0).realize (sixToDM ∘ v) ⊔ (ts 1).realize (sixToDM ∘ v)
      rw [← h0, ← h1]
      cases (dmToPP.onTerm (ts 0)).realize v <;> cases (dmToPP.onTerm (ts 1)).realize v <;> rfl

private def isPPSixDesig : Order.ParadefiniteSix → Bool
  | .b | .t | .et => true
  | _ => false

private theorem mem_ppSixMatrix_designated_eq (x : Order.ParadefiniteSix) :
    x ∈ ppSixMatrix.designated ↔ isPPSixDesig x = true := by
  cases x <;> simp [isPPSixDesig]

private theorem pp_check2 (prem conc : List (ppLang.Term (Fin 2)))
    (hdec : ∀ a y : Order.ParadefiniteSix,
      (prem.all fun γ ↦ isPPSixDesig (γ.realize ![a, y])) = true →
      (conc.any fun δ ↦ isPPSixDesig (δ.realize ![a, y])) = true)
    (p q : P) :
    ppSixMatrix.setSetRel P
      {γ | ∃ γ₀ ∈ prem, γ = γ₀.subst ![Term.var p, Term.var q]}
      {δ | ∃ δ₀ ∈ conc, δ = δ₀.subst ![Term.var p, Term.var q]} := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  have hsub : (fun a : Fin 2 ↦
      Term.realize v ((![Term.var p, Term.var q] : Fin 2 → ppLang.Term P) a)) = ![v p, v q] :=
    funext fun i ↦ by fin_cases i <;> simp
  have hpre : (prem.all fun γ ↦ isPPSixDesig (γ.realize ![v p, v q])) = true := by
    rw [List.all_eq_true]
    intro γ hγ
    rw [← mem_ppSixMatrix_designated_eq]
    have hvγ := hv (γ.subst ![Term.var p, Term.var q]) ⟨γ, hγ, rfl⟩
    rw [Term.realize_subst, hsub] at hvγ
    exact hvγ
  obtain ⟨δ, hδ, hδD⟩ := List.any_eq_true.mp (hdec (v p) (v q) hpre)
  refine ⟨δ.subst ![Term.var p, Term.var q], ⟨δ, hδ, rfl⟩, ?_⟩
  rw [Term.realize_subst, hsub, mem_ppSixMatrix_designated_eq]
  exact hδD

/-- `ppCalc p q` is sound with respect to `ppSixMatrix`. -/
theorem ppCalc_sound (p q : P) : (ppCalc p q).SoundForMatrix ppSixMatrix := by
  intro r hr
  rw [ppCalc_def] at hr
  rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
  · have h0 := fdeCalc_sound p q r₀ hr₀
    rw [LogicalMatrix.setSetRel_iff] at h0 ⊢
    intro v hv
    obtain ⟨δ, hδ, hδD⟩ := h0 (sixToDM ∘ v) fun γ hγ ↦
      (sixToDM_realize v γ) ▸
        (sixToDM_designated_iff _).mpr (hv (dmToPP.onTerm γ) ⟨γ, hγ, rfl⟩)
    refine ⟨dmToPP.onTerm δ, ⟨δ, hδ, rfl⟩, (sixToDM_designated_iff _).mp ?_⟩
    rw [sixToDM_realize]; exact hδD
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · convert pp_check2 [] [ppCons ppBot] (by decide) p q using 1 <;> ext <;> simp [ppRule19]
    · convert pp_check2 [] [ppCons ppTop] (by decide) p q using 1 <;> ext <;> simp [ppRule20]
    · convert pp_check2 [] [ppCons (ppCons (Term.var 0))] (by decide) p q using 1 <;>
        ext <;> simp [ppRule21]
    · convert pp_check2 [ppCons (Term.var 0)] [ppCons (ppNeg (Term.var 0))]
        (by decide) p q using 1 <;> ext <;> simp [ppRule22]
    · convert pp_check2 [ppCons (ppNeg (Term.var 0))] [ppCons (Term.var 0)]
        (by decide) p q using 1 <;> ext <;> simp [ppRule23]
    · convert pp_check2 [ppCons (Term.var 0)] [Term.var 0, ppNeg (Term.var 0)]
        (by decide) p q using 1 <;> ext <;> simp [ppRule24, or_comm]
    · convert pp_check2 [ppCons (Term.var 0), Term.var 0, ppNeg (Term.var 0)] []
        (by decide) p q using 1 <;> ext <;> simp [ppRule25, or_left_comm, or_comm]
    · convert pp_check2 [ppCons (Term.var 0)]
        [ppCons (ppAnd (Term.var 0) (Term.var 1)), Term.var 0] (by decide) p q using 1 <;>
        ext <;> simp [ppRule26, or_comm]
    · convert pp_check2 [ppCons (Term.var 1)]
        [ppCons (ppAnd (Term.var 0) (Term.var 1)), Term.var 1] (by decide) p q using 1 <;>
        ext <;> simp [ppRule27, or_comm]
    · convert pp_check2 [ppCons (ppAnd (Term.var 0) (Term.var 1)), Term.var 1]
        [ppCons (Term.var 0)] (by decide) p q using 1 <;> ext <;> simp [ppRule28, or_comm]
    · convert pp_check2 [ppCons (ppAnd (Term.var 0) (Term.var 1)), Term.var 0]
        [ppCons (Term.var 1)] (by decide) p q using 1 <;> ext <;> simp [ppRule29, or_comm]
    · convert pp_check2 [ppCons (Term.var 0), ppCons (Term.var 1)]
        [ppCons (ppAnd (Term.var 0) (Term.var 1))] (by decide) p q using 1 <;>
        ext <;> simp [ppRule30, or_comm]
    · convert pp_check2 [ppCons (ppAnd (Term.var 0) (Term.var 1))]
        [ppCons (Term.var 0), ppCons (Term.var 1)] (by decide) p q using 1 <;>
        ext <;> simp [ppRule31, or_comm]
    · convert pp_check2 [ppCons (Term.var 0), ppCons (Term.var 1)]
        [ppCons (ppOr (Term.var 0) (Term.var 1))] (by decide) p q using 1 <;>
        ext <;> simp [ppRule32, or_comm]
    · convert pp_check2 [ppCons (ppOr (Term.var 0) (Term.var 1))]
        [ppCons (Term.var 0), ppCons (Term.var 1)] (by decide) p q using 1 <;>
        ext <;> simp [ppRule33, or_comm]
    · convert pp_check2 [ppCons (Term.var 0), Term.var 0]
        [ppCons (ppOr (Term.var 0) (Term.var 1))] (by decide) p q using 1 <;>
        ext <;> simp [ppRule34, or_comm]
    · convert pp_check2 [ppCons (Term.var 1), Term.var 1]
        [ppCons (ppOr (Term.var 0) (Term.var 1))] (by decide) p q using 1 <;>
        ext <;> simp [ppRule35, or_comm]
    · convert pp_check2 [ppCons (ppOr (Term.var 0) (Term.var 1))]
        [ppCons (Term.var 0), Term.var 1] (by decide) p q using 1 <;>
        ext <;> simp [ppRule36, or_comm]
    · convert pp_check2 [ppCons (ppOr (Term.var 0) (Term.var 1))]
        [ppCons (Term.var 1), Term.var 0] (by decide) p q using 1 <;>
        ext <;> simp [ppRule37, or_comm]

private def decodeSix : Bool → Bool → Bool → Order.ParadefiniteSix
  | true, false, true => .et
  | false, true, true => .ef
  | true, false, false => .t
  | false, true, false => .f
  | true, true, false => .b
  | false, false, false => .n
  | true, true, true => .et
  | false, false, true => .ef

private def validTripleB (a b c : Bool) : Bool := (!c || a || b) && !(c && a && b)

private theorem decodeSix_inv (a b c : Bool) (hv : validTripleB a b c = true) :
    InvolutionLattice.inv (decodeSix a b c) = decodeSix b a c := by
  revert a b c; decide

private theorem decodeSix_cons (a b c : Bool) (hv : validTripleB a b c = true) :
    Order.PerfectParadefiniteAlgebra.cons (decodeSix a b c) = decodeSix c (!c) true := by
  revert a b c; decide

private theorem decodeSix_inf (a0 b0 c0 a1 b1 c1 : Bool)
    (hv0 : validTripleB a0 b0 c0 = true) (hv1 : validTripleB a1 b1 c1 = true) :
    decodeSix a0 b0 c0 ⊓ decodeSix a1 b1 c1 =
      decodeSix (a0 && a1) (b0 || b1) ((c0 && c1) || (c0 && !a0) || (c1 && !a1)) := by
  revert a0 b0 c0 a1 b1 c1; decide

private theorem decodeSix_sup (a0 b0 c0 a1 b1 c1 : Bool)
    (hv0 : validTripleB a0 b0 c0 = true) (hv1 : validTripleB a1 b1 c1 = true) :
    decodeSix a0 b0 c0 ⊔ decodeSix a1 b1 c1 =
      decodeSix (a0 || a1) (b0 && b1) ((c0 && c1) || (c0 && a0) || (c1 && a1)) := by
  revert a0 b0 c0 a1 b1 c1; decide

private theorem ppCalc_sem_implies_bounded {p q : P} (hpq : p ≠ q)
    {Γ Δ : Set (ppLang.Term P)} (hM : ppSixMatrix.setSetRel P Γ Δ) :
    SetSetProvableIn (ppCalc p q)
      (Term.sepSubtermClosure {Term.var (), ppNeg (Term.var ()), ppCons (Term.var ())} (Γ ∪ Δ))
      Γ Δ := by
  classical
  let Θ : Set (ppLang.Term Unit) := {Term.var (), ppNeg (Term.var ()), ppCons (Term.var ())}
  let Γ₀ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
  by_contra hnot
  have hΓ₀S : Γ₀ ⊆ S := Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ)
  have hΓS : Γ ⊆ S := (Set.subset_union_left.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S
  have hΔS : Δ ⊆ S := (Set.subset_union_right.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S
  obtain ⟨bp, hΓT, hΔF⟩ := exists_bounded_partition (ppCalc_isFinitary p q) hΓS hΔS hnot
  have hnegS : ∀ {φ : ppLang.Term P}, φ ∈ Γ₀ → ppNeg φ ∈ S := fun {φ} hφ ↦ by
    have happ : (ppNeg (Term.var () : ppLang.Term Unit)).applyUnary φ = ppNeg φ := by
      simp only [Term.applyUnary_def, ppNeg_subst]; rfl
    exact Or.inr ⟨ppNeg (Term.var ()), Or.inr (Or.inl rfl), φ, hφ, happ.symm⟩
  have hconsS : ∀ {φ : ppLang.Term P}, φ ∈ Γ₀ → ppCons φ ∈ S := fun {φ} hφ ↦ by
    have happ : (ppCons (Term.var () : ppLang.Term Unit)).applyUnary φ = ppCons φ := by
      simp only [Term.applyUnary_def, ppCons_subst]; rfl
    exact Or.inr ⟨ppCons (Term.var ()), Or.inr (Or.inr rfl), φ, hφ, happ.symm⟩
  let σ₁ : ppLang.Term P → P → ppLang.Term P := fun ψ _ ↦ ψ
  let σ₂ : ppLang.Term P → ppLang.Term P → P → ppLang.Term P :=
    fun ψ₁ ψ₂ x ↦ if x = p then ψ₁ else ψ₂
  have hσ₂_p : ∀ ψ₁ ψ₂, σ₂ ψ₁ ψ₂ p = ψ₁ := fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ₂_q : ∀ ψ₁ ψ₂, σ₂ ψ₁ ψ₂ q = ψ₂ := fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  have hcl := mk_deMorganClosed bp hpq dmToPP
    ⟨ppBot, ppTop, ppNeg, ppAnd, ppOr⟩
    (fun r hr ↦ Or.inl ⟨r, hr, rfl⟩)
    dmToPP_onTerm_dmBot dmToPP_onTerm_dmTop dmToPP_onTerm_dmNeg
    dmToPP_onTerm_dmAnd dmToPP_onTerm_dmOr
    ppBot_subst ppTop_subst ppNeg_subst ppAnd_subst ppOr_subst hΓ₀S hnegS
  have hvalid : ∀ {ψ : ppLang.Term P}, ψ ∈ S → ppNeg ψ ∈ S → ppCons ψ ∈ S →
      validTripleB (decide (ψ ∈ bp.T)) (decide (ppNeg ψ ∈ bp.T)) (decide (ppCons ψ ∈ bp.T)) =
        true := by
    intro ψ hψS hnψS hcψS
    have h1 : ppCons ψ ∈ bp.T → ψ ∈ bp.T ∨ ppNeg ψ ∈ bp.T := fun hcT ↦ by
      simpa [σ₁] using bp.rule_pair (r := ppRule24 p) (Or.inr (by simp)) (σ₁ ψ)
        (fun γ hγ ↦ by simp only [ppRule24,
          Set.mem_singleton_iff] at hγ; subst hγ; simpa [σ₁] using hcT)
        rfl (by simpa [σ₁] using hψS) (by simpa [σ₁] using hnψS)
    have h2 : ¬ (ppCons ψ ∈ bp.T ∧ ψ ∈ bp.T ∧ ppNeg ψ ∈ bp.T) := fun ⟨hcT, hψT, hnψT⟩ ↦
      bp.rule_empty (r := ppRule25 p) (Or.inr (by simp)) (σ₁ ψ)
        (fun γ hγ ↦ by
          simp only [ppRule25, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
          rcases hγ with rfl | rfl | rfl
          · simpa [σ₁] using hcT
          · simpa [σ₁] using hψT
          · simpa [σ₁] using hnψT) rfl
    by_cases ha : ψ ∈ bp.T <;> by_cases hb : ppNeg ψ ∈ bp.T <;> by_cases hc : ppCons ψ ∈ bp.T <;>
      simp_all [validTripleB]
  let val : P → Order.ParadefiniteSix :=
    fun x ↦ decodeSix (decide (Term.var x ∈ bp.T)) (decide (ppNeg (Term.var x) ∈ bp.T))
      (decide (ppCons (Term.var x) ∈ bp.T))
  have hreal : ∀ φ ∈ Γ₀,
      φ.realize val =
        decodeSix (decide (φ ∈ bp.T)) (decide (ppNeg φ ∈ bp.T)) (decide (ppCons φ ∈ bp.T)) := by
    intro φ hφ
    induction φ with
    | var x => rfl
    | func f ts ih =>
      rename_i n
      match n, f with
      | 0, BLNullOp.bot =>
        have hbot_eq : Term.func (L := ppLang) (l := 0) BLNullOp.bot ts = ppBot :=
          congrArg (Term.func (L := ppLang) (l := 0) BLNullOp.bot) (Matrix.empty_eq _)
        rw [hbot_eq] at hφ ⊢
        have hcbot_T : ppCons ppBot ∈ bp.T := by
          simpa using bp.rule_single (r := ppRule19) (Or.inr (by simp)) (σ₁ ppBot)
            (fun γ hγ ↦ by simp [ppRule19] at hγ) rfl (by simpa using hconsS hφ)
        simp [hcl.bot_not_mem, hcl.neg_bot_mem hφ, hcbot_T, decodeSix]
      | 0, BLNullOp.top =>
        have htop_eq : Term.func (L := ppLang) (l := 0) BLNullOp.top ts = ppTop :=
          congrArg (Term.func (L := ppLang) (l := 0) BLNullOp.top) (Matrix.empty_eq _)
        rw [htop_eq] at hφ ⊢
        have hctop_T : ppCons ppTop ∈ bp.T := by
          simpa using bp.rule_single (r := ppRule20) (Or.inr (by simp)) (σ₁ ppTop)
            (fun γ hγ ↦ by simp [ppRule20] at hγ) rfl (by simpa using hconsS hφ)
        simp [hcl.top_mem hφ, hcl.neg_top_not_mem, hctop_T, decodeSix]
      | 1, PPUnaryOp.neg =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have hneg_eq : Term.func (L := ppLang) (l := 1) PPUnaryOp.neg ts = ppNeg (ts 0) :=
          congrArg (Term.func (L := ppLang) (l := 1) PPUnaryOp.neg)
            (funext fun i ↦ by fin_cases i; rfl)
        rw [hneg_eq] at hφ ⊢
        have hcn_iff : ppCons (ppNeg (ts 0)) ∈ bp.T ↔ ppCons (ts 0) ∈ bp.T := ⟨fun hT ↦ by
          simpa [σ₁] using bp.rule_single (r := ppRule23 p) (Or.inr (by simp)) (σ₁ (ts 0))
            (fun γ hγ ↦ by simp only [ppRule23,
              Set.mem_singleton_iff] at hγ; subst hγ; simpa [σ₁] using hT)
            rfl (by simpa [σ₁] using hconsS h0), fun hT ↦ by
          simpa [σ₁] using bp.rule_single (r := ppRule22 p) (Or.inr (by simp)) (σ₁ (ts 0))
            (fun γ hγ ↦ by simp only [ppRule22,
              Set.mem_singleton_iff] at hγ; subst hγ; simpa [σ₁] using hT)
            rfl (by simpa [σ₁] using hconsS hφ)⟩
        rw [realize_ppNeg, ih 0 h0,
          decodeSix_inv _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0))]
        have h1 : decide (ppNeg (ppNeg (ts 0)) ∈ bp.T) = decide (ts 0 ∈ bp.T) :=
          decide_eq_decide.mpr (hcl.neg_neg_iff h0 hφ).symm
        have h2 : decide (ppCons (ppNeg (ts 0)) ∈ bp.T) = decide (ppCons (ts 0) ∈ bp.T) :=
          decide_eq_decide.mpr hcn_iff
        rw [h1, h2]
      | 1, PPUnaryOp.cons =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have hcons_eq : Term.func (L := ppLang) (l := 1) PPUnaryOp.cons ts = ppCons (ts 0) :=
          congrArg (Term.func (L := ppLang) (l := 1) PPUnaryOp.cons)
            (funext fun i ↦ by fin_cases i; rfl)
        rw [hcons_eq] at hφ ⊢
        have hcc_T : ppCons (ppCons (ts 0)) ∈ bp.T := by
          simpa [σ₁] using bp.rule_single (r := ppRule21 p) (Or.inr (by simp)) (σ₁ (ts 0))
            (fun γ hγ ↦ by simp [ppRule21] at hγ) rfl (by simpa [σ₁] using hconsS hφ)
        have hvc := hvalid (hΓ₀S hφ) (hnegS hφ) (hconsS hφ)
        have hnc : decide (ppNeg (ppCons (ts 0)) ∈ bp.T) = !decide (ppCons (ts 0) ∈ bp.T) := by
          rw [decide_eq_true hcc_T] at hvc
          by_cases a : ppCons (ts 0) ∈ bp.T <;> by_cases b : ppNeg (ppCons (ts 0)) ∈ bp.T <;>
            simp_all [validTripleB]
        rw [realize_ppCons, ih 0 h0,
          decodeSix_cons _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0)),
          hnc, decide_eq_true hcc_T]
      | 2, BLBinOp.and =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have h1 : ts 1 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl _⟩)) hφ
        have hand_eq : Term.func (L := ppLang) (l := 2) BLBinOp.and ts = ppAnd (ts 0) (ts 1) :=
          congrArg (Term.func (L := ppLang) (l := 2) BLBinOp.and)
            (funext fun i ↦ by fin_cases i <;> rfl)
        rw [hand_eq] at hφ ⊢
        let τ := σ₂ (ts 0) (ts 1)
        have hcand_iff : ppCons (ppAnd (ts 0) (ts 1)) ∈ bp.T ↔
            (ppCons (ts 0) ∈ bp.T ∧ ppCons (ts 1) ∈ bp.T) ∨
              (ppCons (ts 0) ∈ bp.T ∧ ts 0 ∉ bp.T) ∨
              (ppCons (ts 1) ∈ bp.T ∧ ts 1 ∉ bp.T) := by
          constructor
          · intro hT
            have h31 : ppCons (ts 0) ∈ bp.T ∨ ppCons (ts 1) ∈ bp.T := by
              simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule31 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by simp only [ppRule31,
                  Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_p, hσ₂_q] using hT)
                rfl (by simpa [τ, hσ₂_p] using hconsS h0) (by simpa [τ, hσ₂_q] using hconsS h1)
            rcases h31 with hc0 | hc1
            · by_cases ht0 : ts 0 ∈ bp.T
              · have hc1 : ppCons (ts 1) ∈ bp.T := by
                  simpa [τ, hσ₂_q] using bp.rule_single (r := ppRule29 p q)
                    (Or.inr (by simp)) τ
                    (fun γ hγ ↦ by
                      simp only [ppRule29, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                      rcases hγ with rfl | rfl
                      · simpa [τ, hσ₂_p, hσ₂_q] using hT
                      · simpa [τ, hσ₂_p] using ht0)
                    rfl (by simpa [τ, hσ₂_q] using hconsS h1)
                exact Or.inl ⟨hc0, hc1⟩
              · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
            · by_cases ht1 : ts 1 ∈ bp.T
              · have hc0 : ppCons (ts 0) ∈ bp.T := by
                  simpa [τ, hσ₂_p] using bp.rule_single (r := ppRule28 p q)
                    (Or.inr (by simp)) τ
                    (fun γ hγ ↦ by
                      simp only [ppRule28, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                      rcases hγ with rfl | rfl
                      · simpa [τ, hσ₂_p, hσ₂_q] using hT
                      · simpa [τ, hσ₂_q] using ht1)
                    rfl (by simpa [τ, hσ₂_p] using hconsS h0)
                exact Or.inl ⟨hc0, hc1⟩
              · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
          · rintro (⟨hc0, hc1⟩ | ⟨hc0, hnt0⟩ | ⟨hc1, hnt1⟩)
            · simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_single (r := ppRule30 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by
                  simp only [ppRule30, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                  rcases hγ with rfl | rfl
                  · simpa [τ, hσ₂_p] using hc0
                  · simpa [τ, hσ₂_q] using hc1)
                rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
            · have h26 : ppCons (ppAnd (ts 0) (ts 1)) ∈ bp.T ∨ ts 0 ∈ bp.T := by
                simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule26 p q)
                  (Or.inr (by simp)) τ
                  (fun γ hγ ↦ by simp only [ppRule26,
                    Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_p] using hc0)
                  rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
                  (by simpa [τ, hσ₂_p] using hΓ₀S h0)
              exact h26.resolve_right hnt0
            · have h27 : ppCons (ppAnd (ts 0) (ts 1)) ∈ bp.T ∨ ts 1 ∈ bp.T := by
                simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule27 p q)
                  (Or.inr (by simp)) τ
                  (fun γ hγ ↦ by simp only [ppRule27,
                    Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_q] using hc1)
                  rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
                  (by simpa [τ, hσ₂_q] using hΓ₀S h1)
              exact h27.resolve_right hnt1
        rw [realize_ppAnd, ih 0 h0, ih 1 h1,
          decodeSix_inf _ _ _ _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0))
            (hvalid (hΓ₀S h1) (hnegS h1) (hconsS h1))]
        have ha : decide (ppAnd (ts 0) (ts 1) ∈ bp.T) =
            (decide (ts 0 ∈ bp.T) && decide (ts 1 ∈ bp.T)) := by
          by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
            simp [hcl.and_iff h0 h1 hφ, x0, x1]
        have hb : decide (ppNeg (ppAnd (ts 0) (ts 1)) ∈ bp.T) =
            (decide (ppNeg (ts 0) ∈ bp.T) || decide (ppNeg (ts 1) ∈ bp.T)) := by
          by_cases y0 : ppNeg (ts 0) ∈ bp.T <;> by_cases y1 : ppNeg (ts 1) ∈ bp.T <;>
            simp [hcl.neg_and_iff h0 h1 hφ, y0, y1]
        have hc : decide (ppCons (ppAnd (ts 0) (ts 1)) ∈ bp.T) =
            ((decide (ppCons (ts 0) ∈ bp.T) && decide (ppCons (ts 1) ∈ bp.T)) ||
             (decide (ppCons (ts 0) ∈ bp.T) && !decide (ts 0 ∈ bp.T)) ||
             (decide (ppCons (ts 1) ∈ bp.T) && !decide (ts 1 ∈ bp.T))) := by
          by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
            by_cases z0 : ppCons (ts 0) ∈ bp.T <;> by_cases z1 : ppCons (ts 1) ∈ bp.T <;>
            simp [hcand_iff, x0, x1, z0, z1]
        rw [ha, hb, hc]
      | 2, BLBinOp.or =>
        have h0 : ts 0 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)) hφ
        have h1 : ts 1 ∈ Γ₀ := Term.isSubterm_mem_setSubtermClosure
          ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl _⟩)) hφ
        have hor_eq : Term.func (L := ppLang) (l := 2) BLBinOp.or ts = ppOr (ts 0) (ts 1) :=
          congrArg (Term.func (L := ppLang) (l := 2) BLBinOp.or)
            (funext fun i ↦ by fin_cases i <;> rfl)
        rw [hor_eq] at hφ ⊢
        let τ := σ₂ (ts 0) (ts 1)
        have hcor_iff : ppCons (ppOr (ts 0) (ts 1)) ∈ bp.T ↔
            (ppCons (ts 0) ∈ bp.T ∧ ppCons (ts 1) ∈ bp.T) ∨
              (ppCons (ts 0) ∈ bp.T ∧ ts 0 ∈ bp.T) ∨
              (ppCons (ts 1) ∈ bp.T ∧ ts 1 ∈ bp.T) := by
          constructor
          · intro hT
            have h33 : ppCons (ts 0) ∈ bp.T ∨ ppCons (ts 1) ∈ bp.T := by
              simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule33 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by simp only [ppRule33,
                  Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_p, hσ₂_q] using hT)
                rfl (by simpa [τ, hσ₂_p] using hconsS h0) (by simpa [τ, hσ₂_q] using hconsS h1)
            rcases h33 with hc0 | hc1
            · by_cases ht0 : ts 0 ∈ bp.T
              · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
              · have h37 : ppCons (ts 1) ∈ bp.T ∨ ts 0 ∈ bp.T := by
                  simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule37 p q)
                    (Or.inr (by simp)) τ
                    (fun γ hγ ↦ by simp only [ppRule37,
                      Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_p,
                      hσ₂_q] using hT)
                    rfl (by simpa [τ, hσ₂_q] using hconsS h1) (by simpa [τ, hσ₂_p] using hΓ₀S h0)
                exact Or.inl ⟨hc0, h37.resolve_right ht0⟩
            · by_cases ht1 : ts 1 ∈ bp.T
              · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
              · have h36 : ppCons (ts 0) ∈ bp.T ∨ ts 1 ∈ bp.T := by
                  simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_pair (r := ppRule36 p q)
                    (Or.inr (by simp)) τ
                    (fun γ hγ ↦ by simp only [ppRule36,
                      Set.mem_singleton_iff] at hγ; subst hγ; simpa [τ, hσ₂_p,
                      hσ₂_q] using hT)
                    rfl (by simpa [τ, hσ₂_p] using hconsS h0) (by simpa [τ, hσ₂_q] using hΓ₀S h1)
                exact Or.inl ⟨h36.resolve_right ht1, hc1⟩
          · rintro (⟨hc0, hc1⟩ | ⟨hc0, ht0⟩ | ⟨hc1, ht1⟩)
            · simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_single (r := ppRule32 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by
                  simp only [ppRule32, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                  rcases hγ with rfl | rfl
                  · simpa [τ, hσ₂_p] using hc0
                  · simpa [τ, hσ₂_q] using hc1)
                rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
            · simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_single (r := ppRule34 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by
                  simp only [ppRule34, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                  rcases hγ with rfl | rfl
                  · simpa [τ, hσ₂_p] using hc0
                  · simpa [τ, hσ₂_p] using ht0)
                rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
            · simpa [τ, hσ₂_p, hσ₂_q] using bp.rule_single (r := ppRule35 p q)
                (Or.inr (by simp)) τ
                (fun γ hγ ↦ by
                  simp only [ppRule35, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
                  rcases hγ with rfl | rfl
                  · simpa [τ, hσ₂_q] using hc1
                  · simpa [τ, hσ₂_q] using ht1)
                rfl (by simpa [τ, hσ₂_p, hσ₂_q] using hconsS hφ)
        rw [realize_ppOr, ih 0 h0, ih 1 h1,
          decodeSix_sup _ _ _ _ _ _ (hvalid (hΓ₀S h0) (hnegS h0) (hconsS h0))
            (hvalid (hΓ₀S h1) (hnegS h1) (hconsS h1))]
        have ha : decide (ppOr (ts 0) (ts 1) ∈ bp.T) =
            (decide (ts 0 ∈ bp.T) || decide (ts 1 ∈ bp.T)) := by
          by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
            simp [hcl.or_iff h0 h1 hφ, x0, x1]
        have hb : decide (ppNeg (ppOr (ts 0) (ts 1)) ∈ bp.T) =
            (decide (ppNeg (ts 0) ∈ bp.T) && decide (ppNeg (ts 1) ∈ bp.T)) := by
          by_cases y0 : ppNeg (ts 0) ∈ bp.T <;> by_cases y1 : ppNeg (ts 1) ∈ bp.T <;>
            simp [hcl.neg_or_iff h0 h1 hφ, y0, y1]
        have hc : decide (ppCons (ppOr (ts 0) (ts 1)) ∈ bp.T) =
            ((decide (ppCons (ts 0) ∈ bp.T) && decide (ppCons (ts 1) ∈ bp.T)) ||
             (decide (ppCons (ts 0) ∈ bp.T) && decide (ts 0 ∈ bp.T)) ||
             (decide (ppCons (ts 1) ∈ bp.T) && decide (ts 1 ∈ bp.T))) := by
          by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
            by_cases z0 : ppCons (ts 0) ∈ bp.T <;> by_cases z1 : ppCons (ts 1) ∈ bp.T <;>
            simp [hcor_iff, x0, x1, z0, z1]
        rw [ha, hb, hc]
  rw [LogicalMatrix.setSetRel_iff] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM val fun γ hγ ↦ by
    have hγ₀ : γ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl hγ)
    rw [hreal γ hγ₀, mem_ppSixMatrix_designated_iff, decide_eq_true (hΓT hγ)]
    by_cases h2 : ppNeg γ ∈ bp.T <;> by_cases h3 : ppCons γ ∈ bp.T <;> simp [h2, h3, decodeSix]
  have hδ₀ : δ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr hδΔ)
  rw [hreal δ hδ₀, mem_ppSixMatrix_designated_iff] at hδD
  by_cases h1 : δ ∈ bp.T
  · exact bp.hdisj δ ⟨h1, hΔF hδΔ⟩
  · rw [decide_eq_false h1] at hδD
    by_cases h2 : ppNeg δ ∈ bp.T <;> by_cases h3 : ppCons δ ∈ bp.T <;> simp [h2, h3,
      decodeSix] at hδD

/-- Completeness and $\{p, {\sim}p, {\circ}p\}$-analyticity of `ppCalc p q` (`p ≠ q`) with
respect to `ppSixMatrix`. -/
theorem ppCalc_complete_and_analytic {p q : P} (hpq : p ≠ q) :
    SetSetProvable (ppCalc p q) = ppSixMatrix.setSetRel P ∧
      (ppCalc p q).IsThetaAnalytic
        {Term.var (), ppNeg (Term.var ()), ppCons (Term.var ())} := by
  have hsound := ppCalc_sound p q
  refine ⟨?_, ?_⟩
  · ext Γ Δ
    exact ⟨fun h ↦ SetSetCalculus.sound hsound h, fun h ↦ by
      obtain ⟨d⟩ := ppCalc_sem_implies_bounded hpq h
      exact ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩⟩
  · intro Γ Δ hprov
    exact ppCalc_sem_implies_bounded hpq (SetSetCalculus.sound hsound hprov)

end PPCalculus

end MatrixLogic

