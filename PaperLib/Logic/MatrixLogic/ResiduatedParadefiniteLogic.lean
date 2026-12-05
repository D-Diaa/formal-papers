module

public import PaperLib.Logic.MatrixLogic.OrderPreserving
public import PaperLib.Logic.MatrixLogic.LeibnizCongruence
public import PaperLib.Logic.MatrixLogic.ParadefiniteLanguages
public import PaperLib.Logic.MatrixLogic.ClassicLikeImplication

/-!
# Residuated Six-Valued Paradefinite Logic and its Order-Preserving Companion

This module develops the metatheory of the Heyting-expanded six-valued perfect paradefinite
algebra $\mathbf{PP}_6^{\Rightarrow_{\mathrm{H}}}$ (`Order.ParadefiniteSix` equipped with Heyting
implication `⇨`), its designated-filter logic $\langle \mathbf{PP}_6^{\Rightarrow_{\mathrm{H}}},
{\uparrow}b \rangle$, and its order-preserving / prime-filter logic
$\mathcal{PP}^{\Rightarrow_{\mathrm{H}}}_{\le}$:

1. **Heyting expansion $\mathbf{PP}_6^{\Rightarrow_{\mathrm{H}}}$**: `ppSixResImpMatrix`,
   `ppSixResImpTerm`, `ppImpWeakImp`, residuation `ppSixResImp_isResiduated`, the 36-entry Heyting
   table `ppSixResImp_himp_table`, subdirect irreducibility of `ParadefiniteSix` in `ppLang`
   (`ppSixMidCongruence`, `ppSixMidCongruence_nontrivial`, `ppSix_congruence_unique`), simplicity of
   `ParadefiniteSix` in `ppImpLang` (`ppSixResImp_isSimple`), non-term-definability of `⇨` in
   `ppLang` (`not_term_definable_himp_in_ppLang`), failure of `(A1)`
   (`not_satisfiesWeakClassicImpCond_ppSixResImp_upsetB`), and failure of self-extensionality on
   `⟨PP_6, ↑b⟩` (`not_isSelfExtensionalSetSet_ppSixResImp_upsetB`).
2. **Order-preserving and principal-filter logics**: `ppSixResImpPrimeRel`,
   `ppSixResImpPrimeSetFmla`, `ppSixResImpPrincipalRel`, `ppSixResImpProperPrincipalRel`,
   conservative expansion over `ppSixMatrix` (`ppSixResImpPrime_isConservativeExpansion`),
   self-extensionality (`ppSixResImpPrime_isSelfExtensional`), $\textsc{Set-Set}$ implication
   (`ppSixResImpPrime_isSetSetImplication`), failure of classic-like implication
   (`ppSixResImpPrime_not_isClassicLikeImplication`), 3-matrix and 4-matrix reduced
   characterizations (`ppSixResImpPrimeRel_eq_three_matrices`,
   `ppSixResImpPrimeSetFmla_eq_three_matrices`, `ppSixResImpMatrix_isReduced`,
   `ppSixResImpPrincipalRel_eq_four_matrices`, `setSetCompanion_ppSixResImpPrincipalRel`), and
   failure of $\textsc{Set-Set}$ implication on `ppSixResImpPrincipalRel`
   (`ppSixResImpPrincipalRel_not_isSetSetImplication`).

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Order

namespace MatrixLogic

private theorem insert_empty_eq_singleton {α : Type*} (x : α) : insert x (∅ : Set α) = {x} :=
  Set.ext fun _ ↦ by simp

@[simp] private theorem term_var_subst {L : Language.{u, v}} {α β : Type*}
    (x : α) (σ : α → L.Term β) : (Term.var x).subst σ = σ x := rfl

private theorem func0_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 0)
    (ts : Fin 0 → L.Term P) : Term.func f ts = Term.func f ![] :=
  congrArg (Term.func f) (Matrix.empty_eq ts)

private theorem func1_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 1)
    (ts : Fin 1 → L.Term P) : Term.func f ts = Term.func f ![ts 0] :=
  congrArg (Term.func f) (funext (Fin.forall_fin_one.mpr rfl))

private theorem func2_eq {L : Language.{u, v}} {P : Type*} (f : L.Functions 2)
    (ts : Fin 2 → L.Term P) : Term.func f ts = Term.func f ![ts 0, ts 1] :=
  congrArg (Term.func f) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private theorem ppImpTerm_ind {P : Type*} {motive : ppImpLang.Term P → Prop}
    (var : ∀ x, motive (Term.var x)) (bot : motive ppImpBot) (top : motive ppImpTop)
    (neg : ∀ t, motive t → motive (ppImpNeg t)) (cons : ∀ t, motive t → motive (ppImpCons t))
    (and : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpAnd t₀ t₁))
    (or : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpOr t₀ t₁))
    (imp : ∀ t₀ t₁, motive t₀ → motive t₁ → motive (ppImpImp t₀ t₁))
    (t : ppImpLang.Term P) : motive t := by
  induction t with
  | var x => exact var x
  | func f ts ih =>
    rename_i n; revert ts ih; refine match n, f with
    | 0, BLNullOp.bot => fun ts _ ↦ (func0_eq _ ts).symm ▸ bot
    | 0, BLNullOp.top => fun ts _ ↦ (func0_eq _ ts).symm ▸ top
    | 1, PPUnaryOp.neg => fun ts ih ↦ (func1_eq _ ts).symm ▸ neg _ (ih 0)
    | 1, PPUnaryOp.cons => fun ts ih ↦ (func1_eq _ ts).symm ▸ cons _ (ih 0)
    | 2, DMImpBinOp.and => fun ts ih ↦ (func2_eq _ ts).symm ▸ and _ _ (ih 0) (ih 1)
    | 2, DMImpBinOp.or => fun ts ih ↦ (func2_eq _ ts).symm ▸ or _ _ (ih 0) (ih 1)
    | 2, DMImpBinOp.imp => fun ts ih ↦ (func2_eq _ ts).symm ▸ imp _ _ (ih 0) (ih 1)

private theorem ppToPPImp_realize {Q : Type*} (v : Q → ParadefiniteSix) (t : ppLang.Term Q) :
    (ppToPPImp.onTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rename_i n; revert ts ih; refine match n, f with
    | 0, BLNullOp.bot => fun ts _ ↦ by
      rw [show Term.func _ ts = ppBot from func0_eq _ ts, ppToPPImp_onTerm_ppBot,
        realize_ppImpBot, realize_ppBot]
    | 0, BLNullOp.top => fun ts _ ↦ by
      rw [show Term.func _ ts = ppTop from func0_eq _ ts, ppToPPImp_onTerm_ppTop,
        realize_ppImpTop, realize_ppTop]
    | 1, PPUnaryOp.neg => fun ts ih ↦ by
      rw [show Term.func _ ts = ppNeg (ts 0) from func1_eq _ ts, ppToPPImp_onTerm_ppNeg,
        realize_ppImpNeg, realize_ppNeg, ih 0]
    | 1, PPUnaryOp.cons => fun ts ih ↦ by
      rw [show Term.func _ ts = ppCons (ts 0) from func1_eq _ ts, ppToPPImp_onTerm_ppCons,
        realize_ppImpCons, realize_ppCons, ih 0]
    | 2, BLBinOp.and => fun ts ih ↦ by
      rw [show Term.func _ ts = ppAnd (ts 0) (ts 1) from func2_eq _ ts, ppToPPImp_onTerm_ppAnd,
        realize_ppImpAnd, realize_ppAnd, ih 0, ih 1]
    | 2, BLBinOp.or => fun ts ih ↦ by
      rw [show Term.func _ ts = ppOr (ts 0) (ts 1) from func2_eq _ ts, ppToPPImp_onTerm_ppOr,
        realize_ppImpOr, realize_ppOr, ih 0, ih 1]

/-! ### 1. Heyting Expansion of `ParadefiniteSix` and Failure of `(A1)` / Self-Extensionality -/

section HeytingSix

/-- Designated bounded lattice symbols in `ppImpLang`. -/
@[expose] def ppImpLatticeSymbols : BoundedLatticeSymbols ppImpLang where
  andSym := DMImpBinOp.and; orSym := DMImpBinOp.or; topSym := BLNullOp.top; botSym := BLNullOp.bot

/-- Definitional expansion of `ppImpLatticeSymbols`. -/
theorem ppImpLatticeSymbols_def :
    ppImpLatticeSymbols = ⟨DMImpBinOp.and, DMImpBinOp.or, BLNullOp.top, BLNullOp.bot⟩ := rfl

@[simp] theorem ppImpLatticeSymbols_andSym : ppImpLatticeSymbols.andSym = DMImpBinOp.and := rfl

@[simp] theorem ppImpLatticeSymbols_orSym : ppImpLatticeSymbols.orSym = DMImpBinOp.or := rfl

@[simp] theorem ppImpLatticeSymbols_topSym : ppImpLatticeSymbols.topSym = BLNullOp.top := rfl

@[simp] theorem ppImpLatticeSymbols_botSym : ppImpLatticeSymbols.botSym = BLNullOp.bot := rfl

/-- `ParadefiniteSix` is a compatible bounded distributive lattice algebra for
`ppImpLatticeSymbols`. -/
theorem ppImp_isBoundedDistribLatticeAlg :
    IsBoundedDistribLatticeAlg ppImpLang ppImpLatticeSymbols ParadefiniteSix where
  funMap_and _ _ := rfl; funMap_or _ _ := rfl; funMap_top := rfl; funMap_bot := rfl

/-- Binary implication schema `x₀ ⇒ x₁` in `ppImpLang`. -/
@[expose] def ppSixResImpTerm : ppImpLang.Term (Fin 2) := ppImpImp (Term.var 0) (Term.var 1)

/-- Definitional expansion of `ppSixResImpTerm`. -/
theorem ppSixResImpTerm_def : ppSixResImpTerm = ppImpImp (Term.var 0) (Term.var 1) := rfl

/-- Instantiation of `ppSixResImpTerm` at two formulas `φ, ψ`. -/
@[simp, grind =] theorem ppSixResImpTerm_applyBin {P : Type*} (φ ψ : ppImpLang.Term P) :
    ppSixResImpTerm.applyBin φ ψ = ppImpImp φ ψ := by
  simp only [ppSixResImpTerm_def, Term.applyBin_def, ppImpImp_subst, term_var_subst,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Binary disjunction schema `x₀ ∨ x₁` in `ppImpLang`. -/
@[expose] def ppSixResImpOrTerm : ppImpLang.Term (Fin 2) := ppImpOr (Term.var 0) (Term.var 1)

/-- Definitional expansion of `ppSixResImpOrTerm`. -/
theorem ppSixResImpOrTerm_def : ppSixResImpOrTerm = ppImpOr (Term.var 0) (Term.var 1) := rfl

/-- Instantiation of `ppSixResImpOrTerm` at two formulas `φ, ψ`. -/
@[simp, grind =] theorem ppSixResImpOrTerm_applyBin {P : Type*} (φ ψ : ppImpLang.Term P) :
    ppSixResImpOrTerm.applyBin φ ψ = ppImpOr φ ψ := by
  simp only [ppSixResImpOrTerm_def, Term.applyBin_def, ppImpOr_subst, term_var_subst,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Derived possibility connective `∇ φ := φ ∨ ~◦φ` in `ppImpLang`. -/
@[expose] def ppImpNabla {P : Type*} (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  ppImpOr φ (ppImpNeg (ppImpCons φ))

/-- Definitional expansion of `ppImpNabla`. -/
theorem ppImpNabla_def {P : Type*} (φ : ppImpLang.Term P) :
    ppImpNabla φ = ppImpOr φ (ppImpNeg (ppImpCons φ)) := rfl

@[simp] theorem ppImpNabla_subst {P Q : Type*} (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpNabla φ).subst σ = ppImpNabla (φ.subst σ) := by
  simp only [ppImpNabla_def, ppImpOr_subst, ppImpNeg_subst, ppImpCons_subst]

@[simp] theorem realize_ppImpNabla {L : Type*} [PerfectParadefiniteAlgebra L] [HImp L]
    {P : Type*} (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpNabla φ).realize v = PerfectParadefiniteAlgebra.nablaOfCons (φ.realize v) := by
  rw [ppImpNabla_def, realize_ppImpOr, realize_ppImpNeg, realize_ppImpCons,
    PerfectParadefiniteAlgebra.nablaOfCons_def]

/-- Derived necessity connective `Δ φ := φ ∧ ◦φ` in `ppImpLang`. -/
@[expose] def ppImpDelta {P : Type*} (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  ppImpAnd φ (ppImpCons φ)

/-- Definitional expansion of `ppImpDelta`. -/
theorem ppImpDelta_def {P : Type*} (φ : ppImpLang.Term P) :
    ppImpDelta φ = ppImpAnd φ (ppImpCons φ) := rfl

@[simp] theorem ppImpDelta_subst {P Q : Type*} (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpDelta φ).subst σ = ppImpDelta (φ.subst σ) := by
  simp only [ppImpDelta_def, ppImpAnd_subst, ppImpCons_subst]

@[simp] theorem realize_ppImpDelta {L : Type*} [PerfectParadefiniteAlgebra L] [HImp L]
    {P : Type*} (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpDelta φ).realize v = PerfectParadefiniteAlgebra.delta (φ.realize v) := by
  rw [ppImpDelta_def, realize_ppImpAnd, realize_ppImpCons, PerfectParadefiniteAlgebra.delta_def]

/-- Derived Monteiro weak implication `φ ⇒_W ψ := (~φ ∨ ~◦φ) ∨ ψ` in `ppImpLang`. -/
@[expose] def ppImpWeakImp {P : Type*} (φ ψ : ppImpLang.Term P) : ppImpLang.Term P :=
  ppImpOr (ppImpOr (ppImpNeg φ) (ppImpNeg (ppImpCons φ))) ψ

/-- Definitional expansion of `ppImpWeakImp`. -/
theorem ppImpWeakImp_def {P : Type*} (φ ψ : ppImpLang.Term P) :
    ppImpWeakImp φ ψ = ppImpOr (ppImpOr (ppImpNeg φ) (ppImpNeg (ppImpCons φ))) ψ := rfl

/-- Substitution distributes over `ppImpWeakImp`. -/
@[simp] theorem ppImpWeakImp_subst {P Q : Type*} (φ ψ : ppImpLang.Term P)
    (σ : P → ppImpLang.Term Q) :
    (ppImpWeakImp φ ψ).subst σ = ppImpWeakImp (φ.subst σ) (ψ.subst σ) := by
  simp only [ppImpWeakImp_def, ppImpOr_subst, ppImpNeg_subst, ppImpCons_subst]

/-- Evaluation of `ppImpWeakImp φ ψ` in any `PerfectParadefiniteAlgebra` with `HImp`. -/
@[simp] theorem realize_ppImpWeakImp {L : Type*} [PerfectParadefiniteAlgebra L] [HImp L]
    {P : Type*} (φ ψ : ppImpLang.Term P) (v : P → L) :
    (ppImpWeakImp φ ψ).realize v =
      (InvolutionLattice.inv (φ.realize v) ⊔
        InvolutionLattice.inv (PerfectParadefiniteAlgebra.cons (φ.realize v))) ⊔
        ψ.realize v := by
  rw [ppImpWeakImp_def, realize_ppImpOr, realize_ppImpOr, realize_ppImpNeg, realize_ppImpNeg,
    realize_ppImpCons]

/-- The Heyting-expanded six-valued logical matrix `⟨PP_6^⇒, D⟩` over `ppImpLang`. -/
@[expose] def ppSixResImpMatrix (D : Set ParadefiniteSix) :
    LogicalMatrix ppImpLang ParadefiniteSix := ⟨D⟩

/-- Definitional expansion of `ppSixResImpMatrix`. -/
theorem ppSixResImpMatrix_def (D : Set ParadefiniteSix) : ppSixResImpMatrix D = ⟨D⟩ := rfl

/-- Designated set of `ppSixResImpMatrix D`. -/
@[simp, grind =] theorem ppSixResImpMatrix_designated (D : Set ParadefiniteSix) :
    (ppSixResImpMatrix D).designated = D := rfl

/-- The implication symbol `DMImpBinOp.imp` is residuated with meet on `ParadefiniteSix`. -/
theorem ppSixResImp_isResiduated : IsResiduatedImp ppImpLang DMImpBinOp.imp ParadefiniteSix :=
  fun _ _ _ ↦ le_himp_iff.symm

/-- Complete 36-entry Cayley table of Heyting implication `⇨` in `ParadefiniteSix`. -/
theorem ppSixResImp_himp_table :
    (∀ y : ParadefiniteSix,
      @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.ef, y] = .et) ∧
    (@Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .ef] = .ef ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .f] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .n] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .b] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .t] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.f, .et] = .et) ∧
    (@Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .ef] = .ef ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .f] = .b ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .n] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .b] = .b ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .t] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.n, .et] = .et) ∧
    (@Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .ef] = .ef ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .f] = .n ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .n] = .n ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .b] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .t] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.b, .et] = .et) ∧
    (@Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .ef] = .ef ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .f] = .f ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .n] = .n ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .b] = .b ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .t] = .et ∧
     @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.t, .et] = .et) ∧
    (∀ y : ParadefiniteSix,
      @Structure.funMap ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp ![.et, y] = y) := by
  decide

private def midCongRel (x y : Order.ParadefiniteSix) : Prop :=
  x = y ∨ (x ≠ .ef ∧ x ≠ .et ∧ y ≠ .ef ∧ y ≠ .et)

private theorem midCongRel_neg (x y : Order.ParadefiniteSix) (h : midCongRel x y) :
    midCongRel (InvolutionLattice.inv x) (InvolutionLattice.inv y) := by
  rcases h with rfl | ⟨h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · right; cases x <;> cases y <;> simp_all

private theorem midCongRel_cons (x y : Order.ParadefiniteSix) (h : midCongRel x y) :
    midCongRel (PerfectParadefiniteAlgebra.cons x) (PerfectParadefiniteAlgebra.cons y) := by
  rcases h with rfl | ⟨h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · left; cases x <;> cases y <;> simp_all

private theorem midCongRel_inf (x₁ y₁ x₂ y₂ : Order.ParadefiniteSix)
    (h₁ : midCongRel x₁ y₁) (h₂ : midCongRel x₂ y₂) :
    midCongRel (x₁ ⊓ x₂) (y₁ ⊓ y₂) := by
  rcases h₁ with rfl | ⟨hx1, hx2, hy1, hy2⟩ <;> rcases h₂ with rfl | ⟨hx3, hx4, hy3, hy4⟩
  · exact Or.inl rfl
  · cases x₁ <;> cases x₂ <;> cases y₂ <;> simp_all [midCongRel]
  · cases x₁ <;> cases y₁ <;> cases x₂ <;> simp_all [midCongRel]
  · right; cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all

private theorem midCongRel_sup (x₁ y₁ x₂ y₂ : Order.ParadefiniteSix)
    (h₁ : midCongRel x₁ y₁) (h₂ : midCongRel x₂ y₂) :
    midCongRel (x₁ ⊔ x₂) (y₁ ⊔ y₂) := by
  rcases h₁ with rfl | ⟨hx1, hx2, hy1, hy2⟩ <;> rcases h₂ with rfl | ⟨hx3, hx4, hy3, hy4⟩
  · exact Or.inl rfl
  · cases x₁ <;> cases x₂ <;> cases y₂ <;> simp_all [midCongRel]
  · cases x₁ <;> cases y₁ <;> cases x₂ <;> simp_all [midCongRel]
  · right; cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all

/-- The unique nontrivial proper congruence on `ParadefiniteSix` in `ppLang`, identifying
`{.f, .n, .b, .t}` and keeping `{.ef}` and `{.et}` singleton. -/
@[expose] def ppSixMidCongruence : ppLang.Congruence Order.ParadefiniteSix where
  toSetoid :=
    { r := fun x y ↦ x = y ∨ (x ≠ .ef ∧ x ≠ .et ∧ y ≠ .ef ∧ y ≠ .et)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
            (fun ⟨h1, h2, h3, h4⟩ ↦ Or.inr ⟨h3, h4, h1, h2⟩)
          trans := fun h₁ h₂ ↦ match h₁, h₂ with
            | Or.inl h, _ => h ▸ h₂
            | _, Or.inl h => h ▸ h₁
            | Or.inr ⟨h1, h2, _, _⟩, Or.inr ⟨_, _, h3, h4⟩ => Or.inr ⟨h1, h2, h3, h4⟩ } }
  fun_equiv' := by
    intro n f x y h
    match n, f with
    | 0, BLNullOp.bot => exact Or.inl rfl
    | 0, BLNullOp.top => exact Or.inl rfl
    | 1, PPUnaryOp.neg => exact midCongRel_neg (x 0) (y 0) (h 0)
    | 1, PPUnaryOp.cons => exact midCongRel_cons (x 0) (y 0) (h 0)
    | 2, BLBinOp.and => exact midCongRel_inf (x 0) (y 0) (x 1) (y 1) (h 0) (h 1)
    | 2, BLBinOp.or => exact midCongRel_sup (x 0) (y 0) (x 1) (y 1) (h 0) (h 1)

/-- Relation characterization of `ppSixMidCongruence`. -/
@[simp, grind =] theorem ppSixMidCongruence_rel (x y : Order.ParadefiniteSix) :
    ppSixMidCongruence x y ↔ x = y ∨ (x ≠ .ef ∧ x ≠ .et ∧ y ≠ .ef ∧ y ≠ .et) := Iff.rfl

/-- `ppSixMidCongruence` is neither `⊥` nor `⊤`. -/
theorem ppSixMidCongruence_nontrivial :
    ppSixMidCongruence ≠ ⊥ ∧ ppSixMidCongruence ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfn : ppSixMidCongruence .f .n := (ppSixMidCongruence_rel .f .n).mpr (by decide)
    rw [h, Congruence.bot_rel] at hfn; exact absurd hfn (by decide)
  · have hef : (⊤ : ppLang.Congruence Order.ParadefiniteSix) .ef .f := trivial
    rw [← h, ppSixMidCongruence_rel] at hef; exact absurd hef (by decide)

private theorem ppCong_neg {c : ppLang.Congruence ParadefiniteSix} {x y : ParadefiniteSix}
    (h : c x y) : c (InvolutionLattice.inv x) (InvolutionLattice.inv y) :=
  c.fun_equiv (n := 1) (f := (PPUnaryOp.neg : ppLang.Functions 1))
    (x := ![x]) (y := ![y]) (Fin.forall_fin_one.mpr h)

private theorem ppCong_cons {c : ppLang.Congruence ParadefiniteSix} {x y : ParadefiniteSix}
    (h : c x y) : c (PerfectParadefiniteAlgebra.cons x) (PerfectParadefiniteAlgebra.cons y) :=
  c.fun_equiv (n := 1) (f := (PPUnaryOp.cons : ppLang.Functions 1))
    (x := ![x]) (y := ![y]) (Fin.forall_fin_one.mpr h)

private theorem ppCong_inf {c : ppLang.Congruence ParadefiniteSix}
    {x₁ y₁ x₂ y₂ : ParadefiniteSix} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ ⊓ x₂) (y₁ ⊓ y₂) :=
  c.fun_equiv (n := 2) (f := (BLBinOp.and : ppLang.Functions 2))
    (x := ![x₁, x₂]) (y := ![y₁, y₂]) (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

private theorem ppCong_sup {c : ppLang.Congruence ParadefiniteSix}
    {x₁ y₁ x₂ y₂ : ParadefiniteSix} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ ⊔ x₂) (y₁ ⊔ y₂) :=
  c.fun_equiv (n := 2) (f := (BLBinOp.or : ppLang.Functions 2))
    (x := ![x₁, x₂]) (y := ![y₁, y₂]) (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

/-- `ParadefiniteSix` is subdirectly irreducible in `ppLang`: every `ppLang`-congruence on
`ParadefiniteSix` equals `⊥`, `⊤`, or `ppSixMidCongruence`. -/
theorem ppSix_congruence_unique (c : ppLang.Congruence Order.ParadefiniteSix) :
    c = ⊥ ∨ c = ⊤ ∨ c = ppSixMidCongruence := by
  classical
  by_cases hef_et : c .ef .et
  · right; left; ext x y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : c x .et := by simpa using ppCong_sup hef_et (c.refl x)
    have hy : c y .et := by simpa using ppCong_sup hef_et (c.refl y)
    exact c.trans hx (c.symm hy)
  · have h_ef : ∀ {y : ParadefiniteSix}, y ≠ .ef → ¬ c .ef y := by
      intro y hy h; cases y with
      | ef => exact absurd rfl hy
      | et => exact hef_et h
      | f | n | b | t => exact hef_et (c.symm (by simpa using ppCong_cons h))
    have h_et : ∀ {y : ParadefiniteSix}, y ≠ .et → ¬ c .et y := by
      intro y hy h; have h' := ppCong_neg h
      simp only [ParadefiniteSix.inv_et] at h'
      exact h_ef (by cases y <;> simp_all) h'
    have hef' : ∀ {y : ParadefiniteSix}, c .ef y → y ≠ .ef → False := fun h hy ↦ h_ef hy h
    have het' : ∀ {y : ParadefiniteSix}, c .et y → y ≠ .et → False := fun h hy ↦ h_et hy h
    by_cases hft : c .f .t
    · right; right
      have hfn : c .f .n := by simpa using ppCong_inf hft (c.refl .n)
      have hfb : c .f .b := by simpa using ppCong_inf hft (c.refl .b)
      ext x y; rw [ppSixMidCongruence_rel]; constructor
      · intro hxy
        cases x <;> cases y <;> first
          | exact Or.inl rfl
          | exact Or.inr (by decide)
          | exact False.elim (hef' hxy (by decide))
          | exact False.elim (hef' (c.symm hxy) (by decide))
          | exact False.elim (het' hxy (by decide))
          | exact False.elim (het' (c.symm hxy) (by decide))
      · intro hmid
        rcases hmid with rfl | ⟨hx1, hx2, hy1, hy2⟩
        · exact c.refl _
        · have hxf : c x .f := by
            cases x with
            | ef => exact absurd rfl hx1
            | et => exact absurd rfl hx2
            | f => exact c.refl .f
            | n => exact c.symm hfn
            | b => exact c.symm hfb
            | t => exact c.symm hft
          have hfy : c .f y := by
            cases y with
            | ef => exact absurd rfl hy1
            | et => exact absurd rfl hy2
            | f => exact c.refl .f
            | n => exact hfn
            | b => exact hfb
            | t => exact hft
          exact c.trans hxf hfy
    · left; ext x y; rw [Congruence.bot_rel]; refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ c.refl x⟩
      have hft_of_fn : c .f .n → False := fun h ↦
        hft (c.trans h (c.symm (by simpa using ppCong_neg h)))
      have hft_of_fb : c .f .b → False := fun h ↦
        hft (c.trans h (c.symm (by simpa using ppCong_neg h)))
      have hft_of_nb : c .n .b → False := fun h ↦
        hft_of_fn (c.symm (by simpa using ppCong_inf h (c.refl .n)))
      have hft_of_tn : c .t .n → False := fun h ↦ hft_of_fn (by simpa using ppCong_neg h)
      have hft_of_tb : c .t .b → False := fun h ↦ hft_of_fb (by simpa using ppCong_neg h)
      cases x <;> cases y <;> first
        | rfl
        | exact False.elim (hef' hxy (by decide))
        | exact False.elim (hef' (c.symm hxy) (by decide))
        | exact False.elim (het' hxy (by decide))
        | exact False.elim (het' (c.symm hxy) (by decide))
        | exact absurd hxy hft
        | exact absurd (c.symm hxy) hft
        | exact absurd hxy hft_of_fn
        | exact absurd (c.symm hxy) hft_of_fn
        | exact absurd hxy hft_of_fb
        | exact absurd (c.symm hxy) hft_of_fb
        | exact absurd hxy hft_of_nb
        | exact absurd (c.symm hxy) hft_of_nb
        | exact absurd hxy hft_of_tn
        | exact absurd (c.symm hxy) hft_of_tn
        | exact absurd hxy hft_of_tb
        | exact absurd (c.symm hxy) hft_of_tb

/-- `ParadefiniteSix` expanded with Heyting implication (`ppImpLang`) is simple: every
`ppImpLang`-congruence on `ParadefiniteSix` is either `⊥` or `⊤`. -/
theorem ppSixResImp_isSimple :
    ∀ c : ppImpLang.Congruence Order.ParadefiniteSix, c = ⊥ ∨ c = ⊤ := by
  intro c
  let c₀ : ppLang.Congruence Order.ParadefiniteSix :=
    { toSetoid := c.toSetoid
      fun_equiv' := by
        intro n f x y h
        match n, f with
        | 0, BLNullOp.bot => exact c.fun_equiv (n := 0) BLNullOp.bot h
        | 0, BLNullOp.top => exact c.fun_equiv (n := 0) BLNullOp.top h
        | 1, PPUnaryOp.neg => exact c.fun_equiv (n := 1) PPUnaryOp.neg h
        | 1, PPUnaryOp.cons => exact c.fun_equiv (n := 1) PPUnaryOp.cons h
        | 2, BLBinOp.and => exact c.fun_equiv (n := 2) DMImpBinOp.and h
        | 2, BLBinOp.or => exact c.fun_equiv (n := 2) DMImpBinOp.or h }
  rcases ppSix_congruence_unique c₀ with hbot | htop | hmid
  · left; ext x y; exact iff_of_eq (congrFun (DFunLike.congr_fun hbot x) y)
  · right; ext x y; exact iff_of_eq (congrFun (DFunLike.congr_fun htop x) y)
  · exfalso
    have hbn : c .b .n := by
      change c₀ .b .n; rw [hmid, ppSixMidCongruence_rel]; decide
    have himp : c (.b ⇨ .b) (.b ⇨ .n) :=
      c.fun_equiv (n := 2) (f := (DMImpBinOp.imp : ppImpLang.Functions 2))
        (x := ![.b, .b]) (y := ![.b, .n]) (Fin.forall_fin_two.mpr ⟨c.refl .b, hbn⟩)
    rw [ParadefiniteSix.himp_b_b, ParadefiniteSix.himp_b_n] at himp
    have het_n : c₀ .et .n := himp
    rw [hmid, ppSixMidCongruence_rel] at het_n
    exact absurd het_n (by decide)

private theorem perfectHom_realize_ppLang {B : Type*} [Order.PerfectParadefiniteAlgebra B]
    (h : PerfectParadefiniteHom ParadefiniteSix B) {P : Type*} (t : ppLang.Term P)
    (v : P → ParadefiniteSix) : h (t.realize v) = t.realize (h ∘ v) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rename_i n; revert ts ih; refine match n, f with
    | 0, BLNullOp.bot => fun ts _ ↦ by
      rw [show Term.func _ ts = ppBot from func0_eq _ ts, realize_ppBot, realize_ppBot, map_bot]
    | 0, BLNullOp.top => fun ts _ ↦ by
      rw [show Term.func _ ts = ppTop from func0_eq _ ts, realize_ppTop, realize_ppTop, map_top]
    | 1, PPUnaryOp.neg => fun ts ih ↦ by
      rw [show Term.func _ ts = ppNeg (ts 0) from func1_eq _ ts, realize_ppNeg, realize_ppNeg,
        PerfectParadefiniteHom.map_inv, ih 0]
    | 1, PPUnaryOp.cons => fun ts ih ↦ by
      rw [show Term.func _ ts = ppCons (ts 0) from func1_eq _ ts, realize_ppCons, realize_ppCons,
        PerfectParadefiniteHom.map_cons, ih 0]
    | 2, BLBinOp.and => fun ts ih ↦ by
      rw [show Term.func _ ts = ppAnd (ts 0) (ts 1) from func2_eq _ ts, realize_ppAnd,
        realize_ppAnd, map_inf, ih 0, ih 1]
    | 2, BLBinOp.or => fun ts ih ↦ by
      rw [show Term.func _ ts = ppOr (ts 0) (ts 1) from func2_eq _ ts, realize_ppOr,
        realize_ppOr, map_sup, ih 0, ih 1]

/-- Every binary `ppLang`-term `t` satisfies `toThree (t.realize ![.b, .b]) =
toThree (t.realize ![.b, .n])`. -/
theorem ppLang_realize_toThree_pair_eq (t : ppLang.Term (Fin 2)) :
    ParadefiniteSix.toThree (t.realize ![.b, .b]) =
      ParadefiniteSix.toThree (t.realize ![.b, .n]) := by
  rw [perfectHom_realize_ppLang ParadefiniteSix.toThree,
    perfectHom_realize_ppLang ParadefiniteSix.toThree]
  congr 1; funext i; fin_cases i <;> simp [ParadefiniteSix.toThree_b, ParadefiniteSix.toThree_n]

/-- Heyting implication `⇨` is not term-definable in the implication-free language `ppLang`. -/
theorem not_term_definable_himp_in_ppLang :
    ¬ ∃ t : ppLang.Term (Fin 2), ∀ x y : ParadefiniteSix, t.realize ![x, y] = x ⇨ y := by
  rintro ⟨t, ht⟩; have heq := ppLang_realize_toThree_pair_eq t
  rw [ht .b .b, ht .b .n, ParadefiniteSix.himp_b_b, ParadefiniteSix.himp_b_n,
    ParadefiniteSix.toThree_et, ParadefiniteSix.toThree_n] at heq; exact absurd heq (by decide)

/-- Condition `(A1)` (`SatisfiesWeakClassicImpCond`) fails on
`⟨PP_6^⇒, ↑b⟩`, witnessed by `(.f, .ef)`. -/
theorem not_satisfiesWeakClassicImpCond_ppSixResImp_upsetB :
    ¬ @PNMatrix.SatisfiesWeakClassicImpCond ppImpLang ParadefiniteSix
        (MultiStructure.ofStructure ppImpLang ParadefiniteSix) _
        (PNMatrix.ofLogicalMatrix (ppSixResImpMatrix ParadefiniteSix.upsetB))
        DMImpBinOp.imp := by
  intro hweak
  have h := (@PNMatrix.satisfiesWeakClassicImpCond_iff ppImpLang ParadefiniteSix
    (MultiStructure.ofStructure ppImpLang ParadefiniteSix) _
    (PNMatrix.ofLogicalMatrix (ppSixResImpMatrix ParadefiniteSix.upsetB))
    DMImpBinOp.imp).mp hweak .f .ef
  rw [@MultiStructure.multiFunMap_ofStructure ppImpLang ParadefiniteSix _ 2 DMImpBinOp.imp,
    PNMatrix.designated_ofLogicalMatrix, ppSixResImpMatrix_designated,
    Set.singleton_subset_iff] at h
  change (.f ⇨ .ef) ∈ ParadefiniteSix.upsetB ↔ _ at h
  rw [ParadefiniteSix.himp_f_ef, ParadefiniteSix.mem_upsetB_iff,
    ParadefiniteSix.mem_upsetB_iff] at h
  exact absurd (h.mpr (Or.inl (by decide))) (by decide)

private theorem isSelfExtensionalSetSet_applyUnary {L : Language.{u, v}} {P : Type*}
    {R : SetSetRelation L P} (hself : IsSelfExtensionalSetSet R) (θ : L.Term Unit)
    {φ ψ : L.Term P} (heqv : logEquivSetSet R φ ψ) :
    logEquivSetSet R (θ.applyUnary φ) (θ.applyUnary ψ) := by
  induction θ with
  | var u => cases u; simpa only [Term.applyUnary_var] using heqv
  | func f ts ih =>
    simp only [Term.applyUnary_func]; exact (isSelfExtensionalSetSet_iff R).mp hself f _ _ ih

private theorem himp_not_upsetB (x y : ParadefiniteSix) :
    InvolutionLattice.inv (x ⇨ y) ⊓ InvolutionLattice.inv (y ⇨ x) ∉ ParadefiniteSix.upsetB := by
  rw [ParadefiniteSix.mem_upsetB_iff]; cases x <;> cases y <;> decide

/-- Self-extensionality fails for the $\textsc{Set-Set}$ consequence relation of
`⟨PP_6^⇒, ↑b⟩`: `~(p ⇒ q) ∧ ~(q ⇒ p)` and `⊥` are logically equivalent, whereas their
`∇`-images fail equivalence under `v(p) = .b, v(q) = .n`. -/
theorem not_isSelfExtensionalSetSet_ppSixResImp_upsetB {P : Type*} [Nontrivial P] :
    ¬ IsSelfExtensionalSetSet ((ppSixResImpMatrix ParadefiniteSix.upsetB).setSetRel P) := by
  intro hself; obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let M := ppSixResImpMatrix ParadefiniteSix.upsetB
  let φ : ppImpLang.Term P := ppImpAnd (ppImpNeg (ppImpImp (Term.var p) (Term.var q)))
    (ppImpNeg (ppImpImp (Term.var q) (Term.var p)))
  have heqv : logEquivSetSet (M.setSetRel P) φ ppImpBot := by
    rw [logEquivSetSet_iff, LogicalMatrix.setSetRel_iff, LogicalMatrix.setSetRel_iff]
    refine ⟨fun v hv ↦ False.elim (himp_not_upsetB (v p) (v q) ?_), fun v hv ↦ False.elim ?_⟩
    · simpa only [M, φ, realize_ppImpAnd, realize_ppImpNeg, realize_ppImpImp, Term.realize_var,
        ppSixResImpMatrix_designated] using hv φ (Set.mem_singleton _)
    · have hb := hv ppImpBot (Set.mem_singleton _)
      simp only [M, realize_ppImpBot, ppSixResImpMatrix_designated, ParadefiniteSix.mem_upsetB_iff,
        ParadefiniteSix.bot_eq] at hb; exact absurd hb (by decide)
  have hnabla := isSelfExtensionalSetSet_applyUnary hself (ppImpNabla (Term.var ())) heqv
  have happ : ∀ χ : ppImpLang.Term P,
      (ppImpNabla (Term.var () : ppImpLang.Term Unit)).applyUnary χ = ppImpNabla χ := fun χ ↦ by
    rw [Term.applyUnary_def, ppImpNabla_subst]; rfl
  rw [happ, happ, logEquivSetSet_iff, LogicalMatrix.setSetRel_iff] at hnabla
  classical
  let v : P → ParadefiniteSix := fun x ↦ if x = p then .b else .n
  obtain ⟨δ, hδ, hδD⟩ := hnabla.1 v fun γ hγ ↦ by
    rw [Set.mem_singleton_iff] at hγ; subst hγ
    simp only [φ, realize_ppImpNabla, PerfectParadefiniteAlgebra.nablaOfCons_def,
      realize_ppImpAnd, realize_ppImpNeg, realize_ppImpImp, Term.realize_var, v, hpq.symm,
      ↓reduceIte, ppSixResImpMatrix_designated, ParadefiniteSix.mem_upsetB_iff]; decide
  rw [Set.mem_singleton_iff] at hδ; subst hδ
  rw [realize_ppImpNabla, PerfectParadefiniteAlgebra.nablaOfCons_def, realize_ppImpBot,
    ppSixResImpMatrix_designated, ParadefiniteSix.bot_eq, ParadefiniteSix.cons_ef,
    ParadefiniteSix.inv_et, ParadefiniteSix.sup_ef_left, ParadefiniteSix.mem_upsetB_iff] at hδD
  exact absurd hδD (by decide)

end HeytingSix

/-! ### 2. Order-Preserving and Principal-Filter Logics -/

section OrderPreservingAndPrincipal

/-- The $\textsc{Set-Set}$ consequence relation determined by all prime-filter matrices of
`ParadefiniteSix` over `ppImpLang`. -/
@[expose] def ppSixResImpPrimeRel (P : Type*) : SetSetRelation ppImpLang P :=
  finitePrimeFilterRel (L := ppImpLang) ParadefiniteSix P

/-- Definitional expansion of `ppSixResImpPrimeRel`. -/
theorem ppSixResImpPrimeRel_def (P : Type*) :
    ppSixResImpPrimeRel P = finitePrimeFilterRel (L := ppImpLang) ParadefiniteSix P := rfl

/-- Characterization of `ppSixResImpPrimeRel`. -/
@[simp, grind =] theorem ppSixResImpPrimeRel_iff {P : Type*} (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpPrimeRel P Γ Δ ↔
      ∀ D : Set ParadefiniteSix, Order.IsPrimeFilter D →
        (ppSixResImpMatrix D).setSetRel P Γ Δ := Iff.rfl

/-- The $\textsc{Set-Fmla}$ companion $\mathcal{PP}^{\Rightarrow_{\mathrm{H}}}_{\le}$ of
`ppSixResImpPrimeRel`. -/
@[expose] def ppSixResImpPrimeSetFmla (P : Type*) : SetFmlaRelation ppImpLang P :=
  setSetCompanion (ppSixResImpPrimeRel P)

/-- Definitional expansion of `ppSixResImpPrimeSetFmla`. -/
theorem ppSixResImpPrimeSetFmla_def (P : Type*) :
    ppSixResImpPrimeSetFmla P = setSetCompanion (ppSixResImpPrimeRel P) := rfl

/-- Characterization of `ppSixResImpPrimeSetFmla`. -/
@[simp, grind =] theorem ppSixResImpPrimeSetFmla_iff {P : Type*} (Γ : Set (ppImpLang.Term P))
    (φ : ppImpLang.Term P) :
    ppSixResImpPrimeSetFmla P Γ φ ↔ ppSixResImpPrimeRel P Γ {φ} := Iff.rfl

/-- The $\textsc{Set-Set}$ consequence relation determined by all principal-filter matrices
`⟨PP_6^⇒, ↑a⟩` (`a : ParadefiniteSix`). -/
@[expose] def ppSixResImpPrincipalRel (P : Type*) : SetSetRelation ppImpLang P :=
  fun Γ Δ ↦ ∀ a : ParadefiniteSix, (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ

/-- Definitional expansion of `ppSixResImpPrincipalRel`. -/
theorem ppSixResImpPrincipalRel_def (P : Type*) : ppSixResImpPrincipalRel P =
    fun Γ Δ ↦ ∀ a : ParadefiniteSix, (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := rfl

/-- Characterization of `ppSixResImpPrincipalRel`. -/
@[simp, grind =] theorem ppSixResImpPrincipalRel_iff {P : Type*} (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpPrincipalRel P Γ Δ ↔
      ∀ a : ParadefiniteSix, (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := Iff.rfl

/-- The $\textsc{Set-Set}$ consequence relation determined by all proper principal-filter matrices
`⟨PP_6^⇒, ↑a⟩` (`a ≠ .ef`). -/
@[expose] def ppSixResImpProperPrincipalRel (P : Type*) : SetSetRelation ppImpLang P :=
  fun Γ Δ ↦ ∀ a : ParadefiniteSix, a ≠ .ef → (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ

/-- Definitional expansion of `ppSixResImpProperPrincipalRel`. -/
theorem ppSixResImpProperPrincipalRel_def (P : Type*) : ppSixResImpProperPrincipalRel P =
    fun Γ Δ ↦ ∀ a : ParadefiniteSix, a ≠ .ef → (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ :=
  rfl

/-- Characterization of `ppSixResImpProperPrincipalRel`. -/
@[simp, grind =] theorem ppSixResImpProperPrincipalRel_iff {P : Type*}
    (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpProperPrincipalRel P Γ Δ ↔
      ∀ a : ParadefiniteSix, a ≠ .ef → (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := Iff.rfl

private theorem swapBN_himp (x y : ParadefiniteSix) :
    ParadefiniteSix.swapBN (x ⇨ y) = ParadefiniteSix.swapBN x ⇨ ParadefiniteSix.swapBN y := by
  cases x <;> cases y <;> simp only [
    ParadefiniteSix.himp_ef, ParadefiniteSix.himp_f_ef, ParadefiniteSix.himp_f_f,
    ParadefiniteSix.himp_f_n, ParadefiniteSix.himp_f_b, ParadefiniteSix.himp_f_t,
    ParadefiniteSix.himp_f_et, ParadefiniteSix.himp_n_ef, ParadefiniteSix.himp_n_f,
    ParadefiniteSix.himp_n_n, ParadefiniteSix.himp_n_b, ParadefiniteSix.himp_n_t,
    ParadefiniteSix.himp_n_et, ParadefiniteSix.himp_b_ef, ParadefiniteSix.himp_b_f,
    ParadefiniteSix.himp_b_n, ParadefiniteSix.himp_b_b, ParadefiniteSix.himp_b_t,
    ParadefiniteSix.himp_b_et, ParadefiniteSix.himp_t_ef, ParadefiniteSix.himp_t_f,
    ParadefiniteSix.himp_t_n, ParadefiniteSix.himp_t_b, ParadefiniteSix.himp_t_t,
    ParadefiniteSix.himp_t_et, ParadefiniteSix.himp_et, ParadefiniteSix.swapBN_ef,
    ParadefiniteSix.swapBN_f, ParadefiniteSix.swapBN_n, ParadefiniteSix.swapBN_b,
    ParadefiniteSix.swapBN_t, ParadefiniteSix.swapBN_et]

private theorem swapBN_realize_ppImpLang {P : Type*} (v : P → ParadefiniteSix)
    (t : ppImpLang.Term P) :
    ParadefiniteSix.swapBN (t.realize v) = t.realize (ParadefiniteSix.swapBN ∘ v) := by
  induction t using ppImpTerm_ind with
  | var _ => rfl
  | bot => rw [realize_ppImpBot, realize_ppImpBot, map_bot]
  | top => rw [realize_ppImpTop, realize_ppImpTop, map_top]
  | neg _ ih => rw [realize_ppImpNeg, realize_ppImpNeg, PerfectParadefiniteHom.map_inv, ih]
  | cons _ ih => rw [realize_ppImpCons, realize_ppImpCons, PerfectParadefiniteHom.map_cons, ih]
  | and _ _ ih0 ih1 => rw [realize_ppImpAnd, realize_ppImpAnd, map_inf, ih0, ih1]
  | or _ _ ih0 ih1 => rw [realize_ppImpOr, realize_ppImpOr, map_sup, ih0, ih1]
  | imp _ _ ih0 ih1 => rw [realize_ppImpImp, realize_ppImpImp, swapBN_himp, ih0, ih1]

private theorem b_le_iff_mem_upsetB (x : ParadefiniteSix) :
    ParadefiniteSix.b ≤ x ↔ x ∈ ParadefiniteSix.upsetB := by
  rw [ParadefiniteSix.mem_upsetB_iff]; cases x <;> decide

private theorem setSetRel_ici_n_iff_b (P : Type*) (Γ Δ : Set (ppImpLang.Term P)) :
    (ppSixResImpMatrix (Set.Ici ParadefiniteSix.n)).setSetRel P Γ Δ ↔
      (ppSixResImpMatrix (Set.Ici ParadefiniteSix.b)).setSetRel P Γ Δ := by
  have hbn : ∀ x, ParadefiniteSix.b ≤ ParadefiniteSix.swapBN x ↔ ParadefiniteSix.n ≤ x :=
    fun x ↦ (b_le_iff_mem_upsetB _).trans (ParadefiniteSix.swapBN_mem_upsetB_iff x)
  have hnb : ∀ x, ParadefiniteSix.n ≤ ParadefiniteSix.swapBN x ↔ ParadefiniteSix.b ≤ x := fun x ↦ by
    have h := hbn (ParadefiniteSix.swapBN x); rw [ParadefiniteSix.swapBN_swapBN] at h; exact h.symm
  simp only [LogicalMatrix.setSetRel_iff, ppSixResImpMatrix_designated, Set.mem_Ici]
  refine ⟨fun hn v hv ↦ ?_, fun hb v hv ↦ ?_⟩
  · obtain ⟨δ, hδ, hδn⟩ := hn (ParadefiniteSix.swapBN ∘ v) fun γ hγ ↦ by
      rw [← swapBN_realize_ppImpLang, hnb]; exact hv γ hγ
    rw [← swapBN_realize_ppImpLang] at hδn; exact ⟨δ, hδ, (hnb _).mp hδn⟩
  · obtain ⟨δ, hδ, hδb⟩ := hb (ParadefiniteSix.swapBN ∘ v) fun γ hγ ↦ by
      rw [← swapBN_realize_ppImpLang, hbn]; exact hv γ hγ
    rw [← swapBN_realize_ppImpLang] at hδb; exact ⟨δ, hδ, (hbn _).mp hδb⟩

/-- `ppSixResImpPrimeRel P` and `ppSixResImpPrimeSetFmla P` are conservative expansions of
`ppSixMatrix.setSetRel P` and `ppSixMatrix.setFmlaRel P` along `ppToPPImp`. -/
theorem ppSixResImpPrime_isConservativeExpansion (P : Type*) :
    IsConservativeExpansion ppToPPImp (ppSixMatrix.setSetRel P) (ppSixResImpPrimeRel P) ∧
      IsConservativeExpansionSetFmla ppToPPImp (ppSixMatrix.setFmlaRel P)
        (ppSixResImpPrimeSetFmla P) := by
  have hset : IsConservativeExpansion ppToPPImp (ppSixMatrix.setSetRel P)
      (ppSixResImpPrimeRel P) := by
    rw [isConservativeExpansion_iff]; intro Γ Δ; rw [ppSixResImpPrimeRel_iff]
    refine ⟨fun h ↦ ?_, fun h D hD ↦ ?_⟩
    · have hM := h ParadefiniteSix.upsetB
        ((ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inr (Or.inl (Set.ext fun x ↦ by
          rw [ParadefiniteSix.mem_upsetB_iff]; cases x <;> decide))))
      rw [LogicalMatrix.setSetRel_iff] at hM ⊢; intro v hv
      obtain ⟨δ, hδ, hδD⟩ := hM v fun γ hγ ↦ by
        rcases (mem_mapTermSet_iff ppToPPImp).mp hγ with ⟨γ₀, hγ₀, rfl⟩
        rw [ppToPPImp_realize]; exact hv γ₀ hγ₀
      rcases (mem_mapTermSet_iff ppToPPImp).mp hδ with ⟨δ₀, hδ₀, rfl⟩
      rw [ppSixResImpMatrix_designated, ppToPPImp_realize] at hδD; exact ⟨δ₀, hδ₀, hδD⟩
    · have hhom : ∃ hom : PerfectParadefiniteHom ParadefiniteSix ParadefiniteSix,
          D = (hom : ParadefiniteSix → ParadefiniteSix) ⁻¹' ParadefiniteSix.upsetB := by
        rcases (ParadefiniteSix.isPrimeFilter_iff D).mp hD with rfl | rfl | rfl | rfl
        · exact ⟨ParadefiniteSix.toThreeN, ParadefiniteSix.preimage_toThreeN_upsetB.symm⟩
        · exact ⟨PerfectParadefiniteHom.id ParadefiniteSix, ParadefiniteSix.preimage_id_upsetB.symm⟩
        · exact ⟨ParadefiniteSix.swapBN, ParadefiniteSix.preimage_swapBN_upsetB.symm⟩
        · exact ⟨ParadefiniteSix.toThreeB, ParadefiniteSix.preimage_toThreeB_upsetB.symm⟩
      rcases hhom with ⟨hom, rfl⟩; rw [LogicalMatrix.setSetRel_iff] at h ⊢; intro v hv
      obtain ⟨δ₀, hδ₀, hδD⟩ := h (hom ∘ v) fun γ₀ hγ₀ ↦ by
        rw [← perfectHom_realize_ppLang, ← ppToPPImp_realize v γ₀]
        exact hv (ppToPPImp.onTerm γ₀) ((mem_mapTermSet_iff ppToPPImp).mpr ⟨γ₀, hγ₀, rfl⟩)
      refine ⟨ppToPPImp.onTerm δ₀, (mem_mapTermSet_iff ppToPPImp).mpr ⟨δ₀, hδ₀, rfl⟩, ?_⟩
      rw [ppSixResImpMatrix_designated, Set.mem_preimage, ppToPPImp_realize,
        perfectHom_realize_ppLang]; exact hδD
  exact ⟨hset, by simpa only [LogicalMatrix.setSetCompanion_setSetRel, ppSixResImpPrimeSetFmla_def]
    using hset.setFmla⟩

private theorem ppSixResImpPrimeRel_eq_orderPres (P : Type*) : ppSixResImpPrimeRel P =
    orderPresSetSetRel ppImpLatticeSymbols (fun _ : Unit ↦ ParadefiniteSix) P := by
  have _ := ppImp_isBoundedDistribLatticeAlg; rw [ppSixResImpPrimeRel_def]
  exact (orderPresSetSetRel_eq_finitePrimeFilterRel ppImpLatticeSymbols
    (fun _ : Unit ↦ ParadefiniteSix) P (fun _ _ h ↦ h ()) (fun _ _ h _ ↦ h)).symm

/-- `ppSixResImpPrimeRel P` is self-extensional. -/
theorem ppSixResImpPrime_isSelfExtensional (P : Type*) :
    IsSelfExtensionalSetSet (ppSixResImpPrimeRel P) := by
  have _ := ppImp_isBoundedDistribLatticeAlg; rw [ppSixResImpPrimeRel_eq_orderPres]
  exact isSelfExtensional_orderPresSetSetRel ppImpLatticeSymbols
    (fun _ : Unit ↦ ParadefiniteSix) P

/-- `ppSixResImpPrimeSetFmla P` is self-extensional. -/
theorem ppSixResImpPrimeSetFmla_isSelfExtensional (P : Type*) :
    IsSelfExtensionalSetFmla (ppSixResImpPrimeSetFmla P) := by
  rw [ppSixResImpPrimeSetFmla_def, isSelfExtensionalSetFmla_setSetCompanion_iff]
  exact ppSixResImpPrime_isSelfExtensional P

/-- `ppSixResImpTerm` is a $\textsc{Set-Set}$ implication relative to `ppSixResImpOrTerm` for
`ppSixResImpPrimeRel P`. -/
theorem ppSixResImpPrime_isSetSetImplication (P : Type*) :
    IsSetSetImplication ppSixResImpOrTerm ppSixResImpTerm (ppSixResImpPrimeRel P) := by
  have _ := ppImp_isBoundedDistribLatticeAlg; rw [ppSixResImpPrimeRel_eq_orderPres]
  exact isSetSetImplication_orderPres_of_residuated ppImpLatticeSymbols
    (fun _ : Unit ↦ ParadefiniteSix) (fun _ ↦ ppSixResImp_isResiduated) P

/-- `ppSixResImpPrimeSetFmla P` satisfies the deduction property `(ded)` for
`ppSixResImpTerm`. -/
theorem ppSixResImpPrimeSetFmla_hasDedProp (P : Type*) :
    HasDedProp ppSixResImpTerm (ppSixResImpPrimeSetFmla P) :=
  (ppSixResImpPrime_isSetSetImplication P).hasDedProp

/-- `ppSixResImpTerm` is NOT a classic-like implication for `ppSixResImpPrimeRel P`
(`[Nontrivial P]`), witnessed by `v(p) = .b, v(q) = .n` in `ppSixResImpMatrix (Set.Ici .et)`. -/
theorem ppSixResImpPrime_not_isClassicLikeImplication {P : Type*} [Nontrivial P] :
    ¬ IsClassicLikeImplication ppSixResImpTerm (ppSixResImpPrimeRel P) := by
  intro hcl; rw [isClassicLikeImplication_iff] at hcl; obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  have hR := (hcl ∅ {Term.var p} (Term.var p) (Term.var q)).mp fun D _ ↦
    (ppSixResImpMatrix D).setSetRel_overlap ⟨Term.var p, Set.mem_insert _ _, by simp⟩
  rw [ppSixResImpTerm_applyBin, ppSixResImpPrimeRel_iff] at hR
  have hM := hR (Set.Ici .et) ((ParadefiniteSix.isPrimeFilter_iff _).mpr (Or.inl rfl))
  rw [LogicalMatrix.setSetRel_iff] at hM
  classical
  let v : P → ParadefiniteSix := fun x ↦ if x = p then .b else .n
  obtain ⟨δ, hδ, hδD⟩ := hM v fun _ h ↦ False.elim h
  rw [ppSixResImpMatrix_designated, Set.mem_Ici] at hδD
  rcases Set.mem_insert_iff.mp hδ with rfl | hδp
  · simp only [realize_ppImpImp, Term.realize_var, v, hpq.symm, ↓reduceIte] at hδD
    exact absurd hδD (by decide)
  · rw [Set.mem_singleton_iff] at hδp; subst hδp
    simp only [Term.realize_var, v, ↓reduceIte] at hδD; exact absurd hδD (by decide)

/-- Reduced 3-matrix characterization of `ppSixResImpPrimeRel P`: consequence across all prime
filters of `ParadefiniteSix` coincides with consequence across `{↑f, ↑b, ↑et}`. -/
theorem ppSixResImpPrimeRel_eq_three_matrices (P : Type*) (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpPrimeRel P Γ Δ ↔
      ∀ a ∈ ({ParadefiniteSix.f, ParadefiniteSix.b, ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := by
  rw [ppSixResImpPrimeRel_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h a ha ↦ h _ ((ParadefiniteSix.isPrimeFilter_iff _).mpr (by tauto)), fun h D hD ↦ ?_⟩
  rcases (ParadefiniteSix.isPrimeFilter_iff D).mp hD with rfl | rfl | rfl | rfl
  · exact h .et (Or.inr (Or.inr rfl))
  · exact h .b (Or.inr (Or.inl rfl))
  · exact (setSetRel_ici_n_iff_b P Γ Δ).mpr (h .b (Or.inr (Or.inl rfl)))
  · exact h .f (Or.inl rfl)

/-- Reduced 3-matrix characterization of `ppSixResImpPrimeSetFmla P`: consequence across all prime
filters of `ParadefiniteSix` coincides with consequence across `{↑f, ↑b, ↑et}`. -/
theorem ppSixResImpPrimeSetFmla_eq_three_matrices (P : Type*)
    (Γ : Set (ppImpLang.Term P)) (φ : ppImpLang.Term P) :
    ppSixResImpPrimeSetFmla P Γ φ ↔
      ∀ a ∈ ({ParadefiniteSix.f, ParadefiniteSix.b, ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setFmlaRel P Γ φ := by
  rw [ppSixResImpPrimeSetFmla_iff, ppSixResImpPrimeRel_eq_three_matrices]
  exact forall₂_congr fun a _ ↦
    by rw [← LogicalMatrix.setSetCompanion_setSetRel, setSetCompanion_iff]

private def stepCompatBool (R : ParadefiniteSix → ParadefiniteSix → Bool)
    (x y : ParadefiniteSix) : Bool :=
  R x y && R (InvolutionLattice.inv x) (InvolutionLattice.inv y) &&
  R (PerfectParadefiniteAlgebra.cons x) (PerfectParadefiniteAlgebra.cons y) &&
  ([.ef, .f, .n, .b, .t, .et] : List ParadefiniteSix).all fun z ↦
    R (x ⊓ z) (y ⊓ z) && R (x ⊔ z) (y ⊔ z) && R (x ⇨ z) (y ⇨ z) && R (z ⇨ x) (z ⇨ y)

private theorem stepCompatBool_sound {c : ppImpLang.Congruence ParadefiniteSix}
    {R : ParadefiniteSix → ParadefiniteSix → Bool}
    (hR : ∀ u v : ParadefiniteSix, c u v → R u v = true)
    {x y : ParadefiniteSix} (hxy : c x y) : stepCompatBool R x y = true := by
  simp only [stepCompatBool, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨⟨⟨hR x y hxy, hR _ _ (c.fun_equiv (n := 1) (f := (PPUnaryOp.neg : ppImpLang.Functions 1))
      (x := ![x]) (y := ![y]) (Fin.forall_fin_one.mpr hxy))⟩,
    hR _ _ (c.fun_equiv (n := 1) (f := (PPUnaryOp.cons : ppImpLang.Functions 1))
      (x := ![x]) (y := ![y]) (Fin.forall_fin_one.mpr hxy))⟩, fun z _ ↦ ?_⟩
  exact ⟨⟨⟨hR _ _ (c.fun_equiv (n := 2) (f := (DMImpBinOp.and : ppImpLang.Functions 2))
      (x := ![x, z]) (y := ![y, z]) (Fin.forall_fin_two.mpr ⟨hxy, c.refl z⟩)),
    hR _ _ (c.fun_equiv (n := 2) (f := (DMImpBinOp.or : ppImpLang.Functions 2))
      (x := ![x, z]) (y := ![y, z]) (Fin.forall_fin_two.mpr ⟨hxy, c.refl z⟩))⟩,
    hR _ _ (c.fun_equiv (n := 2) (f := (DMImpBinOp.imp : ppImpLang.Functions 2))
      (x := ![x, z]) (y := ![y, z]) (Fin.forall_fin_two.mpr ⟨hxy, c.refl z⟩))⟩,
    hR _ _ (c.fun_equiv (n := 2) (f := (DMImpBinOp.imp : ppImpLang.Functions 2))
      (x := ![z, x]) (y := ![z, y]) (Fin.forall_fin_two.mpr ⟨c.refl z, hxy⟩))⟩

private def baseCompatBool (a x y : ParadefiniteSix) : Bool := decide (a ≤ x ↔ a ≤ y)

private theorem compat_eq_of_ne_ef {a : ParadefiniteSix} (ha : a ≠ .ef)
    {c : ppImpLang.Congruence ParadefiniteSix}
    (hc : (ppSixResImpMatrix (Set.Ici a)).IsCompatibleCongruence c)
    {x y : ParadefiniteSix} (hxy : c x y) : x = y := by
  have h0 : ∀ u v : ParadefiniteSix, c u v → baseCompatBool a u v = true := fun u v huv ↦ by
    rw [baseCompatBool, decide_eq_true_eq]
    simpa only [ppSixResImpMatrix_designated, Set.mem_Ici] using hc.mem_designated_iff huv
  have hdec : ∀ a₀ : ParadefiniteSix, a₀ ≠ .ef → ∀ x₀ y₀ : ParadefiniteSix,
      stepCompatBool (stepCompatBool (baseCompatBool a₀)) x₀ y₀ = true → x₀ = y₀ := by decide
  exact hdec a ha x y (stepCompatBool_sound (fun u v huv ↦ stepCompatBool_sound h0 huv) hxy)

/-- Every proper principal-filter matrix `ppSixResImpMatrix (Set.Ici a)` (`a ≠ .ef`) is reduced. -/
theorem ppSixResImpMatrix_isReduced :
    ∀ a : ParadefiniteSix, a ≠ .ef → (ppSixResImpMatrix (Set.Ici a)).IsReduced := by
  intro a ha; rw [LogicalMatrix.isReduced_iff, eq_bot_iff]; intro x y hxy; rw [Congruence.bot_rel]
  exact compat_eq_of_ne_ef ha (ppSixResImpMatrix (Set.Ici a)).leibnizCongruence_isCompatible hxy

/-- Sharpness witness: the improper matrix `ppSixResImpMatrix (Set.Ici .ef)` is NOT reduced. -/
theorem ppSixResImpMatrix_ici_ef_not_isReduced :
    ¬ (ppSixResImpMatrix (Set.Ici ParadefiniteSix.ef)).IsReduced := by
  intro hred; rw [LogicalMatrix.isReduced_iff] at hred
  have hcompat : (ppSixResImpMatrix (Set.Ici ParadefiniteSix.ef)).IsCompatibleCongruence ⊤ :=
    (LogicalMatrix.isCompatibleCongruence_iff _ _).mpr fun _ _ _ _ ↦ by
      simp only [ppSixResImpMatrix_designated, Set.mem_Ici, ← ParadefiniteSix.bot_eq, bot_le]
  have htop : (⊤ : ppImpLang.Congruence ParadefiniteSix) = ⊥ :=
    (top_unique (hred ▸
      (ppSixResImpMatrix (Set.Ici ParadefiniteSix.ef)).le_leibnizCongruence_of_isCompatible
        hcompat)).symm
  have hrel : (⊤ : ppImpLang.Congruence ParadefiniteSix) .ef .et := trivial
  rw [htop, Congruence.bot_rel] at hrel; exact absurd hrel (by decide)

/-- Five-matrix characterization of `ppSixResImpPrincipalRel P` (including `.ef` for empty
succedents). -/
theorem ppSixResImpPrincipalRel_eq_five_matrices (P : Type*) (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpPrincipalRel P Γ Δ ↔
      ∀ a ∈ ({ParadefiniteSix.ef, ParadefiniteSix.f, ParadefiniteSix.b,
          ParadefiniteSix.t, ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := by
  rw [ppSixResImpPrincipalRel_iff]; refine ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  cases a with | n => rw [setSetRel_ici_n_iff_b]; exact h _ (by simp) | _ => exact h _ (by simp)

/-- Four-matrix characterization of `ppSixResImpPrincipalRel P` on nonempty succedents
`Δ.Nonempty`: coincides with consequence across `{↑f, ↑b, ↑t, ↑et}`. -/
theorem ppSixResImpPrincipalRel_eq_four_matrices (P : Type*)
    {Γ Δ : Set (ppImpLang.Term P)} (hΔ : Δ.Nonempty) :
    ppSixResImpPrincipalRel P Γ Δ ↔
      ∀ a ∈ ({ParadefiniteSix.f, ParadefiniteSix.b, ParadefiniteSix.t,
          ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := by
  rw [ppSixResImpPrincipalRel_eq_five_matrices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h a ha ↦ h a (Or.inr ha), fun h a ha ↦ ?_⟩
  rcases ha with rfl | ha
  · rw [LogicalMatrix.setSetRel_iff]; intro v _; obtain ⟨δ, hδΔ⟩ := hΔ
    exact ⟨δ, hδΔ, by simp only [ppSixResImpMatrix_designated, Set.mem_Ici]; exact bot_le⟩
  · exact h a ha

/-- Counterexample showing why `Δ.Nonempty` (or `a ≠ .ef`) is required in
`ppSixResImpPrincipalRel_eq_four_matrices`: `{⊥} ▷ ∅` fails in `Set.Ici .ef` while holding
across `{↑f, ↑b, ↑t, ↑et}`. -/
theorem ppSixResImpPrincipalRel_empty_succedent_counterexample (P : Type*) :
    ¬ ppSixResImpPrincipalRel P {ppImpBot} ∅ ∧
      ∀ a ∈ ({ParadefiniteSix.f, ParadefiniteSix.b, ParadefiniteSix.t,
          ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setSetRel P {ppImpBot} ∅ := by
  refine ⟨fun h ↦ ?_, fun a ha ↦ ?_⟩
  · have hef := h .ef; rw [LogicalMatrix.setSetRel_iff] at hef
    obtain ⟨δ, hδ, _⟩ := hef (fun _ ↦ .ef) fun γ hγ ↦ by
      rw [Set.mem_singleton_iff] at hγ; subst hγ; simp
    exact Set.notMem_empty δ hδ
  · rw [LogicalMatrix.setSetRel_iff]; intro v hv
    have hbot := hv ppImpBot (Set.mem_singleton _)
    rw [realize_ppImpBot, ppSixResImpMatrix_designated, Set.mem_Ici] at hbot
    rcases ha with rfl | rfl | rfl | rfl <;> exact absurd hbot (by decide)

/-- Unconditional four-matrix characterization of `ppSixResImpProperPrincipalRel P`
(`a ≠ .ef`): coincides with consequence across `{↑f, ↑b, ↑t, ↑et}` for all `Γ, Δ`. -/
theorem ppSixResImpProperPrincipalRel_eq_four_matrices (P : Type*)
    (Γ Δ : Set (ppImpLang.Term P)) :
    ppSixResImpProperPrincipalRel P Γ Δ ↔
      ∀ a ∈ ({ParadefiniteSix.f, ParadefiniteSix.b, ParadefiniteSix.t,
          ParadefiniteSix.et} : Set ParadefiniteSix),
        (ppSixResImpMatrix (Set.Ici a)).setSetRel P Γ Δ := by
  rw [ppSixResImpProperPrincipalRel_iff]
  refine ⟨fun h a ha ↦ h a (by rcases ha with rfl | rfl | rfl | rfl <;> decide), fun h a ha ↦ ?_⟩
  cases a with
  | ef => exact absurd rfl ha
  | n => rw [setSetRel_ici_n_iff_b]; exact h _ (by simp)
  | _ => exact h _ (by simp)

/-- The $\textsc{Set-Fmla}$ companion of `ppSixResImpPrincipalRel P` coincides with
`ppSixResImpPrimeSetFmla P`. -/
theorem setSetCompanion_ppSixResImpPrincipalRel (P : Type*) :
    setSetCompanion (ppSixResImpPrincipalRel P) = ppSixResImpPrimeSetFmla P := by
  ext Γ ψ
  rw [setSetCompanion_iff, ppSixResImpPrincipalRel_eq_four_matrices P ⟨ψ, Set.mem_singleton ψ⟩,
    ppSixResImpPrimeSetFmla_eq_three_matrices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← LogicalMatrix.setSetCompanion_setSetRel,
    setSetCompanion_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · rcases ha with rfl | rfl | rfl <;> exact h _ (by simp)
  · rcases ha with rfl | rfl | rfl | rfl
    · exact h .f (Or.inl rfl)
    · exact h .b (Or.inr (Or.inl rfl))
    · rw [LogicalMatrix.setSetRel_iff]; intro v hv; have hb := h .b (Or.inr (Or.inl rfl))
      have hn : (ppSixResImpMatrix (Set.Ici ParadefiniteSix.n)).setSetRel P Γ {ψ} := by
        rw [setSetRel_ici_n_iff_b]; exact hb
      rw [LogicalMatrix.setSetRel_iff] at hb hn
      obtain ⟨δ₁, hδ₁, hδ₁b⟩ := hb v fun γ hγ ↦
        Set.Ici_subset_Ici.mpr (by decide : ParadefiniteSix.b ≤ .t) (hv γ hγ)
      obtain ⟨δ₂, hδ₂, hδ₂n⟩ := hn v fun γ hγ ↦
        Set.Ici_subset_Ici.mpr (by decide : ParadefiniteSix.n ≤ .t) (hv γ hγ)
      rw [Set.mem_singleton_iff] at hδ₁ hδ₂; rw [hδ₁] at hδ₁b; rw [hδ₂] at hδ₂n
      refine ⟨ψ, Set.mem_singleton ψ, ?_⟩
      rw [ppSixResImpMatrix_designated, Set.mem_Ici] at hδ₁b hδ₂n ⊢; exact sup_le hδ₁b hδ₂n
    · exact h .et (Or.inr (Or.inr rfl))

/-- `ppSixResImpTerm` is NOT a $\textsc{Set-Set}$ implication relative to `ppSixResImpOrTerm` for
`ppSixResImpPrincipalRel P` (`[Nontrivial P]`): `p ∨ q ▷ p, q` fails in `Set.Ici .t`. -/
theorem ppSixResImpPrincipalRel_not_isSetSetImplication {P : Type*} [Nontrivial P] :
    ¬ IsSetSetImplication ppSixResImpOrTerm ppSixResImpTerm (ppSixResImpPrincipalRel P) := by
  intro himp; rw [isSetSetImplication_iff] at himp; obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  have hR : ppSixResImpPrincipalRel P ∅
      {ppSixResImpTerm.applyBin (ppImpOr (Term.var p) (Term.var q))
        (Term.disjList1 ppSixResImpOrTerm (Term.var p) [Term.var q])} := by
    rw [ppSixResImpPrincipalRel_iff]; intro a; rw [LogicalMatrix.setSetRel_iff]; intro v _
    refine ⟨_, Set.mem_singleton _, ?_⟩
    simp only [Term.disjList1_cons, Term.disjList1_nil, ppSixResImpOrTerm_applyBin,
      ppSixResImpTerm_applyBin, realize_ppImpImp, realize_ppImpOr, Term.realize_var,
      ppSixResImpMatrix_designated, Set.mem_Ici]
    have hself : (v p ⊔ v q) ⇨ (v p ⊔ v q) = .et := by cases v p <;> cases v q <;> decide
    rw [hself]; exact le_top
  have hL := (himp ∅ (ppImpOr (Term.var p) (Term.var q)) (Term.var p) [Term.var q]).mpr hR
  rw [insert_empty_eq_singleton, ppSixResImpPrincipalRel_iff] at hL
  have ht := hL .t; rw [LogicalMatrix.setSetRel_iff] at ht
  classical
  let v : P → ParadefiniteSix := fun x ↦ if x = p then .b else .n
  obtain ⟨δ, hδ, hδD⟩ := ht v fun γ hγ ↦ by
    rw [Set.mem_singleton_iff] at hγ; subst hγ
    simp only [realize_ppImpOr, Term.realize_var, v, hpq.symm, ↓reduceIte,
      ppSixResImpMatrix_designated, Set.mem_Ici]; decide
  rw [ppSixResImpMatrix_designated, Set.mem_Ici] at hδD
  rcases Set.mem_insert_iff.mp hδ with rfl | hδq
  · simp only [Term.realize_var, v, ↓reduceIte] at hδD; exact absurd hδD (by decide)
  · rw [Set.mem_ofPred_eq, List.mem_singleton] at hδq; subst hδq
    simp only [Term.realize_var, v, hpq.symm, ↓reduceIte] at hδD; exact absurd hδD (by decide)

end OrderPreservingAndPrincipal

end MatrixLogic
