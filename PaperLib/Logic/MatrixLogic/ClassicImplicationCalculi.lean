module

public import PaperLib.Logic.MatrixLogic.ClassicLikeImplication
public import PaperLib.Logic.MatrixLogic.ParadefiniteCalculi

/-!
# Classic-Like Implication Expansions and Analytic Calculi over Six-Valued Perfect Paradefinite
Logic

This module develops the theory of classic-like implication expansions of the six-valued perfect
paradefinite matrix `MatrixLogic.ppSixMatrix` ($\langle \mathbf{PP}_6, {\uparrow}\mathbf{b} \rangle$
over `ppImpLang`) and its analytic $\textsc{Set-Set}$ Hilbert-style calculus:

1. **Multialgebra expansions of `Order.ParadefiniteSix`**: `ppImpImpSym`, `ppImpImpTerm`,
   `ppImpMultiStruct`, `ppSixImpPNMatrix`, `ppImpMultiStruct_isTotal_iff`, the impossibility theorem
   `no_total_classicLike_selfExt_ppSix` (no total multialgebra expansion satisfies both condition
   `(A1)` and self-extensionality `(A2)`), and the partial-multialgebra sharpness counterexample
   `exists_partial_ppSix_classicLike_selfExt`.
2. **Full classic-like implication PNmatrix $\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}$**:
   `fullClassicImpOp`, `ppSixFullImpMultiStruct`, `ppSixFullImpMatrix`, totality, `(A1)*`,
   classic-like implication property, and failure of self-extensionality.
3. **Analytic $\textsc{Set-Set}$ calculus**: the three classical implication rules
   `clImpRule1`–`clImpRule3`, `fullClassicImpCalc`, finitariness, `SetSetCalculus.SoundForPNMatrix`,
   soundness for `ppSixFullImpMatrix`, syntactic excluded middle, and `DeMorganClosed` partition
   bridge `pp_to_ppImp_mk_deMorganClosed` (with completeness, analyticity, disjunction lifting,
   minimality, and refinement calculi in `MatrixLogic.ClassicImplicationRefinements`).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

private theorem insert_empty_eq_singleton {α : Type*} (x : α) :
    insert x (∅ : Set α) = {x} :=
  Set.ext fun _ ↦ by simp

private theorem applyBin_func_var_pair {L : Language.{u, v}} {P : Type*} (sym : L.Functions 2)
    (φ ψ : L.Term P) :
    (Term.func sym ![Term.var (0 : Fin 2), Term.var 1]).applyBin φ ψ = Term.func sym ![φ, ψ] := by
  rw [Term.applyBin_func]
  refine congrArg (Term.func sym) (funext fun i ↦ ?_)
  fin_cases i
  · exact Term.applyBin_var_zero φ ψ
  · exact Term.applyBin_var_one φ ψ

/-! ### 1. Multialgebra Expansions of `Order.ParadefiniteSix` and Impossibility Theorem -/

section MultialgebraExpansions

/-- The binary implication symbol `DMImpBinOp.imp` in `ppImpLang`. -/
@[expose] def ppImpImpSym : ppImpLang.Functions 2 := DMImpBinOp.imp

/-- Definitional expansion of `ppImpImpSym`. -/
theorem ppImpImpSym_def : ppImpImpSym = (DMImpBinOp.imp : ppImpLang.Functions 2) := rfl

/-- The binary implication schema `Term.var 0 ⇒ Term.var 1` in `ppImpLang`. -/
@[expose] def ppImpImpTerm : ppImpLang.Term (Fin 2) := ppImpImp (Term.var 0) (Term.var 1)

/-- Definitional expansion of `ppImpImpTerm`. -/
theorem ppImpImpTerm_def : ppImpImpTerm = ppImpImp (Term.var 0) (Term.var 1) := rfl

/-- Instantiation of `ppImpImpTerm` at two formulas `φ, ψ : ppImpLang.Term P`. -/
@[simp, grind =]
theorem ppImpImpTerm_applyBin {P : Type*} (φ ψ : ppImpLang.Term P) :
    ppImpImpTerm.applyBin φ ψ = ppImpImp φ ψ := by
  rw [ppImpImpTerm_def, ppImpImp_def]; exact applyBin_func_var_pair ppImpImpSym φ ψ

/-- The binary disjunction schema `Term.var 0 ∨ Term.var 1` in `ppImpLang`. -/
@[expose] def ppImpOrTerm : ppImpLang.Term (Fin 2) := ppImpOr (Term.var 0) (Term.var 1)

/-- Definitional expansion of `ppImpOrTerm`. -/
theorem ppImpOrTerm_def : ppImpOrTerm = ppImpOr (Term.var 0) (Term.var 1) := rfl

/-- Instantiation of `ppImpOrTerm` at two formulas `φ, ψ : ppImpLang.Term P`. -/
@[simp, grind =]
theorem ppImpOrTerm_applyBin {P : Type*} (φ ψ : ppImpLang.Term P) :
    ppImpOrTerm.applyBin φ ψ = ppImpOr φ ψ := by
  rw [ppImpOrTerm_def, ppImpOr_def]; exact applyBin_func_var_pair DMImpBinOp.or φ ψ

/-- Multialgebra expansion of `Order.ParadefiniteSix` over `ppImpLang`, interpreting the
`ppLang` connectives deterministically and `DMImpBinOp.imp` via `impOp`. -/
@[expose, instance_reducible] def ppImpMultiStruct
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    MultiStructure ppImpLang Order.ParadefiniteSix where
  multiFunMap {n} f a := match n, f with
    | 0, BLNullOp.bot => {⊥}
    | 0, BLNullOp.top => {⊤}
    | 1, PPUnaryOp.neg => {InvolutionLattice.inv (a 0)}
    | 1, PPUnaryOp.cons => {Order.PerfectParadefiniteAlgebra.cons (a 0)}
    | 2, DMImpBinOp.and => {a 0 ⊓ a 1}
    | 2, DMImpBinOp.or => {a 0 ⊔ a 1}
    | 2, DMImpBinOp.imp => impOp (a 0) (a 1)

/-- Definitional expansion of `ppImpMultiStruct`. -/
theorem ppImpMultiStruct_def
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    ppImpMultiStruct impOp =
      { multiFunMap := fun {n} f a ↦ match n, f with
          | 0, BLNullOp.bot => {⊥}
          | 0, BLNullOp.top => {⊤}
          | 1, PPUnaryOp.neg => {InvolutionLattice.inv (a 0)}
          | 1, PPUnaryOp.cons => {Order.PerfectParadefiniteAlgebra.cons (a 0)}
          | 2, DMImpBinOp.and => {a 0 ⊓ a 1}
          | 2, DMImpBinOp.or => {a 0 ⊔ a 1}
          | 2, DMImpBinOp.imp => impOp (a 0) (a 1) } := rfl

/-- Evaluation of `multiFunMap` in `ppImpMultiStruct impOp` on `ppImpImpSym`. -/
theorem ppImpMultiStruct_multiFunMap_imp
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (a c : Order.ParadefiniteSix) :
    @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) 2
      ppImpImpSym ![a, c] = impOp a c := rfl

/-- Every `ppImpMultiStruct impOp` preserves the deterministic `ppLang` operations on
`Order.ParadefiniteSix`. -/
theorem ppImpMultiStruct_extends_ppLang
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    {n : ℕ} (f : ppLang.Functions n) (a : Fin n → Order.ParadefiniteSix) :
    @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) n
      (ppToPPImp.onFunction f) a = {Structure.funMap f a} := by
  match n, f with
  | 0, BLNullOp.bot | 0, BLNullOp.top | 1, PPUnaryOp.neg | 1, PPUnaryOp.cons
  | 2, BLBinOp.and | 2, BLBinOp.or => rfl

/-- Totality of `ppImpMultiStruct impOp` holds iff `impOp a c` is nonempty for all `a, c`. -/
theorem ppImpMultiStruct_isTotal_iff
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) ↔
      ∀ a c : Order.ParadefiniteSix, (impOp a c).Nonempty := by
  rw [@MultiStructure.isTotal_iff ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp)]
  refine ⟨fun h a c ↦ h ppImpImpSym ![a, c], fun h n f a ↦ ?_⟩
  match n, f with
  | 0, BLNullOp.bot => exact ⟨⊥, rfl⟩
  | 0, BLNullOp.top => exact ⟨⊤, rfl⟩
  | 1, PPUnaryOp.neg => exact ⟨InvolutionLattice.inv (a 0), rfl⟩
  | 1, PPUnaryOp.cons => exact ⟨Order.PerfectParadefiniteAlgebra.cons (a 0), rfl⟩
  | 2, DMImpBinOp.and => exact ⟨a 0 ⊓ a 1, rfl⟩
  | 2, DMImpBinOp.or => exact ⟨a 0 ⊔ a 1, rfl⟩
  | 2, DMImpBinOp.imp => exact h (a 0) (a 1)

/-- The six-valued PNmatrix `⟨ppImpMultiStruct impOp, upsetB⟩`. -/
@[expose] def ppSixImpPNMatrix
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    @PNMatrix ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _ :=
  @PNMatrix.mk ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
    Order.ParadefiniteSix.upsetB

/-- Definitional expansion of `ppSixImpPNMatrix`. -/
theorem ppSixImpPNMatrix_def
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    ppSixImpPNMatrix impOp =
      @PNMatrix.mk ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
        Order.ParadefiniteSix.upsetB := rfl

/-- Designated truth values of `ppSixImpPNMatrix impOp`. -/
theorem ppSixImpPNMatrix_designated
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix) :
    @PNMatrix.designated ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (ppSixImpPNMatrix impOp) = Order.ParadefiniteSix.upsetB := rfl

private noncomputable def extendVarImpBotAux {P : Type*}
    (s : MultiStructure ppImpLang Order.ParadefiniteSix)
    (htot : @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix s)
    (p : P) (a c : Order.ParadefiniteSix) : ppImpLang.Term P → Order.ParadefiniteSix
  | .var _ => a
  | .func f' ts => by
      classical
      exact if Term.func f' ts = ppImpImp (Term.var p) ppImpBot then c
        else if Term.func f' ts = (ppImpBot : ppImpLang.Term P) then .ef
        else (@MultiStructure.isTotal_iff ppImpLang Order.ParadefiniteSix s |>.mp htot f'
          fun i ↦ extendVarImpBotAux s htot p a c (ts i)).choose

/-- One-variable plus constant valuation extension lemma on a total multialgebra extending
`ppLang` on `Order.ParadefiniteSix`: given `c ∈ multiFunMap ppImpImpSym ![a, .ef]`, there exists
a valuation mapping `var p` to `a`, `ppImpBot` to `.ef`, and `ppImpImp (var p) ppImpBot` to `c`.
-/
theorem exists_isValuation_var_imp_bot {P : Type*}
    (s : MultiStructure ppImpLang Order.ParadefiniteSix)
    (htot : @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix s)
    (hext : ∀ {n : ℕ} (f : ppLang.Functions n) (a : Fin n → Order.ParadefiniteSix),
      @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix s n
        (ppToPPImp.onFunction f) a = {Structure.funMap f a})
    (p : P) {a c : Order.ParadefiniteSix}
    (hc : c ∈ @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix s 2
      ppImpImpSym ![a, .ef]) :
    ∃ v : ppImpLang.Term P → Order.ParadefiniteSix,
      @MultiStructure.IsValuation ppImpLang Order.ParadefiniteSix P s v ∧
      v (Term.var p) = a ∧ v ppImpBot = .ef ∧ v (ppImpImp (Term.var p) ppImpBot) = c := by
  classical
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix := s
  let v := extendVarImpBotAux s htot p a c
  have hbot_ne : (ppImpBot : ppImpLang.Term P) ≠ ppImpImp (Term.var p) ppImpBot := fun h ↦ by
    cases h
  have hvp : v (Term.var p) = a := rfl
  have hvbot : v ppImpBot = .ef := by
    change (if (ppImpBot : ppImpLang.Term P) = ppImpImp (Term.var p) ppImpBot then c
      else if (ppImpBot : ppImpLang.Term P) = ppImpBot then .ef else _) = .ef
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbot_ne), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hvimp : v (ppImpImp (Term.var p) ppImpBot) = c := by
    change (if ppImpImp (Term.var p) ppImpBot = ppImpImp (Term.var p) ppImpBot then c else _) = c
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  refine ⟨v, (MultiStructure.isValuation_iff v).mpr fun {n} f' ts ↦ ?_, hvp, hvbot, hvimp⟩
  change (if Term.func f' ts = ppImpImp (Term.var p) ppImpBot then c
    else if Term.func f' ts = (ppImpBot : ppImpLang.Term P) then .ef
    else ((MultiStructure.isTotal_iff ppImpLang Order.ParadefiniteSix).mp htot f'
      fun i ↦ v (ts i)).choose) ∈
    MultiStructure.multiFunMap f' (fun i ↦ v (ts i))
  split_ifs with himp hbot
  · rw [ppImpImp_def] at himp; cases himp
    have hargs : (fun i : Fin 2 ↦ v (![Term.var p, ppImpBot] i)) = ![a, .ef] :=
      funext fun i ↦ by fin_cases i <;> [exact hvp; exact hvbot]
    exact hargs ▸ hc
  · rw [ppImpBot_def] at hbot; cases hbot
    have hbotMap := hext (n := 0) BLNullOp.bot ![]
    have hargs : (fun i : Fin 0 ↦ v (![] i)) = ![] := Matrix.empty_eq _
    rw [hargs]
    change Order.ParadefiniteSix.ef ∈
      MultiStructure.multiFunMap (ppToPPImp.onFunction (n := 0) BLNullOp.bot) ![]
    rw [hbotMap]; exact Set.mem_singleton_iff.mpr rfl
  · exact ((MultiStructure.isTotal_iff ppImpLang Order.ParadefiniteSix).mp htot f'
      fun i ↦ v (ts i)).choose_spec

private theorem no_total_classicLike_selfExt_aux {P : Type*} [Nonempty P]
    (s : MultiStructure ppImpLang Order.ParadefiniteSix)
    (htot : @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix s)
    (hext : ∀ {n : ℕ} (f : ppLang.Functions n) (a : Fin n → Order.ParadefiniteSix),
      @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix s n
        (ppToPPImp.onFunction f) a = {Structure.funMap f a})
    (M : @PNMatrix ppImpLang Order.ParadefiniteSix s _)
    (hMdes : M.designated = Order.ParadefiniteSix.upsetB)
    (hA1 : @PNMatrix.SatisfiesWeakClassicImpCond ppImpLang Order.ParadefiniteSix s _ M ppImpImpSym)
    (hself : IsSelfExtensionalSetSet (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix s _ M P))
      :
    False := by
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix := s
  obtain ⟨p⟩ := ‹Nonempty P›
  let φ : ppImpLang.Term P := ppImpOr (Term.var p) (ppImpImp (Term.var p) ppImpBot)
  have hval_ext : ∀ (v : ppImpLang.Term P → Order.ParadefiniteSix)
      (hv : MultiStructure.IsValuation v) {n : ℕ} (f : ppLang.Functions n)
      (ts : Fin n → ppImpLang.Term P),
      v (Term.func (ppToPPImp.onFunction f) ts) = Structure.funMap f (fun i ↦ v (ts i)) := by
    intro v hv n f ts
    have hm := (MultiStructure.isValuation_iff v).mp hv (ppToPPImp.onFunction f) ts
    rw [hext f _, Set.mem_singleton_iff] at hm; exact hm
  have hval_ppBot : ∀ v, MultiStructure.IsValuation v →
      v ppImpBot = (Order.ParadefiniteSix.ef : Order.ParadefiniteSix) := fun v hv ↦
    hval_ext v hv (n := 0) BLNullOp.bot ![]
  have hval_ppTop : ∀ v, MultiStructure.IsValuation v →
      v ppImpTop = (Order.ParadefiniteSix.et : Order.ParadefiniteSix) := fun v hv ↦
    hval_ext v hv (n := 0) BLNullOp.top ![]
  have hval_ppOr : ∀ v, MultiStructure.IsValuation v →
      ∀ α β : ppImpLang.Term P, v (ppImpOr α β) = v α ⊔ v β := fun v hv α β ↦ by
    have h := hval_ext v hv (n := 2) BLBinOp.or ![α, β]
    rwa [show (fun i : Fin 2 ↦ v (![α, β] i)) = ![v α, v β] from
      funext fun i ↦ by fin_cases i <;> rfl] at h
  have hval_ppCons : ∀ v, MultiStructure.IsValuation v →
      ∀ α : ppImpLang.Term P, v (ppImpCons α) = Order.PerfectParadefiniteAlgebra.cons (v α) :=
    fun v hv α ↦ by
      have h := hval_ext v hv (n := 1) PPUnaryOp.cons ![α]
      rwa [show (fun i : Fin 1 ↦ v (![α] i)) = ![v α] from
        funext fun i ↦ by fin_cases i; rfl] at h
  rw [PNMatrix.satisfiesWeakClassicImpCond_iff] at hA1
  have hstar : M.setSetRel P ∅ {φ} := (PNMatrix.setSetRel_iff M).mpr fun v hv _ ↦ by
    refine ⟨φ, Set.mem_singleton _, ?_⟩
    rw [show φ = ppImpOr (Term.var p) (ppImpImp (Term.var p) ppImpBot) from rfl,
      hval_ppOr v hv, hMdes, Order.ParadefiniteSix.mem_upsetB_iff_le]
    by_cases hpD : v (Term.var p) ∈ Order.ParadefiniteSix.upsetB
    · exact (Order.ParadefiniteSix.mem_upsetB_iff_le _).mp hpD |>.trans le_sup_left
    · have himpSub : MultiStructure.multiFunMap ppImpImpSym ![v (Term.var p), .ef] ⊆
          Order.ParadefiniteSix.upsetB := by
        simpa only [hMdes] using (hA1 (v (Term.var p)) .ef).mpr
          (by simpa only [hMdes] using Or.inl hpD)
      have hm := (MultiStructure.isValuation_iff v).mp hv ppImpImpSym ![Term.var p, ppImpBot]
      have hargs : (fun i : Fin 2 ↦ v (![Term.var p, ppImpBot] i)) =
          ![v (Term.var p), .ef] :=
        funext fun i ↦ by
          fin_cases i
          · rfl
          · exact hval_ppBot v hv
      rw [hargs] at hm
      exact (Order.ParadefiniteSix.mem_upsetB_iff_le _).mp (himpSub hm) |>.trans le_sup_right
  have heqv_phi_top : logEquivSetSet (M.setSetRel P) φ ppImpTop :=
    (logEquivSetSet_iff _ _ _).mpr
      ⟨(PNMatrix.setSetRel_iff M).mpr fun v hv _ ↦
        ⟨ppImpTop, Set.mem_singleton _, by rw [hval_ppTop v hv, hMdes]; simp⟩,
       (PNMatrix.setSetRel_iff M).mpr fun v hv _ ↦
        (PNMatrix.setSetRel_iff M).mp hstar v hv (fun _ h ↦ False.elim h)⟩
  have hcongr := (isSelfExtensionalSetSet_iff _).mp hself
    (ppToPPImp.onFunction (n := 1) PPUnaryOp.cons) ![φ] ![ppImpTop]
    (fun i ↦ by fin_cases i; exact heqv_phi_top)
  rw [logEquivSetSet_iff] at hcongr
  have hconsTop : M.setSetRel P ∅ {ppImpCons ppImpTop} :=
    (PNMatrix.setSetRel_iff M).mpr fun v hv _ ↦
    ⟨ppImpCons ppImpTop, Set.mem_singleton _,
      by rw [hval_ppCons v hv, hval_ppTop v hv, Order.ParadefiniteSix.cons_et, hMdes]; simp⟩
  have hnotSub : ¬ MultiStructure.multiFunMap ppImpImpSym ![Order.ParadefiniteSix.b, .ef] ⊆
      M.designated := fun hsub ↦ by
    rcases (hA1 .b .ef).mp hsub with hb | hef <;> [exact hb (by simp [hMdes]); simp [hMdes] at hef]
  obtain ⟨c, hc, hc_not⟩ := Set.not_subset.mp hnotSub
  obtain ⟨v, hv, hvp, _, hvimp⟩ := exists_isValuation_var_imp_bot s htot hext p hc
  obtain ⟨δ, hδ, hδD⟩ := (PNMatrix.setSetRel_iff M).mp hconsTop v hv (fun _ h ↦ False.elim h)
  rw [Set.mem_singleton_iff] at hδ; subst hδ
  obtain ⟨δ', hδ', hδ'D⟩ := (PNMatrix.setSetRel_iff M).mp hcongr.2 v hv
    (fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ]; exact hδD)
  rw [Set.mem_singleton_iff] at hδ'; subst hδ'
  change v (ppImpCons φ) ∈ M.designated at hδ'D
  rw [hval_ppCons v hv,
    show φ = ppImpOr (Term.var p) (ppImpImp (Term.var p) ppImpBot) from rfl,
    hval_ppOr v hv, hvp, hvimp, hMdes, Order.ParadefiniteSix.mem_upsetB_iff_le] at hδ'D
  rw [hMdes, Order.ParadefiniteSix.mem_upsetB_iff_le] at hc_not
  cases c with
  | ef | f | n => exact absurd hδ'D (by decide)
  | b | t | et => exact hc_not (by decide)

/-- **Impossibility Theorem (`thm:noexist`)**: for any nonempty variable type `P` and any total
`ppImpLang`-multialgebra `s` on `Order.ParadefiniteSix` extending the `ppLang` operations, the
PNmatrix `⟨s, upsetB⟩` cannot simultaneously satisfy weak classic-like implication `(A1)` and
self-extensionality `(A2)`. -/
theorem no_total_classicLike_selfExt_ppSix {P : Type*} [Nonempty P]
    (s : MultiStructure ppImpLang Order.ParadefiniteSix)
    (htot : @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix s)
    (hext : ∀ {n : ℕ} (f : ppLang.Functions n) (a : Fin n → Order.ParadefiniteSix),
      @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix s n
        (ppToPPImp.onFunction f) a = {Structure.funMap f a}) :
    let M : @PNMatrix ppImpLang Order.ParadefiniteSix s _ :=
      @PNMatrix.mk ppImpLang Order.ParadefiniteSix s _ Order.ParadefiniteSix.upsetB
    ¬ (@PNMatrix.SatisfiesWeakClassicImpCond ppImpLang Order.ParadefiniteSix s _ M ppImpImpSym ∧
        IsSelfExtensionalSetSet (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix s _ M P)) :=
  fun ⟨hA1, hself⟩ ↦ no_total_classicLike_selfExt_aux s htot hext _ rfl hA1 hself

/-- Corollary of `no_total_classicLike_selfExt_ppSix`: when `[Nontrivial P]`, no total
multialgebra expansion `s` of `Order.ParadefiniteSix` makes `ppImpImpTerm` a classic-like
implication in a self-extensional logic. -/
theorem no_total_isClassicLike_selfExt_ppSix {P : Type*} [Nontrivial P]
    (s : MultiStructure ppImpLang Order.ParadefiniteSix)
    (htot : @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix s)
    (hext : ∀ {n : ℕ} (f : ppLang.Functions n) (a : Fin n → Order.ParadefiniteSix),
      @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix s n
        (ppToPPImp.onFunction f) a = {Structure.funMap f a}) :
    let M : @PNMatrix ppImpLang Order.ParadefiniteSix s _ :=
      @PNMatrix.mk ppImpLang Order.ParadefiniteSix s _ Order.ParadefiniteSix.upsetB
    ¬ (IsClassicLikeImplication ppImpImpTerm
          (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix s _ M P) ∧
        IsSelfExtensionalSetSet (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix s _ M P)) := by
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix := s
  intro M ⟨hcl, hself⟩
  have hsharp : M.SatisfiesClassicImpCond ppImpImpSym := by
    rw [← M.isClassicLikeImplication_iff_satisfiesClassicImpCond (P :=
      P) htot ppImpImpSym]; exact hcl
  exact no_total_classicLike_selfExt_ppSix s htot hext
    ⟨hsharp.satisfiesWeakClassicImpCond_of_isTotal htot, hself⟩

/-- Totality sharpness counterexample for `no_total_classicLike_selfExt_ppSix`: if we allow a
partial multialgebra expansion (`impOp a c = {.f}` when `a ∈ upsetB ∧ c ∉ upsetB`, and `∅`
otherwise), then `⟨ppImpMultiStruct impOp, upsetB⟩` satisfies `SatisfiesWeakClassicImpCond`,
`IsClassicLikeImplication`, and `IsSelfExtensionalSetSet` simultaneously (admitting no
valuations). -/
theorem exists_partial_ppSix_classicLike_selfExt {P : Type*} [Nonempty P] :
    ∃ impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix,
      @PNMatrix.SatisfiesWeakClassicImpCond ppImpLang Order.ParadefiniteSix
        (ppImpMultiStruct impOp) _ (ppSixImpPNMatrix impOp) ppImpImpSym ∧
      IsClassicLikeImplication ppImpImpTerm
        (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
          (ppSixImpPNMatrix impOp) P) ∧
      IsSelfExtensionalSetSet
        (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
          (ppSixImpPNMatrix impOp) P) := by
  classical
  let impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix :=
    fun a c ↦ if a ∈ Order.ParadefiniteSix.upsetB ∧ c ∉ Order.ParadefiniteSix.upsetB
      then {.f} else ∅
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix := ppImpMultiStruct impOp
  let M : PNMatrix ppImpLang Order.ParadefiniteSix := ppSixImpPNMatrix impOp
  have hweak : M.SatisfiesWeakClassicImpCond ppImpImpSym := by
    rw [PNMatrix.satisfiesWeakClassicImpCond_iff]; intro a c
    rw [ppSixImpPNMatrix_designated, ppImpMultiStruct_multiFunMap_imp]
    dsimp only [impOp]; split_ifs with h
    · exact ⟨fun hsub ↦ False.elim (by have hf := hsub rfl; simp at hf),
        fun h0 ↦ h0.elim (fun hna ↦ False.elim (hna h.1)) (fun hc ↦ False.elim (h.2 hc))⟩
    · refine ⟨fun _ ↦ by by_contra hnot; push Not at hnot; exact h hnot, fun _ _ hx ↦ hx.elim⟩
  have hnoval : ∀ v : ppImpLang.Term P → Order.ParadefiniteSix, ¬ MultiStructure.IsValuation v := by
    intro v hv; obtain ⟨p⟩ := ‹Nonempty P›
    have hm := (MultiStructure.isValuation_iff v).mp hv ppImpImpSym ![Term.var p, Term.var p]
    rw [show (fun i : Fin 2 ↦ v (![Term.var p, Term.var p] i)) =
        ![v (Term.var p), v (Term.var p)] from funext fun i ↦ by fin_cases i <;> rfl,
      ppImpMultiStruct_multiFunMap_imp] at hm
    dsimp only [impOp] at hm; split_ifs at hm with h
    · exact h.2 h.1
    · exact hm
  have huniv : ∀ Γ Δ : Set (ppImpLang.Term P), M.setSetRel P Γ Δ := fun Γ Δ ↦
    (PNMatrix.setSetRel_iff M).mpr fun v hv _ ↦ False.elim (hnoval v hv)
  refine ⟨impOp, hweak,
    (isClassicLikeImplication_iff _ _).mpr fun _ _ _ _ ↦ ⟨fun _ ↦ huniv _ _, fun _ ↦ huniv _ _⟩,
    (isSelfExtensionalSetSet_iff _).mpr fun {n} f ts₁ ts₂ _ ↦
      (logEquivSetSet_iff _ _ _).mpr ⟨huniv _ _, huniv _ _⟩⟩

end MultialgebraExpansions

/-! ### 2. The Full Classic-Like Implication PNmatrix $\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}$ -/

section FullClassicImp

/-- The maximal classic-like implication multioperation $\Rightarrow_{\mathsf{A1}}$ on
`Order.ParadefiniteSix`: `upsetB` whenever `a ∉ upsetB ∨ c ∈ upsetB`, and `upsetBᶜ` otherwise. -/
@[expose] noncomputable def fullClassicImpOp (a c : Order.ParadefiniteSix) :
    Set Order.ParadefiniteSix := by
  classical
  exact if a ∉ Order.ParadefiniteSix.upsetB ∨ c ∈ Order.ParadefiniteSix.upsetB then
    Order.ParadefiniteSix.upsetB
  else {x | x ∉ Order.ParadefiniteSix.upsetB}

/-- Definitional expansion of `fullClassicImpOp`. -/
theorem fullClassicImpOp_def (a c : Order.ParadefiniteSix) :
    fullClassicImpOp a c = by
      classical
      exact if a ∉ Order.ParadefiniteSix.upsetB ∨ c ∈ Order.ParadefiniteSix.upsetB then
        Order.ParadefiniteSix.upsetB
      else {x | x ∉ Order.ParadefiniteSix.upsetB} := rfl

/-- Membership characterization for `fullClassicImpOp`. -/
@[simp, grind =]
theorem mem_fullClassicImpOp_iff (a c d : Order.ParadefiniteSix) :
    d ∈ fullClassicImpOp a c ↔
      (d ∈ Order.ParadefiniteSix.upsetB ↔
        (a ∉ Order.ParadefiniteSix.upsetB ∨ c ∈ Order.ParadefiniteSix.upsetB)) := by
  classical
  dsimp only [fullClassicImpOp]; split_ifs with h
  · exact ⟨fun hd ↦ ⟨fun _ ↦ h, fun _ ↦ hd⟩, fun heqv ↦ heqv.mpr h⟩
  · exact ⟨fun hd ↦ ⟨fun hd' ↦ False.elim (hd hd'), fun hh ↦ False.elim (h hh)⟩,
      fun heqv hd ↦ h (heqv.mp hd)⟩

/-- The multialgebra $\mathbf{PP}_6^{\Rightarrow_{\mathsf{A1}}}$ (`ppSixFullImpMultiStruct`). -/
@[expose, instance_reducible] noncomputable def ppSixFullImpMultiStruct :
    MultiStructure ppImpLang Order.ParadefiniteSix :=
  ppImpMultiStruct fullClassicImpOp

/-- Definitional expansion of `ppSixFullImpMultiStruct`. -/
theorem ppSixFullImpMultiStruct_def :
    ppSixFullImpMultiStruct = ppImpMultiStruct fullClassicImpOp := rfl

/-- The PNmatrix $\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}$ (`ppSixFullImpMatrix`). -/
@[expose] noncomputable def ppSixFullImpMatrix :
    @PNMatrix ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _ :=
  ppSixImpPNMatrix fullClassicImpOp

/-- Definitional expansion of `ppSixFullImpMatrix`. -/
theorem ppSixFullImpMatrix_def : ppSixFullImpMatrix = ppSixImpPNMatrix fullClassicImpOp := rfl

/-- `ppSixFullImpMultiStruct` is total. -/
theorem ppSixFullImp_isTotal :
    @MultiStructure.IsTotal ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct := by
  rw [ppSixFullImpMultiStruct_def, ppImpMultiStruct_isTotal_iff]; intro a c
  by_cases h : a ∉ Order.ParadefiniteSix.upsetB ∨ c ∈ Order.ParadefiniteSix.upsetB
  · exact ⟨.et, (mem_fullClassicImpOp_iff a c .et).mpr ⟨fun _ ↦ h, fun _ ↦ by simp⟩⟩
  · exact ⟨.ef, (mem_fullClassicImpOp_iff a c .ef).mpr
      ⟨fun hef ↦ False.elim (by simp at hef), fun hc ↦ False.elim (h hc)⟩⟩

/-- `ppSixFullImpMatrix` satisfies the sharp classic-like implication condition `(A1)*`. -/
theorem ppSixFullImp_satisfiesClassicImpCond :
    @PNMatrix.SatisfiesClassicImpCond ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
      ppSixFullImpMatrix ppImpImpSym := by
  rw [@PNMatrix.satisfiesClassicImpCond_iff ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct
    _ ppSixFullImpMatrix ppImpImpSym]
  intro a c
  refine ⟨fun hac d hd ↦ ?_, fun ⟨ha, hc⟩ d hd hdD ↦ ?_⟩
  · rw [ppSixFullImpMatrix_def, ppSixImpPNMatrix_designated]
    rw [ppSixFullImpMultiStruct_def, ppImpMultiStruct_multiFunMap_imp,
      mem_fullClassicImpOp_iff] at hd
    exact hd.mpr hac
  · rw [ppSixFullImpMatrix_def, ppSixImpPNMatrix_designated] at hdD
    rw [ppSixFullImpMultiStruct_def, ppImpMultiStruct_multiFunMap_imp,
      mem_fullClassicImpOp_iff] at hd
    exact (hd.mp hdD).elim (fun hna ↦ hna ha) hc

/-- `ppSixFullImpMatrix` satisfies the weak classic-like implication condition `(A1)`. -/
theorem ppSixFullImp_satisfiesWeakClassicImpCond :
    @PNMatrix.SatisfiesWeakClassicImpCond ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
      ppSixFullImpMatrix ppImpImpSym :=
  @PNMatrix.SatisfiesClassicImpCond.satisfiesWeakClassicImpCond_of_isTotal ppImpLang
    Order.ParadefiniteSix ppSixFullImpMultiStruct _ ppSixFullImpMatrix ppImpImpSym
    ppSixFullImp_isTotal ppSixFullImp_satisfiesClassicImpCond

/-- `ppImpImpTerm` is a classic-like implication in `ppSixFullImpMatrix.setSetRel P`. -/
theorem ppSixFullImp_isClassicLike (P : Type*) :
    IsClassicLikeImplication ppImpImpTerm
      (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
        ppSixFullImpMatrix P) := by
  rw [ppImpImpTerm_def, ppImpImp_def]
  exact @PNMatrix.isClassicLikeImplication_of_satisfiesClassicImpCond ppImpLang P
    Order.ParadefiniteSix ppSixFullImpMultiStruct _ ppSixFullImpMatrix ppImpImpSym
    ppSixFullImp_satisfiesClassicImpCond

/-- `ppSixFullImpMatrix.setSetRel P` is NOT self-extensional for any nonempty `P`. -/
theorem ppSixFullImp_not_selfExtensional {P : Type*} [Nonempty P] :
    ¬ IsSelfExtensionalSetSet
      (@PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
        ppSixFullImpMatrix P) := fun hself ↦
  no_total_classicLike_selfExt_ppSix ppSixFullImpMultiStruct ppSixFullImp_isTotal
    (ppImpMultiStruct_extends_ppLang fullClassicImpOp)
    ⟨ppSixFullImp_satisfiesWeakClassicImpCond, hself⟩

end FullClassicImp

/-! ### 3. Analytic $\textsc{Set-Set}$ Calculus
$\mathsf{R}_{\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}}$ and Minimality -/

section FullClassicImpCalculus

variable {P : Type*}

/-- Classical implication rule $\mathsf{r}_1^{\mathcal{CL}}$:
$\{q\} \triangleright \{p \Rightarrow q\}$. -/
@[expose] def clImpRule1 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var q}, {ppImpImp (Term.var p) (Term.var q)}⟩

/-- Definitional expansion of `clImpRule1`. -/
theorem clImpRule1_def (p q : P) :
    clImpRule1 p q = ⟨{Term.var q}, {ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

/-- Classical implication rule $\mathsf{r}_2^{\mathcal{CL}}$:
$\varnothing \triangleright \{p, p \Rightarrow q\}$. -/
@[expose] def clImpRule2 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {Term.var p, ppImpImp (Term.var p) (Term.var q)}⟩

/-- Definitional expansion of `clImpRule2`. -/
theorem clImpRule2_def (p q : P) :
    clImpRule2 p q = ⟨∅, {Term.var p, ppImpImp (Term.var p) (Term.var q)}⟩ := rfl

/-- Classical implication rule $\mathsf{r}_3^{\mathcal{CL}}$:
$\{p, p \Rightarrow q\} \triangleright \{q\}$. -/
@[expose] def clImpRule3 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpImp (Term.var p) (Term.var q)}, {Term.var q}⟩

/-- Definitional expansion of `clImpRule3`. -/
theorem clImpRule3_def (p q : P) :
    clImpRule3 p q = ⟨{Term.var p, ppImpImp (Term.var p) (Term.var q)}, {Term.var q}⟩ := rfl

/-- The 40-rule $\{p, {\sim}p, {\circ}p\}$-analytic $\textsc{Set-Set}$ calculus
$\mathsf{R}_{\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}}$ over schema variables `p q : P`. -/
@[expose] def fullClassicImpCalc (p q : P) : SetSetCalculus ppImpLang P where
  schemas :=
    (SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
      {clImpRule1 p q, clImpRule2 p q, clImpRule3 p q}

/-- Definitional expansion of `fullClassicImpCalc`. -/
theorem fullClassicImpCalc_def (p q : P) :
    fullClassicImpCalc p q =
      ⟨(SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
        {clImpRule1 p q, clImpRule2 p q, clImpRule3 p q}⟩ := rfl

/-- Schemas of `fullClassicImpCalc`. -/
@[simp, grind =]
theorem fullClassicImpCalc_schemas (p q : P) :
    (fullClassicImpCalc p q).schemas =
      (SetSetRule.mapLanguage ppToPPImp '' (ppCalc p q).schemas) ∪
        {clImpRule1 p q, clImpRule2 p q, clImpRule3 p q} := rfl

/-- `fullClassicImpCalc p q` is finitary. -/
theorem fullClassicImpCalc_isFinitary (p q : P) : (fullClassicImpCalc p q).IsFinitary := by
  rintro r (⟨r₀, hr₀, rfl⟩ | hr)
  · obtain ⟨hp, hc⟩ := ppCalc_isFinitary p q r₀ hr₀
    exact ⟨hp.image _, hc.image _⟩
  · rcases hr with rfl | rfl | rfl
    · exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
    · exact ⟨Set.finite_empty, (Set.finite_singleton _).insert _⟩
    · exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩

/-- `fullClassicImpCalc p q` has finitely many schemas. -/
theorem fullClassicImpCalc_finite_schemas (p q : P) : (fullClassicImpCalc p q).schemas.Finite := by
  have hfde : (fdeCalc p q).schemas.Finite := by
    rw [fdeCalc_schemas]; iterate 17 apply Set.Finite.insert
    exact Set.finite_singleton _
  have hpp : (ppCalc p q).schemas.Finite := by
    rw [ppCalc_schemas]; refine (hfde.image _).union ?_
    iterate 18 apply Set.Finite.insert
    exact Set.finite_singleton _
  rw [fullClassicImpCalc_schemas]
  exact (hpp.image _).union (((Set.finite_singleton _).insert _).insert _)

/-- Soundness of a `SetSetCalculus` with respect to a `PNMatrix`. -/
def SetSetCalculus.SoundForPNMatrix {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] [Nonempty A]
    (R : SetSetCalculus L P) (M : PNMatrix L A) : Prop :=
  ∀ r ∈ R.schemas, M.setSetRel P r.premises r.conclusions

/-- Definitional expansion of `SetSetCalculus.SoundForPNMatrix`. -/
theorem SetSetCalculus.soundForPNMatrix_def {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] [Nonempty A]
    (R : SetSetCalculus L P) (M : PNMatrix L A) :
    R.SoundForPNMatrix M = ∀ r ∈ R.schemas, M.setSetRel P r.premises r.conclusions := by rfl

/-- Characterization of `SetSetCalculus.SoundForPNMatrix`. -/
@[simp, grind =]
theorem SetSetCalculus.soundForPNMatrix_iff {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] [Nonempty A]
    (R : SetSetCalculus L P) (M : PNMatrix L A) :
    R.SoundForPNMatrix M ↔ ∀ r ∈ R.schemas, M.setSetRel P r.premises r.conclusions := by rfl

/-- Soundness of `SetSetDerivIn` with respect to any `PNMatrix` making `R` sound. -/
theorem SetSetDerivIn.sound_pnMatrix {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] [Nonempty A]
    {R : SetSetCalculus L P} {M : PNMatrix L A} (hsound : R.SoundForPNMatrix M)
    {S Γ Δ : Set (L.Term P)} (d : SetSetDerivIn R S Γ Δ) :
    M.setSetRel P Γ Δ := by
  induction d with
  | overlap h => exact M.setSetRel_overlap h
  | @step Γ Δ r σ hr hpre _ _ ih =>
    have hM := M.setSetRel_subst σ (hsound r hr)
    rw [PNMatrix.setSetRel_iff] at hM ⊢
    intro v hv hvΓ
    obtain ⟨χ, ⟨δ, hδ, rfl⟩, hχD⟩ := hM v hv fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hvΓ _ (hpre γ hγ)
    exact (PNMatrix.setSetRel_iff M).mp (ih δ hδ) v hv fun ψ hψ ↦
      hψ.elim (fun h ↦ h ▸ hχD) (hvΓ ψ)

/-- Soundness of `SetSetProvable R` with respect to any `PNMatrix` making `R` sound. -/
theorem SetSetCalculus.sound_pnMatrix {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] [Nonempty A]
    {R : SetSetCalculus L P} {M : PNMatrix L A} (hsound : R.SoundForPNMatrix M)
    {Γ Δ : Set (L.Term P)} (h : SetSetProvable R Γ Δ) :
    M.setSetRel P Γ Δ :=
  let ⟨d⟩ := h; d.sound_pnMatrix hsound

/-- Any `ppImpMultiStruct impOp`-valuation `v` agrees with algebraic `ppLang`-realization
along `ppToPPImp`. -/
theorem ppToPPImp_realize_eq_val
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (v : ppImpLang.Term P → Order.ParadefiniteSix)
    (hv : @MultiStructure.IsValuation ppImpLang Order.ParadefiniteSix P (ppImpMultiStruct impOp) v)
    (t : ppLang.Term P) :
    v (ppToPPImp.onTerm t) = t.realize (fun x ↦ v (Term.var x)) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    have hm := (@MultiStructure.isValuation_iff ppImpLang Order.ParadefiniteSix P
      (ppImpMultiStruct impOp) v).mp hv (ppToPPImp.onFunction f) (fun i ↦ ppToPPImp.onTerm (ts i))
    rw [ppImpMultiStruct_extends_ppLang impOp f _, Set.mem_singleton_iff] at hm
    change v (Term.func (ppToPPImp.onFunction f) (fun i ↦ ppToPPImp.onTerm (ts i))) =
      Structure.funMap f (fun i ↦ (ts i).realize (fun x ↦ v (Term.var x)))
    rw [hm]; exact congrArg (Structure.funMap f) (funext ih)

/-- Any rule of `ppCalc p q` mapped along `ppToPPImp` is sound in `ppSixImpPNMatrix impOp`. -/
theorem ppCalc_map_sound_ppSixImpPNMatrix
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    {p q : P} {r₀ : SetSetRule ppLang P} (hr₀ : r₀ ∈ (ppCalc p q).schemas) :
    @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (ppSixImpPNMatrix impOp) P
      (r₀.mapLanguage ppToPPImp).premises (r₀.mapLanguage ppToPPImp).conclusions := by
  have h0 := (LogicalMatrix.setSetRel_iff ppSixMatrix).mp (ppCalc_sound p q r₀ hr₀)
  rw [@PNMatrix.setSetRel_iff ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
    P (ppSixImpPNMatrix impOp)]
  intro v hv hvpre
  obtain ⟨δ, hδ, hδD⟩ := h0 (fun x ↦ v (Term.var x)) fun γ hγ ↦ by
    rw [← ppToPPImp_realize_eq_val impOp v hv γ]
    exact hvpre (ppToPPImp.onTerm γ) ⟨γ, hγ, rfl⟩
  exact ⟨ppToPPImp.onTerm δ, ⟨δ, hδ, rfl⟩, (ppToPPImp_realize_eq_val impOp v hv δ).symm ▸ hδD⟩

/-- Soundness of the three classical implication rules `clImpRule1`, `clImpRule2`, `clImpRule3` in
any PNmatrix whose implication satisfies `SatisfiesClassicImpCond`. -/
theorem clImpRules_sound_of_satisfiesClassicImpCond {A : Type*}
    [MultiStructure ppImpLang A] [Nonempty A] {M : PNMatrix ppImpLang A}
    (hA1 : M.SatisfiesClassicImpCond ppImpImpSym) (p q : P) :
    M.setSetRel P (clImpRule1 p q).premises (clImpRule1 p q).conclusions ∧
    M.setSetRel P (clImpRule2 p q).premises (clImpRule2 p q).conclusions ∧
    M.setSetRel P (clImpRule3 p q).premises (clImpRule3 p q).conclusions := by
  have hcl : IsClassicLikeImplication ppImpImpTerm (M.setSetRel P) := by
    rw [ppImpImpTerm_def, ppImpImp_def]
    exact M.isClassicLikeImplication_of_satisfiesClassicImpCond hA1
  rw [isClassicLikeImplication_iff] at hcl
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hcl {Term.var q} ∅ (Term.var p) (Term.var q)).mp
      (M.setSetRel_overlap ⟨Term.var q, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩)
    simpa only [clImpRule1, ppImpImpTerm_applyBin, insert_empty_eq_singleton] using h1
  · have h2 := (hcl ∅ {Term.var p} (Term.var p) (Term.var q)).mp
      (M.setSetRel_overlap ⟨Term.var p, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩)
    rw [ppImpImpTerm_applyBin, Set.pair_comm] at h2; exact h2
  · have h3 := (hcl {ppImpImp (Term.var p) (Term.var q)} ∅ (Term.var p) (Term.var q)).mpr (by
      rw [ppImpImpTerm_applyBin]
      exact M.setSetRel_overlap ⟨ppImpImp (Term.var p) (Term.var q), rfl, Set.mem_insert _ _⟩)
    simpa only [clImpRule3, insert_empty_eq_singleton] using h3

/-- `fullClassicImpCalc p q` is sound for `ppSixFullImpMatrix`. -/
theorem fullClassicImpCalc_sound (p q : P) :
    @SetSetCalculus.SoundForPNMatrix P ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
      (fullClassicImpCalc p q) ppSixFullImpMatrix := by
  rw [@SetSetCalculus.soundForPNMatrix_iff P ppImpLang Order.ParadefiniteSix
    ppSixFullImpMultiStruct _ (fullClassicImpCalc p q) ppSixFullImpMatrix]
  rintro r (⟨r₀, hr₀, rfl⟩ | hr)
  · exact ppCalc_map_sound_ppSixImpPNMatrix fullClassicImpOp hr₀
  · have h3 := @clImpRules_sound_of_satisfiesClassicImpCond P Order.ParadefiniteSix
      ppSixFullImpMultiStruct _ ppSixFullImpMatrix ppSixFullImp_satisfiesClassicImpCond p q
    rcases hr with rfl | rfl | rfl <;> [exact h3.1; exact h3.2.1; exact h3.2.2]

/-- Excluded middle `∅ ▷ {p ∨ (p ⇒ ⊥)}` is derivable in `fullClassicImpCalc p q` (`p ≠ q`). -/
theorem fullClassicImpCalc_excluded_middle {p q : P} (hpq : p ≠ q) (φ : ppImpLang.Term P) :
    SetSetProvable (fullClassicImpCalc p q) ∅ {ppImpOr φ (ppImpImp φ ppImpBot)} := by
  classical
  let σ₁ : P → ppImpLang.Term P := fun x ↦ if x = p then φ else ppImpBot
  let σ₂ : P → ppImpLang.Term P := fun x ↦ if x = p then φ else ppImpImp φ ppImpBot
  have hσ₁p : σ₁ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ₁q : σ₁ q = ppImpBot := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  have hσ₂p : σ₂ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hσ₂q : σ₂ q = ppImpImp φ ppImpBot := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  let r13 : SetSetRule ppImpLang P := (fdeRule13 p q).mapLanguage (ppToPPImp.comp dmToPP)
  let r14 : SetSetRule ppImpLang P := (fdeRule14 p q).mapLanguage (ppToPPImp.comp dmToPP)
  have hmem : ∀ r₀ ∈ (fdeCalc p q).schemas,
      r₀.mapLanguage (ppToPPImp.comp dmToPP) ∈ (fullClassicImpCalc p q).schemas := fun r₀ hr₀ ↦ by
    refine Set.mem_union_left _ ⟨r₀.mapLanguage dmToPP, Set.mem_union_left _ ⟨r₀, hr₀, rfl⟩, ?_⟩
    ext t <;> simp [SetSetRule.mapLanguage_def, LHom.comp_onTerm]
  have hr13 : r13 ∈ (fullClassicImpCalc p q).schemas := hmem _ (by simp [fdeCalc_def])
  have hr14 : r14 ∈ (fullClassicImpCalc p q).schemas := hmem _ (by simp [fdeCalc_def])
  refine ⟨SetSetDerivIn.step (clImpRule2 p q) σ₁ (Set.mem_union_right _ (Or.inr (Or.inl rfl)))
    (fun _ h ↦ False.elim h) (fun _ _ ↦ trivial) fun δ hδ ↦ ?_⟩
  exact if hδp : δ = Term.var p then by
    subst hδp
    refine SetSetDerivIn.step r13 σ₂ hr13 (fun γ hγ ↦ ?_) (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    · have hγ' : γ ∈ (ppToPPImp.comp dmToPP).onTerm '' {Term.var p} := hγ
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hγ'
      subst hγ'
      change σ₂ p ∈ insert (σ₁ p) ∅
      rw [hσ₂p, hσ₁p]; exact Set.mem_insert _ _
    · have hδ'' : δ' ∈ (ppToPPImp.comp dmToPP).onTerm '' {dmOr (Term.var p) (Term.var q)} := hδ'
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hδ''
      subst hδ''
      exact SetSetDerivIn.overlap ⟨ppImpOr φ (ppImpImp φ ppImpBot),
        by simp [LHom.comp_onTerm, hσ₂p, hσ₂q], rfl⟩
  else by
    have hδq : δ = ppImpImp (Term.var p) (Term.var q) := by
      simp only [clImpRule2, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
      exact hδ.resolve_left hδp
    subst hδq
    refine SetSetDerivIn.step r14 σ₂ hr14 (fun γ hγ ↦ ?_) (fun _ _ ↦ trivial) fun δ' hδ' ↦ ?_
    · have hγ' : γ ∈ (ppToPPImp.comp dmToPP).onTerm '' {Term.var q} := hγ
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hγ'
      subst hγ'
      have hsub1 : (ppImpImp (Term.var p) (Term.var q)).subst σ₁ = ppImpImp φ ppImpBot := by
        simp [hσ₁p, hσ₁q]
      have hsub2 : ((ppToPPImp.comp dmToPP).onTerm (Term.var q)).subst σ₂ =
        ppImpImp φ ppImpBot := by
        simpa [LHom.comp_onTerm] using hσ₂q
      rw [hsub1, hsub2]; exact Set.mem_insert _ _
    · have hδ'' : δ' ∈ (ppToPPImp.comp dmToPP).onTerm '' {dmOr (Term.var p) (Term.var q)} := hδ'
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hδ''
      subst hδ''
      exact SetSetDerivIn.overlap ⟨ppImpOr φ (ppImpImp φ ppImpBot),
        by simp [LHom.comp_onTerm, hσ₂p, hσ₂q], rfl⟩

/-- Any bounded partition `bp` over `S` for a calculus `R` containing `fullClassicImpCalc p q`
(`p ≠ q`) induces a `DeMorganClosed` structure on `bp.T` over `Γ₀ ⊆ S`. -/
theorem pp_to_ppImp_mk_deMorganClosed
    {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    {p q : P} (hpq : p ≠ q) (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    {Γ₀ : Set (ppImpLang.Term P)} (hΓ₀S : Γ₀ ⊆ S)
    (hnegS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpNeg φ ∈ S) :
    DeMorganClosed ⟨ppImpBot, ppImpTop, ppImpNeg, ppImpAnd, ppImpOr⟩ Γ₀ bp.T := by
  let F : deMorganLang →ᴸ ppImpLang := ppToPPImp.comp dmToPP
  refine mk_deMorganClosed bp hpq F ⟨ppImpBot, ppImpTop, ppImpNeg, ppImpAnd, ppImpOr⟩
    (fun r hr ↦ hfull ?_) (by simp [F, LHom.comp_onTerm]) (by simp [F, LHom.comp_onTerm])
    (fun _ ↦ by simp [F, LHom.comp_onTerm]) (fun _ _ ↦ by simp [F, LHom.comp_onTerm])
    (fun _ _ ↦ by simp [F, LHom.comp_onTerm])
    ppImpBot_subst ppImpTop_subst ppImpNeg_subst ppImpAnd_subst ppImpOr_subst hΓ₀S hnegS
  refine Set.mem_union_left _ ⟨r.mapLanguage dmToPP, Set.mem_union_left _ ⟨r, hr, rfl⟩, ?_⟩
  ext t <;> simp [F, SetSetRule.mapLanguage_def, LHom.comp_onTerm]

end FullClassicImpCalculus

end MatrixLogic
