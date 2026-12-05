module

public import PaperLib.Logic.MatrixLogic.ClassicImplicationCalculi
public import PaperLib.Logic.MatrixLogic.Disjunction

/-!
# Total Refinement Calculi, Disjunction Lifting, and Minimality over Six-Valued Paradefinite Logic

This module develops completeness, analyticity, disjunction lifting, and minimality results for
refinements of the full classic-like implication PNmatrix `MatrixLogic.ppSixFullImpMatrix`
($\mathfrak{M}^{\Rightarrow_{\mathsf{A1}}}$):

1. **Six-valued discriminators and refinement rules**: `ppSixDiscPos`, `ppSixDiscNeg`,
   `ppSixDisc_subset`, `refinementRule`, `refinementRule_isFinitary`,
   `refinementRule_sound_of_not_mem`.
2. **Total refinement completeness and analyticity**: `refinementCalc`, `refinementCalc_isFinitary`,
   `refinementCalc_finite_schemas`, `refinementCalc_sound_of_subset`,
   `refinementCalc_complete_and_analytic`, and `fullClassicImpCalc_complete_and_analytic`.
3. **Disjunction lifting and minimality**: Shoesmith–Smiley $\textsc{Set-Fmla}$ disjunction lifting
   `fullClassicImpCalc_disjLift_eq` and minimality `ppSixFullImp_le_of_isExpansion_isClassicLike`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace MatrixLogic

private theorem LHom_onTerm_func {L₁ L₂ : Language.{u, v}} {P : Type*} (F : L₁ →ᴸ L₂)
    {n : ℕ} (f : L₁.Functions n) (ts : Fin n → L₁.Term P) :
    F.onTerm (.func f ts) = .func (F.onFunction f) (fun i ↦ F.onTerm (ts i)) := rfl

private theorem insert_empty_eq_singleton {α : Type*} (x : α) :
    insert x (∅ : Set α) = {x} :=
  Set.ext fun _ ↦ by simp

/-! ### 1. Six-Valued Discriminators and General Total Refinement Completeness -/

section TotalRefinementCompleteness

variable {P : Type*}

/-- Positive discriminator set $\Omega_d$ for `d : Order.ParadefiniteSix`. -/
@[expose] def ppSixDiscPos : Order.ParadefiniteSix → Set (ppImpLang.Term Unit)
  | .ef => {ppImpCons (Term.var ())} | .f => {ppImpNeg (Term.var ())} | .n => ∅
  | .b => {Term.var (), ppImpNeg (Term.var ())} | .t => {Term.var ()}
  | .et => {Term.var (), ppImpCons (Term.var ())}

/-- Definitional expansion of `ppSixDiscPos`. -/
theorem ppSixDiscPos_def (d : Order.ParadefiniteSix) :
    ppSixDiscPos d = match d with
      | .ef => {ppImpCons (Term.var ())} | .f => {ppImpNeg (Term.var ())} | .n => ∅
      | .b => {Term.var (), ppImpNeg (Term.var ())} | .t => {Term.var ()}
      | .et => {Term.var (), ppImpCons (Term.var ())} := by cases d <;> rfl

@[simp] theorem ppSixDiscPos_ef : ppSixDiscPos .ef = {ppImpCons (Term.var ())} := rfl

@[simp] theorem ppSixDiscPos_f : ppSixDiscPos .f = {ppImpNeg (Term.var ())} := rfl

@[simp] theorem ppSixDiscPos_n : ppSixDiscPos .n = (∅ : Set (ppImpLang.Term Unit)) := rfl

@[simp] theorem ppSixDiscPos_b : ppSixDiscPos .b = {Term.var (), ppImpNeg (Term.var ())} := rfl

@[simp] theorem ppSixDiscPos_t : ppSixDiscPos .t = {Term.var ()} := rfl

@[simp] theorem ppSixDiscPos_et :
    ppSixDiscPos .et = {Term.var (), ppImpCons (Term.var ())} := rfl

/-- Negative discriminator set $\mho_d$ for `d : Order.ParadefiniteSix`. -/
@[expose] def ppSixDiscNeg : Order.ParadefiniteSix → Set (ppImpLang.Term Unit)
  | .ef => {Term.var ()} | .f => {ppImpCons (Term.var ()), Term.var ()}
  | .n => {Term.var (), ppImpCons (Term.var ()), ppImpNeg (Term.var ())}
  | .b => {ppImpCons (Term.var ())} | .t => {ppImpCons (Term.var ()), ppImpNeg (Term.var ())}
  | .et => ∅

/-- Definitional expansion of `ppSixDiscNeg`. -/
theorem ppSixDiscNeg_def (d : Order.ParadefiniteSix) :
    ppSixDiscNeg d = match d with
      | .ef => {Term.var ()} | .f => {ppImpCons (Term.var ()), Term.var ()}
      | .n => {Term.var (), ppImpCons (Term.var ()), ppImpNeg (Term.var ())}
      | .b => {ppImpCons (Term.var ())} | .t => {ppImpCons (Term.var ()), ppImpNeg (Term.var ())}
      | .et => ∅ := by cases d <;> rfl

@[simp] theorem ppSixDiscNeg_ef : ppSixDiscNeg .ef = {Term.var ()} := rfl

@[simp] theorem ppSixDiscNeg_f : ppSixDiscNeg .f = {ppImpCons (Term.var ()), Term.var ()} := rfl

@[simp] theorem ppSixDiscNeg_n :
    ppSixDiscNeg .n = {Term.var (), ppImpCons (Term.var ()), ppImpNeg (Term.var ())} := rfl

@[simp] theorem ppSixDiscNeg_b : ppSixDiscNeg .b = {ppImpCons (Term.var ())} := rfl

@[simp] theorem ppSixDiscNeg_t :
    ppSixDiscNeg .t = {ppImpCons (Term.var ()), ppImpNeg (Term.var ())} := rfl

@[simp] theorem ppSixDiscNeg_et : ppSixDiscNeg .et = (∅ : Set (ppImpLang.Term Unit)) := rfl

/-- Every formula in `ppSixDiscPos d ∪ ppSixDiscNeg d` lies in `{var (), ppImpNeg (var ()),
ppImpCons (var ())}`. -/
theorem ppSixDisc_subset (d : Order.ParadefiniteSix) :
    ppSixDiscPos d ⊆ {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} ∧
    ppSixDiscNeg d ⊆ {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} := by
  constructor <;> intro x hx <;>
    cases d <;> simp only [ppSixDiscPos_ef, ppSixDiscPos_f, ppSixDiscPos_n, ppSixDiscPos_b,
      ppSixDiscPos_t, ppSixDiscPos_et, ppSixDiscNeg_ef, ppSixDiscNeg_f, ppSixDiscNeg_n,
      ppSixDiscNeg_b, ppSixDiscNeg_t, ppSixDiscNeg_et, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at hx ⊢ <;> tauto

/-- Refinement rule schema eliminating entry `c` from `a ⇒ d`:
`Ω_a(p), Ω_d(q), Ω_c(p ⇒ q) ▷ ℧_a(p), ℧_d(q), ℧_c(p ⇒ q)`. -/
@[expose] def refinementRule (a d c : Order.ParadefiniteSix) (p q : P) :
    SetSetRule ppImpLang P where
  premises :=
    (fun θ ↦ θ.applyUnary (Term.var p)) '' ppSixDiscPos a ∪
    (fun θ ↦ θ.applyUnary (Term.var q)) '' ppSixDiscPos d ∪
    (fun θ ↦ θ.applyUnary (ppImpImp (Term.var p) (Term.var q))) '' ppSixDiscPos c
  conclusions :=
    (fun θ ↦ θ.applyUnary (Term.var p)) '' ppSixDiscNeg a ∪
    (fun θ ↦ θ.applyUnary (Term.var q)) '' ppSixDiscNeg d ∪
    (fun θ ↦ θ.applyUnary (ppImpImp (Term.var p) (Term.var q))) '' ppSixDiscNeg c

/-- Definitional expansion of `refinementRule`. -/
theorem refinementRule_def (a d c : Order.ParadefiniteSix) (p q : P) :
    refinementRule a d c p q =
      ⟨(fun θ ↦ θ.applyUnary (Term.var p)) '' ppSixDiscPos a ∪
        (fun θ ↦ θ.applyUnary (Term.var q)) '' ppSixDiscPos d ∪
        (fun θ ↦ θ.applyUnary (ppImpImp (Term.var p) (Term.var q))) '' ppSixDiscPos c,
       (fun θ ↦ θ.applyUnary (Term.var p)) '' ppSixDiscNeg a ∪
        (fun θ ↦ θ.applyUnary (Term.var q)) '' ppSixDiscNeg d ∪
        (fun θ ↦ θ.applyUnary (ppImpImp (Term.var p) (Term.var q))) '' ppSixDiscNeg c⟩ := rfl

/-- Finitariness of `refinementRule`. -/
theorem refinementRule_isFinitary (a d c : Order.ParadefiniteSix) (p q : P) :
    (refinementRule a d c p q).IsFinitary := by
  have hsubFin : ∀ {s : Set (ppImpLang.Term Unit)},
      s ⊆ {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} → s.Finite :=
    fun hs ↦ (((Set.finite_singleton _).insert _).insert _).subset hs
  exact ⟨((hsubFin (ppSixDisc_subset a).1).image _ |>.union
      ((hsubFin (ppSixDisc_subset d).1).image _)).union
      ((hsubFin (ppSixDisc_subset c).1).image _),
    ((hsubFin (ppSixDisc_subset a).2).image _ |>.union
      ((hsubFin (ppSixDisc_subset d).2).image _)).union
      ((hsubFin (ppSixDisc_subset c).2).image _)⟩

/-- The $\textsc{Set-Set}$ calculus obtained from `fullClassicImpCalc p q` by adjoining the
refinement rules for every triple `(a, d, c)` with `c ∈ fullClassicImpOp a d \ impOp a d`. -/
@[expose] def refinementCalc
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (p q : P) : SetSetCalculus ppImpLang P where
  schemas :=
    (fullClassicImpCalc p q).schemas ∪
      {r | ∃ a d c : Order.ParadefiniteSix,
        c ∈ fullClassicImpOp a d ∧ c ∉ impOp a d ∧ r = refinementRule a d c p q}

/-- Definitional expansion of `refinementCalc`. -/
theorem refinementCalc_def
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (p q : P) :
    refinementCalc impOp p q =
      ⟨(fullClassicImpCalc p q).schemas ∪
        {r | ∃ a d c : Order.ParadefiniteSix,
          c ∈ fullClassicImpOp a d ∧ c ∉ impOp a d ∧ r = refinementRule a d c p q}⟩ := rfl

/-- Schemas of `refinementCalc`. -/
@[simp, grind =]
theorem refinementCalc_schemas
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (p q : P) :
    (refinementCalc impOp p q).schemas =
      (fullClassicImpCalc p q).schemas ∪
        {r | ∃ a d c : Order.ParadefiniteSix,
          c ∈ fullClassicImpOp a d ∧ c ∉ impOp a d ∧ r = refinementRule a d c p q} := rfl

/-- `refinementCalc impOp p q` is finitary. -/
theorem refinementCalc_isFinitary
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (p q : P) : (refinementCalc impOp p q).IsFinitary := by
  rintro r (hr | ⟨a, d, c, _, _, rfl⟩)
  · exact fullClassicImpCalc_isFinitary p q r hr
  · exact refinementRule_isFinitary a d c p q

/-- `refinementCalc impOp p q` has finitely many schemas. -/
theorem refinementCalc_finite_schemas
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (p q : P) : (refinementCalc impOp p q).schemas.Finite := by
  rw [refinementCalc_schemas]
  refine (fullClassicImpCalc_finite_schemas p q).union ((Set.finite_range fun t :
    Order.ParadefiniteSix × Order.ParadefiniteSix × Order.ParadefiniteSix ↦
      refinementRule t.1 t.2.1 t.2.2 p q).subset ?_)
  rintro r ⟨a, d, c, _, _, rfl⟩; exact ⟨(a, d, c), rfl⟩

private def decodeSix : Bool → Bool → Bool → Order.ParadefiniteSix
  | true, false, true => .et | false, true, true => .ef
  | true, false, false => .t | false, true, false => .f
  | true, true, false => .b | false, false, false => .n
  | true, true, true => .et | false, false, true => .ef

private def validTripleB (a b c : Bool) : Bool := (!c || a || b) && !(c && a && b)

private theorem decodeSix_inv (a b c : Bool) (hv : validTripleB a b c = true) :
    InvolutionLattice.inv (decodeSix a b c) = decodeSix b a c := by revert a b c; decide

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

private theorem disc_pos_realize_upsetB (d x : Order.ParadefiniteSix)
    (hvar : Term.var () ∈ ppSixDiscPos d → x ∈ Order.ParadefiniteSix.upsetB)
    (hneg_p : ppImpNeg (Term.var ()) ∈ ppSixDiscPos d →
      InvolutionLattice.inv x ∈ Order.ParadefiniteSix.upsetB)
    (hcons_p : ppImpCons (Term.var ()) ∈ ppSixDiscPos d →
      Order.PerfectParadefiniteAlgebra.cons x ∈ Order.ParadefiniteSix.upsetB)
    (hvar_n : Term.var () ∈ ppSixDiscNeg d → x ∉ Order.ParadefiniteSix.upsetB)
    (hneg_n : ppImpNeg (Term.var ()) ∈ ppSixDiscNeg d →
      InvolutionLattice.inv x ∉ Order.ParadefiniteSix.upsetB)
    (hcons_n : ppImpCons (Term.var ()) ∈ ppSixDiscNeg d →
      Order.PerfectParadefiniteAlgebra.cons x ∉ Order.ParadefiniteSix.upsetB) :
    x = d := by
  simp only [Order.ParadefiniteSix.mem_upsetB_iff_le] at hvar hneg_p hcons_p hvar_n hneg_n hcons_n
  cases d
  · have hc := hcons_p (by simp); have hv := hvar_n (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hc hv; decide)
  · have hn := hneg_p (by simp); have hc := hcons_n (by simp); have hv := hvar_n (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hn hc hv; decide)
  · have hv := hvar_n (by simp); have hc := hcons_n (by simp); have hn := hneg_n (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hv hc hn; decide)
  · have hv := hvar (by simp); have hn := hneg_p (by simp); have hc := hcons_n (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hv hn hc; decide)
  · have hv := hvar (by simp); have hc := hcons_n (by simp); have hn := hneg_n (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hv hc hn; decide)
  · have hv := hvar (by simp); have hc := hcons_p (by simp)
    cases x <;> first | rfl | exact False.elim (by revert hv hc; decide)

private theorem decodeSix_disc_matches (a y c : Bool) (hv : validTripleB a y c = true) :
    (Term.var () ∈ ppSixDiscPos (decodeSix a y c) → a = true) ∧
    (ppImpNeg (Term.var ()) ∈ ppSixDiscPos (decodeSix a y c) → y = true) ∧
    (ppImpCons (Term.var ()) ∈ ppSixDiscPos (decodeSix a y c) → c = true) ∧
    (Term.var () ∈ ppSixDiscNeg (decodeSix a y c) → a = false) ∧
    (ppImpNeg (Term.var ()) ∈ ppSixDiscNeg (decodeSix a y c) → y = false) ∧
    (ppImpCons (Term.var ()) ∈ ppSixDiscNeg (decodeSix a y c) → c = false) := by
  have h12 : (Term.var () : ppImpLang.Term Unit) ≠ ppImpNeg (Term.var ()) := fun h ↦ by cases h
  have h13 : (Term.var () : ppImpLang.Term Unit) ≠ ppImpCons (Term.var ()) := fun h ↦ by cases h
  have h23 : (ppImpNeg (Term.var ()) : ppImpLang.Term Unit) ≠ ppImpCons (Term.var ()) :=
    fun h ↦ by cases h
  cases a <;> cases y <;> cases c <;>
    simp only [validTripleB, decodeSix, ppSixDiscPos_ef, ppSixDiscPos_f, ppSixDiscPos_n,
      ppSixDiscPos_b, ppSixDiscPos_t, ppSixDiscPos_et, ppSixDiscNeg_ef, ppSixDiscNeg_f,
      ppSixDiscNeg_n, ppSixDiscNeg_b, ppSixDiscNeg_t, ppSixDiscNeg_et,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      h12, h13, h23, h12.symm, h13.symm, h23.symm,
      Bool.false_eq_true, Bool.true_eq_false, imp_self, or_self, or_false, false_or,
      IsEmpty.forall_iff, and_self] at hv ⊢

private theorem applyUnary_ppImpNeg_eq (φ : ppImpLang.Term P) :
    (ppImpNeg (Term.var ())).applyUnary φ = ppImpNeg φ := by
  rw [Term.applyUnary_def, ppImpNeg_subst]; rfl

private theorem applyUnary_ppImpCons_eq (φ : ppImpLang.Term P) :
    (ppImpCons (Term.var ())).applyUnary φ = ppImpCons φ := by
  rw [Term.applyUnary_def, ppImpCons_subst]; rfl

private theorem applyUnary_ppSixDisc_mem_S {φ : ppImpLang.Term P} {Γ₀ S : Set (ppImpLang.Term P)}
    (hΓ₀ : φ ∈ Γ₀) (hΓ₀S : Γ₀ ⊆ S)
    (hnegS : ∀ {ψ}, ψ ∈ Γ₀ → ppImpNeg ψ ∈ S) (hconsS : ∀ {ψ}, ψ ∈ Γ₀ → ppImpCons ψ ∈ S)
    {d : Order.ParadefiniteSix} {θ : ppImpLang.Term Unit}
    (hθ : θ ∈ ppSixDiscPos d ∨ θ ∈ ppSixDiscNeg d) :
    θ.applyUnary φ ∈ S := by
  have hsub : θ ∈ ({Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} :
      Set (ppImpLang.Term Unit)) :=
    hθ.elim (fun h ↦ (ppSixDisc_subset d).1 h) (fun h ↦ (ppSixDisc_subset d).2 h)
  rcases hsub with rfl | rfl | rfl
  · rw [Term.applyUnary_var]; exact hΓ₀S hΓ₀
  · rw [applyUnary_ppImpNeg_eq]; exact hnegS hΓ₀
  · rw [applyUnary_ppImpCons_eq]; exact hconsS hΓ₀

/-- Soundness of `refinementRule a d c p q` for `ppSixImpPNMatrix impOp` if `c ∉ impOp a d`. -/
theorem refinementRule_sound_of_not_mem
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    {a d c : Order.ParadefiniteSix} (hc : c ∉ impOp a d) (p q : P) :
    @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (ppSixImpPNMatrix impOp) P
      (refinementRule a d c p q).premises (refinementRule a d c p q).conclusions := by
  rw [@PNMatrix.setSetRel_iff ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
    P (ppSixImpPNMatrix impOp)]
  intro v hv hvpre; by_contra hnot; push Not at hnot
  have hval_u : ∀ (f : ppLang.Functions 1) (α : ppImpLang.Term P),
      v (Term.func (ppToPPImp.onFunction f) ![α]) = Structure.funMap f ![v α] := fun f α ↦ by
    have hm := (@MultiStructure.isValuation_iff ppImpLang Order.ParadefiniteSix P
      (ppImpMultiStruct impOp) v).mp hv (ppToPPImp.onFunction f) ![α]
    rw [show (fun i : Fin 1 ↦ v (![α] i)) = ![v α] from funext fun i ↦ by fin_cases i; rfl,
      ppImpMultiStruct_extends_ppLang impOp (n := 1) f ![v α], Set.mem_singleton_iff] at hm
    exact hm
  have hmatch : ∀ (y : Order.ParadefiniteSix) (α : ppImpLang.Term P),
      (∀ θ ∈ ppSixDiscPos y, v (θ.applyUnary α) ∈ Order.ParadefiniteSix.upsetB) →
      (∀ θ ∈ ppSixDiscNeg y, v (θ.applyUnary α) ∉ Order.ParadefiniteSix.upsetB) →
      v α = y := fun y α hp hn ↦
    disc_pos_realize_upsetB y (v α)
      (fun h ↦ by simpa [Term.applyUnary_var] using hp _ h)
      (fun h ↦ by
        have hpθ := hp _ h; rw [applyUnary_ppImpNeg_eq] at hpθ
        have h1 : v (ppImpNeg α) = InvolutionLattice.inv (v α) := hval_u PPUnaryOp.neg α
        rwa [← h1])
      (fun h ↦ by
        have hpθ := hp _ h; rw [applyUnary_ppImpCons_eq] at hpθ
        have h1 : v (ppImpCons α) = Order.PerfectParadefiniteAlgebra.cons (v α) :=
          hval_u PPUnaryOp.cons α
        rwa [← h1])
      (fun h ↦ by simpa [Term.applyUnary_var] using hn _ h)
      (fun h ↦ by
        have hnθ := hn _ h; rw [applyUnary_ppImpNeg_eq] at hnθ
        have h1 : v (ppImpNeg α) = InvolutionLattice.inv (v α) := hval_u PPUnaryOp.neg α
        rwa [← h1])
      (fun h ↦ by
        have hnθ := hn _ h; rw [applyUnary_ppImpCons_eq] at hnθ
        have h1 : v (ppImpCons α) = Order.PerfectParadefiniteAlgebra.cons (v α) :=
          hval_u PPUnaryOp.cons α
        rwa [← h1])
  have hva := hmatch a (Term.var p)
    (fun θ hθ ↦ hvpre _ (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)))
    (fun θ hθ ↦ hnot _ (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)))
  have hvd := hmatch d (Term.var q)
    (fun θ hθ ↦ hvpre _ (Or.inl (Or.inr ⟨θ, hθ, rfl⟩)))
    (fun θ hθ ↦ hnot _ (Or.inl (Or.inr ⟨θ, hθ, rfl⟩)))
  have hvc := hmatch c (ppImpImp (Term.var p) (Term.var q))
    (fun θ hθ ↦ hvpre _ (Or.inr ⟨θ, hθ, rfl⟩)) (fun θ hθ ↦ hnot _ (Or.inr ⟨θ, hθ, rfl⟩))
  have hm := (@MultiStructure.isValuation_iff ppImpLang Order.ParadefiniteSix P
    (ppImpMultiStruct impOp) v).mp hv ppImpImpSym ![Term.var p, Term.var q]
  rw [show (fun i : Fin 2 ↦ v (![Term.var p, Term.var q] i)) = ![v (Term.var p), v (Term.var q)]
      from funext fun i ↦ by fin_cases i <;> rfl, ppImpMultiStruct_multiFunMap_imp] at hm
  change v (ppImpImp (Term.var p) (Term.var q)) ∈ impOp (v (Term.var p)) (v (Term.var q)) at hm
  rw [hva, hvd, hvc] at hm; exact hc hm

/-- Soundness of `refinementCalc impOp p q` for `ppSixImpPNMatrix impOp` whenever `impOp` refines
`fullClassicImpOp`. -/
theorem refinementCalc_sound_of_subset
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (hsub : ∀ a d : Order.ParadefiniteSix, impOp a d ⊆ fullClassicImpOp a d) (p q : P) :
    @SetSetCalculus.SoundForPNMatrix P ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (refinementCalc impOp p q) (ppSixImpPNMatrix impOp) := by
  have href : @PNMatrix.IsRefinement ppImpLang Order.ParadefiniteSix _
      (ppImpMultiStruct impOp) ppSixFullImpMultiStruct (ppSixImpPNMatrix impOp)
      ppSixFullImpMatrix := by
    rw [@PNMatrix.isRefinement_iff ppImpLang Order.ParadefiniteSix _ (ppImpMultiStruct impOp)
      ppSixFullImpMultiStruct (ppSixImpPNMatrix impOp) ppSixFullImpMatrix]
    refine ⟨rfl, fun {n} f a ↦ ?_⟩
    match n, f with
    | 2, DMImpBinOp.imp => exact hsub (a 0) (a 1)
    | 0, BLNullOp.bot | 0, BLNullOp.top | 1, PPUnaryOp.neg | 1, PPUnaryOp.cons
    | 2, DMImpBinOp.and | 2, DMImpBinOp.or => exact Set.Subset.rfl
  have hanti := @PNMatrix.setSetRel_anti_of_isRefinement ppImpLang Order.ParadefiniteSix _ P
    (ppImpMultiStruct impOp) ppSixFullImpMultiStruct (ppSixImpPNMatrix impOp)
    ppSixFullImpMatrix href
  rw [@SetSetCalculus.soundForPNMatrix_iff P ppImpLang Order.ParadefiniteSix
    (ppImpMultiStruct impOp) _ (refinementCalc impOp p q) (ppSixImpPNMatrix impOp)]
  rintro r (hr | ⟨a, d, c, _, hcnot, rfl⟩)
  · have hfullSound := fullClassicImpCalc_sound p q
    rw [@SetSetCalculus.soundForPNMatrix_iff P ppImpLang Order.ParadefiniteSix
      ppSixFullImpMultiStruct _ (fullClassicImpCalc p q) ppSixFullImpMatrix] at hfullSound
    exact hanti _ _ (hfullSound r hr)
  · exact refinementRule_sound_of_not_mem impOp hcnot p q

private noncomputable def extendValAux
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty)
    (Γ₀ : Set (ppImpLang.Term P)) (valOf : ppImpLang.Term P → Order.ParadefiniteSix) :
    ppImpLang.Term P → Order.ParadefiniteSix
  | .var x => valOf (Term.var x)
  | @Term.func _ _ n f ts => by
      classical
      exact if Term.func f ts ∈ Γ₀ then valOf (Term.func f ts)
        else match n, f with
          | 0, BLNullOp.bot => ⊥ | 0, BLNullOp.top => ⊤
          | 1, PPUnaryOp.neg =>
              InvolutionLattice.inv (extendValAux impOp htot Γ₀ valOf (ts 0))
          | 1, PPUnaryOp.cons =>
              Order.PerfectParadefiniteAlgebra.cons (extendValAux impOp htot Γ₀ valOf (ts 0))
          | 2, DMImpBinOp.and =>
              extendValAux impOp htot Γ₀ valOf (ts 0) ⊓ extendValAux impOp htot Γ₀ valOf (ts 1)
          | 2, DMImpBinOp.or =>
              extendValAux impOp htot Γ₀ valOf (ts 0) ⊔ extendValAux impOp htot Γ₀ valOf (ts 1)
          | 2, DMImpBinOp.imp =>
              (htot (extendValAux impOp htot Γ₀ valOf (ts 0))
                (extendValAux impOp htot Γ₀ valOf (ts 1))).choose

private theorem extendValAux_eq_valOf
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty)
    (Γ₀ : Set (ppImpLang.Term P)) (valOf : ppImpLang.Term P → Order.ParadefiniteSix)
    {φ : ppImpLang.Term P} (hφ : φ ∈ Γ₀) :
    extendValAux impOp htot Γ₀ valOf φ = valOf φ := by
  classical
  cases φ with
  | var _ => rfl
  | func f ts =>
    unfold extendValAux
    exact ite_eq_left_iff.mpr fun h ↦ absurd hφ h

private theorem extendValAux_func_notMem
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty)
    (Γ₀ : Set (ppImpLang.Term P)) (valOf : ppImpLang.Term P → Order.ParadefiniteSix)
    {n : ℕ} (f : ppImpLang.Functions n) (ts : Fin n → ppImpLang.Term P)
    (hmem : Term.func f ts ∉ Γ₀) :
    extendValAux impOp htot Γ₀ valOf (Term.func f ts) ∈
      @MultiStructure.multiFunMap ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) n f
        (fun i ↦ extendValAux impOp htot Γ₀ valOf (ts i)) := by
  classical
  match n, f with
  | 0, BLNullOp.bot =>
    change (if Term.func (L := ppImpLang) (l := 0) BLNullOp.bot ts ∈ Γ₀ then valOf _ else
      (⊥ : Order.ParadefiniteSix)) ∈ ({⊥} : Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 0, BLNullOp.top =>
    change (if Term.func (L := ppImpLang) (l := 0) BLNullOp.top ts ∈ Γ₀ then valOf _ else
      (⊤ : Order.ParadefiniteSix)) ∈ ({⊤} : Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 1, PPUnaryOp.neg =>
    change (if Term.func (L := ppImpLang) (l := 1) PPUnaryOp.neg ts ∈ Γ₀ then valOf _ else
      InvolutionLattice.inv (extendValAux impOp htot Γ₀ valOf (ts 0))) ∈
      ({InvolutionLattice.inv (extendValAux impOp htot Γ₀ valOf (ts 0))} :
        Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 1, PPUnaryOp.cons =>
    change (if Term.func (L := ppImpLang) (l := 1) PPUnaryOp.cons ts ∈ Γ₀ then valOf _ else
      Order.PerfectParadefiniteAlgebra.cons (extendValAux impOp htot Γ₀ valOf (ts 0))) ∈
      ({Order.PerfectParadefiniteAlgebra.cons (extendValAux impOp htot Γ₀ valOf (ts 0))} :
        Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 2, DMImpBinOp.and =>
    change (if Term.func (L := ppImpLang) (l := 2) DMImpBinOp.and ts ∈ Γ₀ then valOf _ else
      extendValAux impOp htot Γ₀ valOf (ts 0) ⊓
        extendValAux impOp htot Γ₀ valOf (ts 1)) ∈
      ({extendValAux impOp htot Γ₀ valOf (ts 0) ⊓
        extendValAux impOp htot Γ₀ valOf (ts 1)} : Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 2, DMImpBinOp.or =>
    change (if Term.func (L := ppImpLang) (l := 2) DMImpBinOp.or ts ∈ Γ₀ then valOf _ else
      extendValAux impOp htot Γ₀ valOf (ts 0) ⊔
        extendValAux impOp htot Γ₀ valOf (ts 1)) ∈
      ({extendValAux impOp htot Γ₀ valOf (ts 0) ⊔
        extendValAux impOp htot Γ₀ valOf (ts 1)} : Set Order.ParadefiniteSix)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact Set.mem_singleton_iff.mpr rfl
  | 2, DMImpBinOp.imp =>
    change (if Term.func (L := ppImpLang) (l := 2) DMImpBinOp.imp ts ∈ Γ₀ then valOf _ else
      (htot (extendValAux impOp htot Γ₀ valOf (ts 0))
        (extendValAux impOp htot Γ₀ valOf (ts 1))).choose) ∈
      impOp (extendValAux impOp htot Γ₀ valOf (ts 0))
        (extendValAux impOp htot Γ₀ valOf (ts 1))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; exact (htot _ _).choose_spec
  | _ + 3, f => exact PEmpty.elim f

private theorem ppRule_mem_of_full {p q : P} {R : SetSetCalculus ppImpLang P}
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    {r₀ : SetSetRule ppLang P} (hr₀ : r₀ ∈ (ppCalc p q).schemas) :
    r₀.mapLanguage ppToPPImp ∈ R.schemas :=
  hfull (Set.mem_union_left _ ⟨r₀, hr₀, rfl⟩)

private theorem bp_ppRule_single {p q : P} {R : SetSetCalculus ppImpLang P}
    {S : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    {r₀ : SetSetRule ppLang P} (hr₀ : r₀ ∈ (ppCalc p q).schemas) (σ : P → ppImpLang.Term P)
    (hpre : ∀ γ ∈ r₀.premises, (ppToPPImp.onTerm γ).subst σ ∈ bp.T)
    {δ₀ : ppLang.Term P} (hcon : r₀.conclusions = {δ₀})
    (hS : (ppToPPImp.onTerm δ₀).subst σ ∈ S) :
    (ppToPPImp.onTerm δ₀).subst σ ∈ bp.T :=
  bp.rule_single (ppRule_mem_of_full hfull hr₀) σ (fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hpre γ hγ)
    (by rw [SetSetRule.mapLanguage_conclusions, hcon, Set.image_singleton]) hS

private theorem bp_ppRule_pair {p q : P} {R : SetSetCalculus ppImpLang P}
    {S : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    {r₀ : SetSetRule ppLang P} (hr₀ : r₀ ∈ (ppCalc p q).schemas) (σ : P → ppImpLang.Term P)
    (hpre : ∀ γ ∈ r₀.premises, (ppToPPImp.onTerm γ).subst σ ∈ bp.T)
    {δ₁ δ₂ : ppLang.Term P} (hcon : r₀.conclusions = {δ₁, δ₂})
    (hS1 : (ppToPPImp.onTerm δ₁).subst σ ∈ S) (hS2 : (ppToPPImp.onTerm δ₂).subst σ ∈ S) :
    (ppToPPImp.onTerm δ₁).subst σ ∈ bp.T ∨ (ppToPPImp.onTerm δ₂).subst σ ∈ bp.T :=
  bp.rule_pair (ppRule_mem_of_full hfull hr₀) σ (fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hpre γ hγ)
    (by rw [SetSetRule.mapLanguage_conclusions, hcon, Set.image_pair]) hS1 hS2

private theorem validTripleB_of_props (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (h1 : c → a ∨ b) (h2 : ¬ (c ∧ a ∧ b)) :
    validTripleB (decide a) (decide b) (decide c) = true := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp_all [validTripleB]

private theorem ppRule25_conclusions (p : P) : (ppRule25 p).conclusions = ∅ := rfl

private theorem bp_ppImp_validTriple {p q : P} {R : SetSetCalculus ppImpLang P}
    {S : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas) {ψ : ppImpLang.Term P}
    (hψS : ψ ∈ S) (hnψS : ppImpNeg ψ ∈ S) (_hcψS : ppImpCons ψ ∈ S) :
    @validTripleB (@decide (ψ ∈ bp.T) (Classical.propDecidable _))
      (@decide (ppImpNeg ψ ∈ bp.T) (Classical.propDecidable _))
      (@decide (ppImpCons ψ ∈ bp.T) (Classical.propDecidable _)) = true := by
  classical
  let σ₁ : P → ppImpLang.Term P := fun _ ↦ ψ
  have h1 : ppImpCons ψ ∈ bp.T → ψ ∈ bp.T ∨ ppImpNeg ψ ∈ bp.T := fun hcT ↦ by
    simpa [σ₁, ppToPPImp_onTerm_ppNeg] using bp_ppRule_pair bp hfull (r₀ := ppRule24 p)
      (by simp [ppCalc_schemas]) σ₁ (fun γ hγ ↦ by
        have hγ' : γ ∈ ({ppCons (Term.var p)} : Set (ppLang.Term P)) := hγ
        rw [Set.mem_singleton_iff] at hγ'; subst hγ'
        simpa [σ₁, ppToPPImp_onTerm_ppCons] using hcT) rfl hψS (by simpa [σ₁] using hnψS)
  have h2 : ¬ (ppImpCons ψ ∈ bp.T ∧ ψ ∈ bp.T ∧ ppImpNeg ψ ∈ bp.T) := fun ⟨hcT, hψT, hnψT⟩ ↦
    bp.rule_empty (r := (ppRule25 p).mapLanguage ppToPPImp)
      (ppRule_mem_of_full hfull (by simp [ppCalc_schemas])) σ₁
      (fun γ hγ ↦ by
        rw [SetSetRule.mapLanguage_premises] at hγ
        rcases hγ with ⟨ξ, hξ, rfl⟩
        have hξ' : ξ ∈ ({ppCons (Term.var p), Term.var p, ppNeg (Term.var p)} :
            Set (ppLang.Term P)) := hξ
        rcases hξ' with rfl | rfl | rfl
        · simpa [σ₁, ppToPPImp_onTerm_ppCons] using hcT
        · exact hψT
        · simpa [σ₁, ppToPPImp_onTerm_ppNeg] using hnψT)
      (by rw [SetSetRule.mapLanguage_conclusions, ppRule25_conclusions, Set.image_empty])
  exact validTripleB_of_props (ψ ∈ bp.T) (ppImpNeg ψ ∈ bp.T) (ppImpCons ψ ∈ bp.T) h1 h2

private theorem bp_ppImp_and_cons {p q : P} (hpq : p ≠ q) {R : SetSetCalculus ppImpLang P}
    {S Γ₀ : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas) (hΓ₀S : Γ₀ ⊆ S)
    (hconsS : ∀ {ψ : ppImpLang.Term P}, ψ ∈ Γ₀ → ppImpCons ψ ∈ S)
    {t0 t1 : ppImpLang.Term P} (h0 : t0 ∈ Γ₀) (h1 : t1 ∈ Γ₀) (hmem : ppImpAnd t0 t1 ∈ Γ₀) :
    ppImpCons (ppImpAnd t0 t1) ∈ bp.T ↔
      (ppImpCons t0 ∈ bp.T ∧ ppImpCons t1 ∈ bp.T) ∨
        (ppImpCons t0 ∈ bp.T ∧ t0 ∉ bp.T) ∨ (ppImpCons t1 ∈ bp.T ∧ t1 ∉ bp.T) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then t0 else t1
  have hp : τ p = t0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hq : τ q = t1 := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  have hr26 : ppImpCons t0 ∈ bp.T → ppImpCons (ppImpAnd t0 t1) ∈ bp.T ∨ t0 ∈ bp.T := fun hc0 ↦ by
    simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule26 p q)
      (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
        have hγ' : γ ∈ ({ppCons (Term.var p)} : Set (ppLang.Term P)) := hγ
        rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hp])
      rfl (by simpa [τ, hp, hq] using hconsS hmem) (by simpa [τ, hp] using hΓ₀S h0)
  have hr27 : ppImpCons t1 ∈ bp.T → ppImpCons (ppImpAnd t0 t1) ∈ bp.T ∨ t1 ∈ bp.T := fun hc1 ↦ by
    simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule27 p q)
      (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
        have hγ' : γ ∈ ({ppCons (Term.var q)} : Set (ppLang.Term P)) := hγ
        rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hq])
      rfl (by simpa [τ, hp, hq] using hconsS hmem) (by simpa [τ, hq] using hΓ₀S h1)
  constructor
  · intro hT
    have h31 : ppImpCons t0 ∈ bp.T ∨ ppImpCons t1 ∈ bp.T := by
      simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule31 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
          have hγ' : γ ∈ ({ppCons (ppAnd (Term.var p) (Term.var q))} : Set (ppLang.Term P)) := hγ
          rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hp, hq] using hT)
        rfl (by simpa [τ, hp] using hconsS h0) (by simpa [τ, hq] using hconsS h1)
    rcases h31 with hc0 | hc1
    · by_cases ht0 : t0 ∈ bp.T
      · refine Or.inl ⟨hc0, ?_⟩
        simpa [τ, hq] using bp_ppRule_single bp hfull (r₀ := ppRule29 p q)
          (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
            rcases hγ with rfl | rfl <;> simpa [τ, hp, hq]) rfl (by simpa [τ, hq] using hconsS h1)
      · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
    · by_cases ht1 : t1 ∈ bp.T
      · refine Or.inl ⟨?_, hc1⟩
        simpa [τ, hp] using bp_ppRule_single bp hfull (r₀ := ppRule28 p q)
          (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
            rcases hγ with rfl | rfl <;> simpa [τ, hp, hq]) rfl (by simpa [τ, hp] using hconsS h0)
      · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
  · rintro (⟨hc0, hc1⟩ | ⟨hc0, hnt0⟩ | ⟨hc1, hnt1⟩)
    · simpa [τ, hp, hq] using bp_ppRule_single bp hfull (r₀ := ppRule30 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [τ, hp, hq])
        rfl (by simpa [τ, hp, hq] using hconsS hmem)
    · exact (hr26 hc0).resolve_right hnt0
    · exact (hr27 hc1).resolve_right hnt1

private theorem bp_ppImp_or_cons {p q : P} (hpq : p ≠ q) {R : SetSetCalculus ppImpLang P}
    {S Γ₀ : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas) (hΓ₀S : Γ₀ ⊆ S)
    (hconsS : ∀ {ψ : ppImpLang.Term P}, ψ ∈ Γ₀ → ppImpCons ψ ∈ S)
    {t0 t1 : ppImpLang.Term P} (h0 : t0 ∈ Γ₀) (h1 : t1 ∈ Γ₀) (hmem : ppImpOr t0 t1 ∈ Γ₀) :
    ppImpCons (ppImpOr t0 t1) ∈ bp.T ↔
      (ppImpCons t0 ∈ bp.T ∧ ppImpCons t1 ∈ bp.T) ∨
        (ppImpCons t0 ∈ bp.T ∧ t0 ∈ bp.T) ∨ (ppImpCons t1 ∈ bp.T ∧ t1 ∈ bp.T) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then t0 else t1
  have hp : τ p = t0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hq : τ q = t1 := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  constructor
  · intro hT
    have h33 : ppImpCons t0 ∈ bp.T ∨ ppImpCons t1 ∈ bp.T := by
      simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule33 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
          have hγ' : γ ∈ ({ppCons (ppOr (Term.var p) (Term.var q))} : Set (ppLang.Term P)) := hγ
          rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hp, hq] using hT)
        rfl (by simpa [τ, hp] using hconsS h0) (by simpa [τ, hq] using hconsS h1)
    rcases h33 with hc0 | hc1
    · by_cases ht0 : t0 ∈ bp.T
      · exact Or.inr (Or.inl ⟨hc0, ht0⟩)
      · have h37 : ppImpCons t1 ∈ bp.T ∨ t0 ∈ bp.T := by
          simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule37 p q)
            (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
              have hγ' : γ ∈ ({ppCons (ppOr (Term.var p) (Term.var q))} :
                Set (ppLang.Term P)) := hγ
              rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hp, hq] using hT)
            rfl (by simpa [τ, hq] using hconsS h1) (by simpa [τ, hp] using hΓ₀S h0)
        exact Or.inl ⟨hc0, h37.resolve_right ht0⟩
    · by_cases ht1 : t1 ∈ bp.T
      · exact Or.inr (Or.inr ⟨hc1, ht1⟩)
      · have h36 : ppImpCons t0 ∈ bp.T ∨ t1 ∈ bp.T := by
          simpa [τ, hp, hq] using bp_ppRule_pair bp hfull (r₀ := ppRule36 p q)
            (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by
              have hγ' : γ ∈ ({ppCons (ppOr (Term.var p) (Term.var q))} :
                Set (ppLang.Term P)) := hγ
              rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [τ, hp, hq] using hT)
            rfl (by simpa [τ, hp] using hconsS h0) (by simpa [τ, hq] using hΓ₀S h1)
        exact Or.inl ⟨h36.resolve_right ht1, hc1⟩
  · rintro (⟨hc0, hc1⟩ | ⟨hc0, ht0⟩ | ⟨hc1, ht1⟩)
    · simpa [τ, hp, hq] using bp_ppRule_single bp hfull (r₀ := ppRule32 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [τ, hp, hq])
        rfl (by simpa [τ, hp, hq] using hconsS hmem)
    · simpa [τ, hp, hq] using bp_ppRule_single bp hfull (r₀ := ppRule34 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [τ, hp])
        rfl (by simpa [τ, hp, hq] using hconsS hmem)
    · simpa [τ, hp, hq] using bp_ppRule_single bp hfull (r₀ := ppRule35 p q)
        (by simp [ppCalc_schemas]) τ (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simpa [τ, hq])
        rfl (by simpa [τ, hp, hq] using hconsS hmem)

private noncomputable def bpValOf {R : SetSetCalculus ppImpLang P} {S : Set (ppImpLang.Term P)}
    (bp : BoundedPartition R S) (φ : ppImpLang.Term P) : Order.ParadefiniteSix := by
  classical
  exact decodeSix (decide (φ ∈ bp.T)) (decide (ppImpNeg φ ∈ bp.T)) (decide (ppImpCons φ ∈ bp.T))

private theorem bp_ppImp_imp_iff {p q : P} (hpq : p ≠ q) {R : SetSetCalculus ppImpLang P}
    {S Γ₀ : Set (ppImpLang.Term P)} (bp : BoundedPartition R S)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas) (hΓ₀S : Γ₀ ⊆ S)
    {φ ψ : ppImpLang.Term P} (h0 : φ ∈ Γ₀) (h1 : ψ ∈ Γ₀) (hφ : ppImpImp φ ψ ∈ Γ₀) :
    ppImpImp φ ψ ∈ bp.T ↔ (φ ∈ bp.T → ψ ∈ bp.T) := by
  classical
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then φ else ψ
  have hτp : τ p = φ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hτq : τ q = ψ := ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  refine ⟨fun himpT hφT ↦ ?_, fun hfn ↦ ?_⟩
  · simpa [τ, hτp, hτq] using bp.rule_single (r := clImpRule3 p q)
      (hfull (Set.mem_union_right _ (Or.inr (Or.inr rfl)))) τ
      (fun γ hγ ↦ by rcases hγ with rfl | rfl <;> simp [τ, hτp, hτq, hφT, himpT])
      rfl (by simpa [τ, hτq] using hΓ₀S h1)
  · by_cases hφT : φ ∈ bp.T
    · simpa [τ, hτp, hτq] using bp.rule_single (r := clImpRule1 p q)
        (hfull (Set.mem_union_right _ (Or.inl rfl))) τ
        (fun γ hγ ↦ by subst hγ; simpa [τ, hτq] using hfn hφT)
        rfl (by simpa [τ, hτp, hτq] using hΓ₀S hφ)
    · have hpair : (Term.var p : ppImpLang.Term P).subst τ ∈ bp.T ∨
          (ppImpImp (Term.var p) (Term.var q)).subst τ ∈ bp.T :=
        bp.rule_pair (r := clImpRule2 p q)
          (hfull (Set.mem_union_right _ (Or.inr (Or.inl rfl)))) τ
          (fun _ hγ ↦ False.elim hγ) rfl (by simpa [τ, hτp] using hΓ₀S h0)
          (by simpa [τ, hτp, hτq] using hΓ₀S hφ)
      simpa [τ, hτp, hτq] using hpair.resolve_left (by simpa [τ, hτp] using hφT)

private theorem bp_ppImp_sem_implies_bounded
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty)
    {R : SetSetCalculus ppImpLang P} (hfin : R.IsFinitary) {p q : P} (hpq : p ≠ q)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    {Γ Δ : Set (ppImpLang.Term P)}
    (himpStep : ∀ (bp : BoundedPartition R
        (Term.sepSubtermClosure {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
          (Γ ∪ Δ))),
      Γ ⊆ bp.T → Δ ⊆ bp.F →
      ∀ {φ ψ : ppImpLang.Term P},
        φ ∈ Term.setSubtermClosure (Γ ∪ Δ) →
        ψ ∈ Term.setSubtermClosure (Γ ∪ Δ) →
        ppImpImp φ ψ ∈ Term.setSubtermClosure (Γ ∪ Δ) →
        bpValOf bp (ppImpImp φ ψ) ∈ impOp (bpValOf bp φ) (bpValOf bp ψ))
    (hM : @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (ppSixImpPNMatrix impOp) P Γ Δ) :
    SetSetProvableIn R
      (Term.sepSubtermClosure {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
        (Γ ∪ Δ)) Γ Δ := by
  classical
  let Θ : Set (ppImpLang.Term Unit) :=
    {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
  let Γ₀ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
  by_contra hnot
  have hΓ₀S : Γ₀ ⊆ S := Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ)
  obtain ⟨bp, hΓT, hΔF⟩ := exists_bounded_partition hfin
    ((Set.subset_union_left.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S)
    ((Set.subset_union_right.trans (Term.subset_setSubtermClosure _)).trans hΓ₀S) hnot
  have hnegS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpNeg φ ∈ S := fun hφ ↦
    Or.inr ⟨ppImpNeg (Term.var ()), Or.inr (Or.inl rfl), _, hφ, (applyUnary_ppImpNeg_eq _).symm⟩
  have hconsS : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ → ppImpCons φ ∈ S := fun hφ ↦
    Or.inr ⟨ppImpCons (Term.var ()), Or.inr (Or.inr rfl), _, hφ, (applyUnary_ppImpCons_eq _).symm⟩
  let σ₁ : ppImpLang.Term P → P → ppImpLang.Term P := fun ψ _ ↦ ψ
  have hcl := pp_to_ppImp_mk_deMorganClosed bp hpq hfull hΓ₀S hnegS
  have hvalid : ∀ {ψ : ppImpLang.Term P}, ψ ∈ Γ₀ →
      validTripleB (decide (ψ ∈ bp.T)) (decide (ppImpNeg ψ ∈ bp.T))
        (decide (ppImpCons ψ ∈ bp.T)) = true := fun hψ ↦
    bp_ppImp_validTriple bp hfull (hΓ₀S hψ) (hnegS hψ) (hconsS hψ)
  have hvalOf_mem : ∀ {φ : ppImpLang.Term P}, φ ∈ Γ₀ →
      (bpValOf bp φ ∈ Order.ParadefiniteSix.upsetB ↔ φ ∈ bp.T) := fun {φ} hφ ↦ by
    have hvc := hvalid hφ
    change decodeSix _ _ _ ∈ Order.ParadefiniteSix.upsetB ↔ _
    rw [Order.ParadefiniteSix.mem_upsetB_iff]
    by_cases a : φ ∈ bp.T <;> by_cases b : ppImpNeg φ ∈ bp.T <;>
      by_cases c : ppImpCons φ ∈ bp.T <;>
      simp only [a, b, c, decide_true, decide_false] at hvc ⊢ <;>
      decide
  let v := extendValAux impOp htot Γ₀ (bpValOf bp)
  have hv_val : @MultiStructure.IsValuation ppImpLang Order.ParadefiniteSix P
      (ppImpMultiStruct impOp) v := by
    rw [@MultiStructure.isValuation_iff ppImpLang Order.ParadefiniteSix P (ppImpMultiStruct impOp)]
    intro n f ts; by_cases hmem : Term.func f ts ∈ Γ₀
    · have hv_eq : v (Term.func f ts) = bpValOf bp (Term.func f ts) :=
        extendValAux_eq_valOf impOp htot Γ₀ (bpValOf bp) hmem
      have hts_mem : ∀ i : Fin n, ts i ∈ Γ₀ := fun i ↦ Term.isSubterm_mem_setSubtermClosure
        ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) hmem
      have hts_eq : (fun i : Fin n ↦ v (ts i)) = fun i ↦ bpValOf bp (ts i) :=
        funext fun i ↦ extendValAux_eq_valOf impOp htot Γ₀ (bpValOf bp) (hts_mem i)
      rw [hv_eq, hts_eq]
      match n, f with
      | 0, BLNullOp.bot =>
        have heq : Term.func (L := ppImpLang) (l := 0) BLNullOp.bot ts = ppImpBot :=
          congrArg _ (Matrix.empty_eq _)
        rw [heq] at hmem ⊢
        have hcbot : ppImpCons ppImpBot ∈ bp.T := by
          simpa [σ₁] using bp_ppRule_single bp hfull (r₀ := (ppRule19 : SetSetRule ppLang P))
            (by simp [ppCalc_schemas]) (σ₁ ppImpBot) (fun _ h ↦ False.elim h) rfl
            (by simpa [σ₁] using hconsS hmem)
        change bpValOf bp ppImpBot ∈ ({⊥} : Set Order.ParadefiniteSix)
        simp [bpValOf, hcl.bot_not_mem, hcl.neg_bot_mem hmem, hcbot, decodeSix]
      | 0, BLNullOp.top =>
        have heq : Term.func (L := ppImpLang) (l := 0) BLNullOp.top ts = ppImpTop :=
          congrArg _ (Matrix.empty_eq _)
        rw [heq] at hmem ⊢
        have hctop : ppImpCons ppImpTop ∈ bp.T := by
          simpa [σ₁] using bp_ppRule_single bp hfull (r₀ := (ppRule20 : SetSetRule ppLang P))
            (by simp [ppCalc_schemas]) (σ₁ ppImpTop) (fun _ h ↦ False.elim h) rfl
            (by simpa [σ₁] using hconsS hmem)
        change bpValOf bp ppImpTop ∈ ({⊤} : Set Order.ParadefiniteSix)
        simp [bpValOf, hcl.top_mem hmem, hcl.neg_top_not_mem, hctop, decodeSix]
      | 1, PPUnaryOp.neg =>
        have h0 := hts_mem 0
        have heq : Term.func (L := ppImpLang) (l := 1) PPUnaryOp.neg ts = ppImpNeg (ts 0) :=
          congrArg _ (funext fun i ↦ by fin_cases i; rfl)
        rw [heq] at hmem ⊢
        have hcn : ppImpCons (ppImpNeg (ts 0)) ∈ bp.T ↔ ppImpCons (ts 0) ∈ bp.T := ⟨fun hT ↦ by
          simpa [σ₁] using bp_ppRule_single bp hfull (r₀ := ppRule23 p)
            (by simp [ppCalc_schemas]) (σ₁ (ts 0)) (fun γ hγ ↦ by
              have hγ' : γ ∈ ({ppCons (ppNeg (Term.var p))} : Set (ppLang.Term P)) := hγ
              rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [σ₁] using hT)
            rfl (by simpa [σ₁] using hconsS h0), fun hT ↦ by
          simpa [σ₁] using bp_ppRule_single bp hfull (r₀ := ppRule22 p)
            (by simp [ppCalc_schemas]) (σ₁ (ts 0)) (fun γ hγ ↦ by
              have hγ' : γ ∈ ({ppCons (Term.var p)} : Set (ppLang.Term P)) := hγ
              rw [Set.mem_singleton_iff] at hγ'; subst hγ'; simpa [σ₁] using hT)
            rfl (by simpa [σ₁] using hconsS hmem)⟩
        have hveq : bpValOf bp (ppImpNeg (ts 0)) =
            InvolutionLattice.inv (bpValOf bp (ts 0)) := by
          dsimp only [bpValOf]
          rw [decide_eq_decide.mpr (hcl.neg_neg_iff h0 hmem).symm, decide_eq_decide.mpr hcn,
            decodeSix_inv _ _ _ (hvalid h0)]
        change bpValOf bp (ppImpNeg (ts 0)) ∈
          ({InvolutionLattice.inv (bpValOf bp (ts 0))} : Set Order.ParadefiniteSix)
        rw [hveq]; exact Set.mem_singleton_iff.mpr rfl
      | 1, PPUnaryOp.cons =>
        have h0 := hts_mem 0
        have heq : Term.func (L := ppImpLang) (l := 1) PPUnaryOp.cons ts = ppImpCons (ts 0) :=
          congrArg _ (funext fun i ↦ by fin_cases i; rfl)
        rw [heq] at hmem ⊢
        have hcc : ppImpCons (ppImpCons (ts 0)) ∈ bp.T := by
          simpa [σ₁] using bp_ppRule_single bp hfull (r₀ := ppRule21 p)
            (by simp [ppCalc_schemas]) (σ₁ (ts 0)) (fun _ h ↦ False.elim h) rfl
            (by simpa [σ₁] using hconsS hmem)
        have hvc := hvalid hmem
        have hnc : decide (ppImpNeg (ppImpCons (ts 0)) ∈ bp.T) =
            !decide (ppImpCons (ts 0) ∈ bp.T) := by
          rw [decide_eq_true hcc] at hvc
          by_cases ha0 : ppImpCons (ts 0) ∈ bp.T <;>
            by_cases hb0 : ppImpNeg (ppImpCons (ts 0)) ∈ bp.T <;>
            simp [validTripleB, ha0, hb0] at hvc ⊢
        have hveq : bpValOf bp (ppImpCons (ts 0)) =
            Order.PerfectParadefiniteAlgebra.cons (bpValOf bp (ts 0)) := by
          dsimp only [bpValOf]
          rw [hnc, decide_eq_true hcc, decodeSix_cons _ _ _ (hvalid h0)]
        change bpValOf bp (ppImpCons (ts 0)) ∈
          ({Order.PerfectParadefiniteAlgebra.cons (bpValOf bp (ts 0))} : Set Order.ParadefiniteSix)
        rw [hveq]; exact Set.mem_singleton_iff.mpr rfl
      | 2, DMImpBinOp.and =>
        have h0 := hts_mem 0; have h1 := hts_mem 1
        have heq : Term.func (L := ppImpLang) (l := 2) DMImpBinOp.and ts =
            ppImpAnd (ts 0) (ts 1) := congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        rw [heq] at hmem ⊢
        have hcand := bp_ppImp_and_cons hpq bp hfull hΓ₀S hconsS h0 h1 hmem
        have hveq : bpValOf bp (ppImpAnd (ts 0) (ts 1)) =
            bpValOf bp (ts 0) ⊓ bpValOf bp (ts 1) := by
          dsimp only [bpValOf]
          have ha : decide (ppImpAnd (ts 0) (ts 1) ∈ bp.T) =
              (decide (ts 0 ∈ bp.T) && decide (ts 1 ∈ bp.T)) := by
            by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
              simp [hcl.and_iff h0 h1 hmem, x0, x1]
          have hb : decide (ppImpNeg (ppImpAnd (ts 0) (ts 1)) ∈ bp.T) =
              (decide (ppImpNeg (ts 0) ∈ bp.T) || decide (ppImpNeg (ts 1) ∈ bp.T)) := by
            by_cases y0 : ppImpNeg (ts 0) ∈ bp.T <;> by_cases y1 : ppImpNeg (ts 1) ∈ bp.T <;>
              simp [hcl.neg_and_iff h0 h1 hmem, y0, y1]
          have hc : decide (ppImpCons (ppImpAnd (ts 0) (ts 1)) ∈ bp.T) =
              ((decide (ppImpCons (ts 0) ∈ bp.T) && decide (ppImpCons (ts 1) ∈ bp.T)) ||
               (decide (ppImpCons (ts 0) ∈ bp.T) && !decide (ts 0 ∈ bp.T)) ||
               (decide (ppImpCons (ts 1) ∈ bp.T) && !decide (ts 1 ∈ bp.T))) := by
            by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
              by_cases z0 : ppImpCons (ts 0) ∈ bp.T <;>
              by_cases z1 : ppImpCons (ts 1) ∈ bp.T <;> simp [hcand, x0, x1, z0, z1]
          rw [ha, hb, hc, decodeSix_inf _ _ _ _ _ _ (hvalid h0) (hvalid h1)]
        change bpValOf bp (ppImpAnd (ts 0) (ts 1)) ∈
          ({bpValOf bp (ts 0) ⊓ bpValOf bp (ts 1)} : Set Order.ParadefiniteSix)
        rw [hveq]; exact Set.mem_singleton_iff.mpr rfl
      | 2, DMImpBinOp.or =>
        have h0 := hts_mem 0; have h1 := hts_mem 1
        have heq : Term.func (L := ppImpLang) (l := 2) DMImpBinOp.or ts =
            ppImpOr (ts 0) (ts 1) := congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        rw [heq] at hmem ⊢
        have hcor := bp_ppImp_or_cons hpq bp hfull hΓ₀S hconsS h0 h1 hmem
        have hveq : bpValOf bp (ppImpOr (ts 0) (ts 1)) =
            bpValOf bp (ts 0) ⊔ bpValOf bp (ts 1) := by
          dsimp only [bpValOf]
          have ha : decide (ppImpOr (ts 0) (ts 1) ∈ bp.T) =
              (decide (ts 0 ∈ bp.T) || decide (ts 1 ∈ bp.T)) := by
            by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
              simp [hcl.or_iff h0 h1 hmem, x0, x1]
          have hb : decide (ppImpNeg (ppImpOr (ts 0) (ts 1)) ∈ bp.T) =
              (decide (ppImpNeg (ts 0) ∈ bp.T) && decide (ppImpNeg (ts 1) ∈ bp.T)) := by
            by_cases y0 : ppImpNeg (ts 0) ∈ bp.T <;> by_cases y1 : ppImpNeg (ts 1) ∈ bp.T <;>
              simp [hcl.neg_or_iff h0 h1 hmem, y0, y1]
          have hc : decide (ppImpCons (ppImpOr (ts 0) (ts 1)) ∈ bp.T) =
              ((decide (ppImpCons (ts 0) ∈ bp.T) && decide (ppImpCons (ts 1) ∈ bp.T)) ||
               (decide (ppImpCons (ts 0) ∈ bp.T) && decide (ts 0 ∈ bp.T)) ||
               (decide (ppImpCons (ts 1) ∈ bp.T) && decide (ts 1 ∈ bp.T))) := by
            by_cases x0 : ts 0 ∈ bp.T <;> by_cases x1 : ts 1 ∈ bp.T <;>
              by_cases z0 : ppImpCons (ts 0) ∈ bp.T <;>
              by_cases z1 : ppImpCons (ts 1) ∈ bp.T <;> simp [hcor, x0, x1, z0, z1]
          rw [ha, hb, hc, decodeSix_sup _ _ _ _ _ _ (hvalid h0) (hvalid h1)]
        change bpValOf bp (ppImpOr (ts 0) (ts 1)) ∈
          ({bpValOf bp (ts 0) ⊔ bpValOf bp (ts 1)} : Set Order.ParadefiniteSix)
        rw [hveq]; exact Set.mem_singleton_iff.mpr rfl
      | 2, DMImpBinOp.imp =>
        have h0 := hts_mem 0; have h1 := hts_mem 1
        have heq : Term.func (L := ppImpLang) (l := 2) DMImpBinOp.imp ts =
            ppImpImp (ts 0) (ts 1) := congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
        rw [heq] at hmem ⊢
        exact himpStep bp hΓT hΔF h0 h1 hmem
      | _ + 3, f => exact PEmpty.elim f
    · exact extendValAux_func_notMem impOp htot Γ₀ (bpValOf bp) f ts hmem
  rw [@PNMatrix.setSetRel_iff ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
    P (ppSixImpPNMatrix impOp)] at hM
  obtain ⟨δ, hδΔ, hδD⟩ := hM v hv_val fun γ hγ ↦ by
    have hγ₀ : γ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inl hγ)
    change v γ ∈ Order.ParadefiniteSix.upsetB
    rw [show v γ = bpValOf bp γ from extendValAux_eq_valOf impOp htot Γ₀ (bpValOf bp) hγ₀]
    exact (hvalOf_mem hγ₀).mpr (hΓT hγ)
  have hδ₀ : δ ∈ Γ₀ := Term.subset_setSubtermClosure (Γ ∪ Δ) (Or.inr hδΔ)
  change v δ ∈ Order.ParadefiniteSix.upsetB at hδD
  rw [show v δ = bpValOf bp δ from extendValAux_eq_valOf impOp htot Γ₀ (bpValOf bp) hδ₀,
    hvalOf_mem hδ₀] at hδD
  exact bp.hdisj δ ⟨hδD, hΔF hδΔ⟩

private theorem refinementCalc_sem_implies_bounded
    {impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix}
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty)
    {R : SetSetCalculus ppImpLang P} (hfin : R.IsFinitary) {p q : P} (hpq : p ≠ q)
    (hfull : (fullClassicImpCalc p q).schemas ⊆ R.schemas)
    (href : ∀ a d c : Order.ParadefiniteSix,
      c ∈ fullClassicImpOp a d → c ∉ impOp a d → refinementRule a d c p q ∈ R.schemas)
    {Γ Δ : Set (ppImpLang.Term P)}
    (hM : @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
      (ppSixImpPNMatrix impOp) P Γ Δ) :
    SetSetProvableIn R
      (Term.sepSubtermClosure {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
        (Γ ∪ Δ)) Γ Δ := by
  classical
  refine bp_ppImp_sem_implies_bounded impOp htot hfin hpq hfull
    (fun bp _ _ {φ ψ} h0 h1 hmem ↦ ?_) hM
  let Γ₀ := Term.setSubtermClosure (Γ ∪ Δ)
  let S := Term.sepSubtermClosure
    {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} (Γ ∪ Δ)
  have hΓ₀S : Γ₀ ⊆ S := Term.setSubtermClosure_subset_sepSubtermClosure _ _
  have hnegS : ∀ {ξ : ppImpLang.Term P}, ξ ∈ Γ₀ → ppImpNeg ξ ∈ S := fun hξ ↦
    Or.inr ⟨ppImpNeg (Term.var ()), Or.inr (Or.inl rfl), _, hξ, (applyUnary_ppImpNeg_eq _).symm⟩
  have hconsS : ∀ {ξ : ppImpLang.Term P}, ξ ∈ Γ₀ → ppImpCons ξ ∈ S := fun hξ ↦
    Or.inr ⟨ppImpCons (Term.var ()), Or.inr (Or.inr rfl), _, hξ, (applyUnary_ppImpCons_eq _).symm⟩
  have hvalid : ∀ {ξ : ppImpLang.Term P}, ξ ∈ Γ₀ →
      validTripleB (decide (ξ ∈ bp.T)) (decide (ppImpNeg ξ ∈ bp.T))
        (decide (ppImpCons ξ ∈ bp.T)) = true := fun hξ ↦
    bp_ppImp_validTriple bp hfull (hΓ₀S hξ) (hnegS hξ) (hconsS hξ)
  have hvalOf_mem : ∀ {ξ : ppImpLang.Term P}, ξ ∈ Γ₀ →
      (bpValOf bp ξ ∈ Order.ParadefiniteSix.upsetB ↔ ξ ∈ bp.T) := fun {ξ} hξ ↦ by
    have hvc := hvalid hξ
    change decodeSix _ _ _ ∈ Order.ParadefiniteSix.upsetB ↔ _
    rw [Order.ParadefiniteSix.mem_upsetB_iff]
    by_cases a : ξ ∈ bp.T <;> by_cases b : ppImpNeg ξ ∈ bp.T <;>
      by_cases c : ppImpCons ξ ∈ bp.T <;>
      simp only [a, b, c, decide_true, decide_false] at hvc ⊢ <;>
      decide
  have hfull_mem : bpValOf bp (ppImpImp φ ψ) ∈
      fullClassicImpOp (bpValOf bp φ) (bpValOf bp ψ) := by
    rw [mem_fullClassicImpOp_iff, hvalOf_mem hmem, hvalOf_mem h0, hvalOf_mem h1,
      bp_ppImp_imp_iff hpq bp hfull hΓ₀S h0 h1 hmem]; exact imp_iff_not_or
  by_contra hnot_mem
  let a := bpValOf bp φ; let d := bpValOf bp ψ
  let c := bpValOf bp (ppImpImp φ ψ)
  let τ : P → ppImpLang.Term P := fun x ↦ if x = p then φ else ψ
  have hτp : (Term.var p : ppImpLang.Term P).subst τ = φ :=
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hτq : (Term.var q : ppImpLang.Term P).subst τ = ψ :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hpq.symm
  have hsub_imp : (ppImpImp (Term.var p) (Term.var q)).subst τ = ppImpImp φ ψ := by
    simp [τ, ite_eq_right_iff.mpr (fun h ↦ absurd h hpq.symm)]
  have hmin : ∀ (ξ : ppImpLang.Term P) (_ : ξ ∈ Γ₀) (θ : ppImpLang.Term Unit),
      θ ∈ ppSixDiscPos (bpValOf bp ξ) → θ.applyUnary ξ ∈ bp.T := fun ξ hξ θ hθ ↦ by
    have hm := decodeSix_disc_matches _ _ _ (hvalid hξ)
    rcases (ppSixDisc_subset (bpValOf bp ξ)).1 hθ with rfl | rfl | rfl
    · exact of_decide_eq_true (hm.1 hθ)
    · rw [applyUnary_ppImpNeg_eq]; exact of_decide_eq_true (hm.2.1 hθ)
    · rw [applyUnary_ppImpCons_eq]; exact of_decide_eq_true (hm.2.2.1 hθ)
  have hmout : ∀ (ξ : ppImpLang.Term P) (_ : ξ ∈ Γ₀) (θ : ppImpLang.Term Unit),
      θ ∈ ppSixDiscNeg (bpValOf bp ξ) → θ.applyUnary ξ ∈ bp.T → False :=
    fun ξ hξ θ hθ hT ↦ by
    have hm := decodeSix_disc_matches _ _ _ (hvalid hξ)
    rcases (ppSixDisc_subset (bpValOf bp ξ)).2 hθ with rfl | rfl | rfl
    · exact absurd (decide_eq_true hT) (Bool.eq_false_iff.mp (hm.2.2.2.1 hθ))
    · rw [applyUnary_ppImpNeg_eq] at hT
      exact absurd (decide_eq_true hT) (Bool.eq_false_iff.mp (hm.2.2.2.2.1 hθ))
    · rw [applyUnary_ppImpCons_eq] at hT
      exact absurd (decide_eq_true hT) (Bool.eq_false_iff.mp (hm.2.2.2.2.2 hθ))
  obtain ⟨δ, hδ, hδT⟩ := bp.hrule (refinementRule a d c p q)
    (href a d c hfull_mem hnot_mem) τ
    (fun ξ hξ ↦ by
      rcases hξ with (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩ <;>
        simp only [Term.subst_applyUnary, hτp, hτq, hsub_imp]
      · exact hmin _ h0 θ hθ
      · exact hmin _ h1 θ hθ
      · exact hmin _ hmem θ hθ)
    (fun δ hδ ↦ by
      rcases hδ with (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩ <;>
        simp only [Term.subst_applyUnary, hτp, hτq, hsub_imp]
      · exact applyUnary_ppSixDisc_mem_S h0 hΓ₀S hnegS hconsS (Or.inr hθ)
      · exact applyUnary_ppSixDisc_mem_S h1 hΓ₀S hnegS hconsS (Or.inr hθ)
      · exact applyUnary_ppSixDisc_mem_S hmem hΓ₀S hnegS hconsS (Or.inr hθ))
  rcases hδ with (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩ <;>
    simp only [Term.subst_applyUnary, hτp, hτq, hsub_imp] at hδT
  · exact hmout _ h0 θ hθ hδT
  · exact hmout _ h1 θ hθ hδT
  · exact hmout _ hmem θ hθ hδT

/-- Completeness and $\{p, {\sim}p, {\circ}p\}$-analyticity of `refinementCalc impOp p q` for
every total refinement `impOp` of `fullClassicImpOp` (`prop:axiomat-ref-mfull`). -/
theorem refinementCalc_complete_and_analytic
    (impOp : Order.ParadefiniteSix → Order.ParadefiniteSix → Set Order.ParadefiniteSix)
    (hsub : ∀ a d : Order.ParadefiniteSix, impOp a d ⊆ fullClassicImpOp a d)
    (htot : ∀ a d : Order.ParadefiniteSix, (impOp a d).Nonempty) {p q : P} (hpq : p ≠ q) :
    SetSetProvable (refinementCalc impOp p q) =
      @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
        (ppSixImpPNMatrix impOp) P ∧
      (refinementCalc impOp p q).IsThetaAnalytic
        {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} := by
  have hsound := refinementCalc_sound_of_subset impOp hsub p q
  have hbound : ∀ {Γ Δ : Set (ppImpLang.Term P)},
      @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix (ppImpMultiStruct impOp) _
        (ppSixImpPNMatrix impOp) P Γ Δ →
      SetSetProvableIn (refinementCalc impOp p q)
        (Term.sepSubtermClosure {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())}
          (Γ ∪ Δ)) Γ Δ :=
    fun hM ↦ refinementCalc_sem_implies_bounded htot (refinementCalc_isFinitary impOp p q) hpq
      Set.subset_union_left (fun a d c hc hcnot ↦ Set.mem_union_right _ ⟨a, d, c, hc, hcnot, rfl⟩)
      hM
  refine ⟨?_, fun Γ Δ hprov ↦ hbound (@SetSetCalculus.sound_pnMatrix P ppImpLang
    Order.ParadefiniteSix (ppImpMultiStruct impOp) _ (refinementCalc impOp p q)
    (ppSixImpPNMatrix impOp) hsound _ _ hprov)⟩
  ext Γ Δ
  exact ⟨fun h ↦ @SetSetCalculus.sound_pnMatrix P ppImpLang Order.ParadefiniteSix
    (ppImpMultiStruct impOp) _ (refinementCalc impOp p q) (ppSixImpPNMatrix impOp) hsound _ _ h,
    fun h ↦ let ⟨d⟩ := hbound h; ⟨d.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩⟩

/-- **Completeness and Analyticity of `fullClassicImpCalc` (`fact:classical-imp-axiomat`)**:
for `p ≠ q`, `fullClassicImpCalc p q` axiomatizes `ppSixFullImpMatrix.setSetRel P` and is
$\{p, {\sim}p, {\circ}p\}$-analytic. -/
theorem fullClassicImpCalc_complete_and_analytic {p q : P} (hpq : p ≠ q) :
    SetSetProvable (fullClassicImpCalc p q) =
      @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
        ppSixFullImpMatrix P ∧
      (fullClassicImpCalc p q).IsThetaAnalytic
        {Term.var (), ppImpNeg (Term.var ()), ppImpCons (Term.var ())} := by
  have htot : ∀ a d : Order.ParadefiniteSix, (fullClassicImpOp a d).Nonempty := by
    rw [← ppImpMultiStruct_isTotal_iff]; exact ppSixFullImp_isTotal
  have hcalcEq : refinementCalc fullClassicImpOp p q = fullClassicImpCalc p q := by
    ext r; simp only [refinementCalc_schemas, fullClassicImpCalc_schemas, Set.mem_union,
      Set.mem_ofPred_eq, or_iff_left_iff_imp]
    rintro ⟨a, d, c, hc, hcnot, _⟩; exact False.elim (hcnot hc)
  have hmain := refinementCalc_complete_and_analytic fullClassicImpOp
    (fun _ _ ↦ Set.Subset.rfl) htot hpq
  rw [hcalcEq] at hmain; exact hmain

private theorem LHom_onTerm_vars {L₁ L₂ : Language.{u, v}} (F : L₁ →ᴸ L₂) (t : L₁.Term P) :
    (F.onTerm t).vars = t.vars := by
  induction t with
  | var _ => rfl
  | func f ts ih => rw [LHom_onTerm_func]; exact congrArg Set.iUnion (funext ih)

private theorem ppCalc_vars_subset (p q : P) {r₀ : SetSetRule ppLang P}
    (hr₀ : r₀ ∈ (ppCalc p q).schemas) {ψ : ppLang.Term P} (hψ : ψ ∈ r₀.premises ∪ r₀.conclusions) :
    ψ.vars ⊆ {p, q} := by
  have hvar : ∀ {L : Language.{0, 0}} (a : P), a = p ∨ a = q →
      (Term.var a : L.Term P).vars ⊆ {p, q} := fun a h _ hx ↦
    (Term.vars_var a ▸ hx) |> Set.mem_singleton_iff.mp |>.symm ▸ h
  have hfunc : ∀ {L : Language.{0, 0}} {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term P),
      (∀ i, (ts i).vars ⊆ {p, q}) → (Term.func f ts).vars ⊆ {p, q} := fun f ts h _ hx ↦ by
    rw [Term.vars_func] at hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩; exact h i hi
  rw [ppCalc_schemas] at hr₀
  rcases hr₀ with ⟨r₁, hr₁, rfl⟩ | hr₀
  · have hξ_sub : ∀ {ξ : deMorganLang.Term P},
        ξ ∈ r₁.premises ∪ r₁.conclusions → ξ.vars ⊆ {p, q} := fun {ξ} hξ ↦ by
      rw [fdeCalc_schemas] at hr₁
      rcases hr₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [Set.mem_union] at hξ
        rcases hξ with ((rfl | rfl) | rfl | rfl) | (rfl | rfl)
      all_goals try simp only [dmBot_def, dmTop_def, dmNeg_def, dmAnd_def, dmOr_def]
      all_goals first
        | exact hvar _ (Or.inl rfl) | exact hvar _ (Or.inr rfl)
        | exact hfunc _ _ (Fin.forall_fin_zero.mpr trivial)
        | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_zero.mpr trivial)))
        | exact hfunc _ _ (Fin.forall_fin_one.mpr (hvar _ (Or.inl rfl)))
        | exact hfunc _ _ (Fin.forall_fin_one.mpr (hvar _ (Or.inr rfl)))
        | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_one.mpr
            (hvar _ (Or.inl rfl)))))
        | exact hfunc _ _ (Fin.forall_fin_two.mpr ⟨hvar _ (Or.inl rfl), hvar _ (Or.inr rfl)⟩)
        | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_two.mpr
            ⟨hvar _ (Or.inl rfl), hvar _ (Or.inr rfl)⟩)))
    rcases hψ with ⟨ξ, hξ, rfl⟩ | ⟨ξ, hξ, rfl⟩
    · rw [LHom_onTerm_vars]; exact hξ_sub (Or.inl hξ)
    · rw [LHom_onTerm_vars]; exact hξ_sub (Or.inr hξ)
  · rcases hr₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Set.mem_union] at hψ
      rcases hψ with ((rfl | rfl | rfl) | (rfl | rfl))
    all_goals try simp only [ppBot_def, ppTop_def, ppNeg_def, ppCons_def, ppAnd_def, ppOr_def]
    all_goals first
      | exact hvar _ (Or.inl rfl) | exact hvar _ (Or.inr rfl)
      | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_zero.mpr trivial)))
      | exact hfunc _ _ (Fin.forall_fin_one.mpr (hvar _ (Or.inl rfl)))
      | exact hfunc _ _ (Fin.forall_fin_one.mpr (hvar _ (Or.inr rfl)))
      | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_one.mpr
          (hvar _ (Or.inl rfl)))))
      | exact hfunc _ _ (Fin.forall_fin_one.mpr (hfunc _ _ (Fin.forall_fin_two.mpr
          ⟨hvar _ (Or.inl rfl), hvar _ (Or.inr rfl)⟩)))

/-- `SetFmla` companion axiomatization of `ppSixFullImpMatrix` via Shoesmith–Smiley disjunction
lifting (`fullClassicImpCalc p q` lifted along `ppImpOrTerm`). -/
theorem fullClassicImpCalc_disjLift_eq {p₀ p₁ p₂ p₃ p q : P}
    (hpq : p ≠ q) (hp₀p : p₀ ≠ p) (hp₀q : p₀ ≠ q)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    SetFmlaProvable ((fullClassicImpCalc p q).disjLift ppImpOrTerm p₀ p₁ p₂ p₃) =
      @PNMatrix.setFmlaRel ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
        ppSixFullImpMatrix P := by
  have hvar : ∀ (a : P), a = p ∨ a = q → (Term.var a : ppImpLang.Term P).vars ⊆ {p, q} :=
    fun a h _ hx ↦ (Term.vars_var a ▸ hx) |> Set.mem_singleton_iff.mp |>.symm ▸ h
  have himp_vars : (ppImpImp (Term.var p) (Term.var q)).vars ⊆ {p, q} := fun x hx ↦ by
    have hv := (@Term.vars_func ppImpLang P 2 DMImpBinOp.imp ![Term.var p, Term.var q])
    rw [ppImpImp_def] at hx
    have hx' : x ∈ ⋃ i : Fin 2, (![Term.var p, Term.var q] i : ppImpLang.Term P).vars := hv ▸ hx
    rcases Set.mem_iUnion.mp hx' with ⟨i, hi⟩
    fin_cases i <;> [exact hvar p (Or.inl rfl) hi; exact hvar q (Or.inr rfl) hi]
  have hp₀_fresh : ∀ r ∈ (fullClassicImpCalc p q).schemas,
      ∀ φ ∈ r.premises ∪ r.conclusions, p₀ ∉ φ.vars := fun r hr φ hφ hmem ↦ by
    have hvars : φ.vars ⊆ {p, q} := by
      rw [fullClassicImpCalc_schemas] at hr
      rcases hr with ⟨r₀, hr₀, rfl⟩ | hr
      · rcases hφ with ⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩
        · rw [LHom_onTerm_vars]; exact ppCalc_vars_subset p q hr₀ (Or.inl hψ)
        · rw [LHom_onTerm_vars]; exact ppCalc_vars_subset p q hr₀ (Or.inr hψ)
      · rcases hr with rfl | rfl | rfl <;>
          simp only [Set.mem_union] at hφ <;>
          rcases hφ with (rfl | rfl) | (rfl | rfl) <;>
          first | exact hvar p (Or.inl rfl) | exact hvar q (Or.inr rfl) | exact himp_vars
    rcases hvars hmem with rfl | rfl <;> [exact hp₀p rfl; exact hp₀q rfl]
  let _ : MultiStructure ppImpLang Order.ParadefiniteSix := ppSixFullImpMultiStruct
  let M : PNMatrix ppImpLang Order.ParadefiniteSix := ppSixFullImpMatrix
  have hval_or : ∀ (v : ppImpLang.Term P → Order.ParadefiniteSix)
      (hv : MultiStructure.IsValuation v) (φ ψ : ppImpLang.Term P),
      v (ppImpOr φ ψ) ∈ M.designated ↔ v φ ∈ M.designated ∨ v ψ ∈ M.designated := fun v hv φ ψ ↦ by
    have hm := (MultiStructure.isValuation_iff v).mp hv
      (ppToPPImp.onFunction (n := 2) BLBinOp.or) ![φ, ψ]
    rw [show (fun i : Fin 2 ↦ v (![φ, ψ] i)) =
      ![v φ, v ψ] from funext fun i ↦ by fin_cases i <;> rfl,
      ppImpMultiStruct_extends_ppLang fullClassicImpOp (n := 2) BLBinOp.or ![v φ, v ψ],
      Set.mem_singleton_iff] at hm
    change v (ppImpOr φ ψ) = v φ ⊔ v ψ at hm
    change v (ppImpOr φ ψ) ∈ Order.ParadefiniteSix.upsetB ↔
      v φ ∈ Order.ParadefiniteSix.upsetB ∨ v ψ ∈ Order.ParadefiniteSix.upsetB
    rw [hm, Order.ParadefiniteSix.mem_upsetB_iff_le, Order.ParadefiniteSix.mem_upsetB_iff_le,
      Order.ParadefiniteSix.mem_upsetB_iff_le]
    cases v φ <;> cases v ψ <;> decide
  have hdisj : HasDisjProp ppImpOrTerm (setSetCompanion (M.setSetRel P)) :=
    (hasDisjProp_iff _ _).mpr fun Γ φ ψ γ ↦ by
      simp only [setSetCompanion_iff, PNMatrix.setSetRel_iff, Set.mem_singleton_iff,
        exists_eq_left, ppImpOrTerm_applyBin]
      refine ⟨fun ⟨hL, hR⟩ v hv hins ↦ ?_, fun h ↦ ⟨fun v hv hφΓ ↦ ?_, fun v hv hψΓ ↦ ?_⟩⟩
      · have hΓ : ∀ ξ ∈ Γ, v ξ ∈ M.designated := fun ξ hξ ↦ hins ξ (Set.mem_insert_of_mem _ hξ)
        rcases (hval_or v hv φ ψ).mp (hins (ppImpOr φ ψ) (Set.mem_insert _ _)) with hφ | hψ
        · exact hL v hv fun ξ hξ ↦ hξ.elim (fun heq ↦ heq ▸ hφ) (hΓ ξ)
        · exact hR v hv fun ξ hξ ↦ hξ.elim (fun heq ↦ heq ▸ hψ) (hΓ ξ)
      · exact h v hv fun ξ hξ ↦ hξ.elim
          (fun heq ↦ heq ▸ (hval_or v hv φ ψ).mpr (Or.inl (hφΓ φ (Set.mem_insert _ _))))
          fun hξΓ ↦ hφΓ ξ (Set.mem_insert_of_mem _ hξΓ)
      · exact h v hv fun ξ hξ ↦ hξ.elim
          (fun heq ↦ heq ▸ (hval_or v hv φ ψ).mpr (Or.inr (hψΓ ψ (Set.mem_insert _ _))))
          fun hξΓ ↦ hψΓ ξ (Set.mem_insert_of_mem _ hξΓ)
  rw [← M.setSetCompanion_setSetRel]
  exact setFmlaProvable_disjLift_eq_companion (fullClassicImpCalc_isFinitary p q)
    (fullClassicImpCalc_complete_and_analytic hpq).1 hp₀_fresh h12 h13 h23 hdisj

/-- **Minimality of `ppSixFullImpMatrix` (`\label{thm:classic-imp-refinements-minimality}`)**:
for any `R : SetSetRelation ppImpLang P` that is a $\textsc{Set-Set}$ logic expanding
`ppSixMatrix.setSetRel P` along `ppToPPImp` and having `ppImpImpTerm` as a classic-like
implication, we have `ppSixFullImpMatrix.setSetRel P ≤ R` (when `p ≠ q`). -/
theorem ppSixFullImp_le_of_isExpansion_isClassicLike
    (R : SetSetRelation ppImpLang P) [IsSetSetLogic R]
    (hexp : IsExpansion ppToPPImp (ppSixMatrix.setSetRel P) R)
    (hcl : IsClassicLikeImplication ppImpImpTerm R) {p q : P} (hpq : p ≠ q) :
    @PNMatrix.setSetRel ppImpLang Order.ParadefiniteSix ppSixFullImpMultiStruct _
      ppSixFullImpMatrix P ≤ R := by
  have hsound : ∀ r ∈ (fullClassicImpCalc p q).schemas, R r.premises r.conclusions := by
    rintro r (⟨r₀, hr₀, rfl⟩ | hr)
    · simpa only [SetSetRule.mapLanguage_premises, SetSetRule.mapLanguage_conclusions,
        ← mapTermSet_def] using
        (isExpansion_iff ppToPPImp _ R).mp hexp r₀.premises r₀.conclusions
          (ppCalc_sound p q r₀ hr₀)
    · rw [isClassicLikeImplication_iff] at hcl
      rcases hr with rfl | rfl | rfl
      · have h1 := (hcl {Term.var q} ∅ (Term.var p) (Term.var q)).mp
          (IsSetSetLogic.overlap ⟨Term.var q, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _⟩)
        simpa only [clImpRule1_def, ppImpImpTerm_applyBin, insert_empty_eq_singleton] using h1
      · have h2 := (hcl ∅ {Term.var p} (Term.var p) (Term.var q)).mp
          (IsSetSetLogic.overlap ⟨Term.var p, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩)
        simpa only [clImpRule2_def, ppImpImpTerm_applyBin, Set.pair_comm] using h2
      · have h3 := (hcl {ppImpImp (Term.var p) (Term.var q)} ∅ (Term.var p) (Term.var q)).mpr (by
          rw [ppImpImpTerm_applyBin]
          exact IsSetSetLogic.overlap ⟨ppImpImp (Term.var p) (Term.var q), rfl, Set.mem_insert _ _⟩)
        simpa only [clImpRule3_def, insert_empty_eq_singleton] using h3
  have hder : ∀ {S Γ Δ : Set (ppImpLang.Term P)},
      SetSetDerivIn (fullClassicImpCalc p q) S Γ Δ → R Γ Δ := fun d ↦ by
    induction d with
    | overlap h => exact IsSetSetLogic.overlap h
    | @step Γ Δ r σ hr hpre _ _ ih =>
      exact IsSetSetLogic.cut_set (IsSetSetLogic.dilution
        (IsSetSetLogic.subst_invariance σ (hsound r hr))
        (fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hpre γ hγ) Set.Subset.rfl)
        fun _ ⟨δ, hδ, h⟩ ↦ h ▸ ih δ hδ
  intro Γ Δ hM
  rw [← (fullClassicImpCalc_complete_and_analytic hpq).1, setSetProvable_iff] at hM
  obtain ⟨d⟩ := hM; exact hder d

end TotalRefinementCompleteness

end MatrixLogic
