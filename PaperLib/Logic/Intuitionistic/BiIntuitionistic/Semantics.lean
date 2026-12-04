module

public import PaperLib.Logic.Intuitionistic.BiIntuitionistic.Syntax
public import Mathlib.ModelTheory.Semantics

/-!
# Increasing- and Constant-Domain Kripke Semantics for First-Order Bi-Intuitionistic Logic

Increasing-domain (`ID`) and constant-domain (`CD`) Kripke frames (`BiIntFrame`) and first-order
bi-intuitionistic Kripke structures (`BiIntKripke`) over an arbitrary `FirstOrder.Language`,
world-independent term evaluation (`BiIntKripke.evalTerm`) with domain preservation (`C₁` and
`C₂`), persistent Kripke forcing (`BiIntBoundedFormula.Forces`) including backward-looking
co-implication (`exc`), Kripke heredity (`Forces.mono`), free-variable coincidence (`Forces.congr`),
simultaneous semantic substitution (`forces_bind` and specializations to `substFree`, `relabelFree`,
`substSingle`, `instantiate`, `instantiate₀`, `closeVar`, and `allClosure`), validity and semantic
entailment (`ValidInID`, `ValidInCD`, `SemanticEntailsID`, `SemanticEntailsCD`), the single-world
bridge (`forces_toFirstOrderFormula_iff_realize`) to Mathlib's classical `BoundedFormula.Realize`
on the `exc`-free intuitionistic fragment, and explicit separating witnesses under standard Lean
axioms.

## Main declarations

- `PaperLib.BiIntFirstOrder.BiIntFrame`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.nonempty_U`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.IsConstantDomain`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.isConstantDomain_def`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.isConstantDomain_iff`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.IsConstantDomain.domain_eq_univ`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.const`,
  `PaperLib.BiIntFirstOrder.BiIntFrame.isConstantDomain_const`.
- `PaperLib.BiIntFirstOrder.BiIntKripke`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.funStructure`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.toStructureAt`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_def`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_var`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_func`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_relabel`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_subst`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_congr`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.const_mem_domain`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.evalTerm_mem_domain_iff`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.ofStructure`,
  `PaperLib.BiIntFirstOrder.BiIntKripke.comapEquiv`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.Forces`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.Forces.mono`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.Forces.congr`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_bind`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_substFree`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_relabelFree`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_substSingle`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_instantiate`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_instantiate₀`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_closeVar`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_allClosure`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.ValidInID`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.ValidInCD`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.SemanticEntailsID`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.SemanticEntailsCD`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.ValidInID.validInCD`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.forces_toFirstOrderFormula_iff_realize`.
- `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.exclWitnessFormula`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.validInID_exists_exc_example`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.quantifierShiftFormula`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.validInCD_quantifierShift_of_not_mem`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.validInCD_quantifierShift`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.quantifierShiftCountermodel`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.exists_countermodel_quantifierShift_id`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.not_validInID_quantifierShift`,
  `PaperLib.BiIntFirstOrder.BiIntBoundedFormula.not_validInID_quantifierShift_univ`.

## References

- Cecylia Rauszer, *Model theory for an extension of intuitionistic logic*, Studia Logica (1977),
  DOI: `10.1007/bf02121116`.
- Saul A. Kripke, *Semantical analysis of intuitionistic logic I*, in *Formal Systems and
  Recursive Functions*, North-Holland, Amsterdam (1965), MR0182156, Zbl 0118.01305.
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics — An Introduction*, Studies in
  Logic and the Foundations of Mathematics, North-Holland, Amsterdam (1988),
  DOI: `10.1016/s0049-237x(09)x7019-9`.
-/

public section

universe uL vL uα uβ uW uU

namespace PaperLib.BiIntFirstOrder

open FirstOrder Language

/-! ### Increasing- and Constant-Domain Kripke Frames -/

/-- An increasing-domain (`ID`) Kripke frame over a preordered world type `W` and ambient
domain universe `U`, equipping each world `w` with a nonempty subset `domain w ⊆ U` growing
monotonically along `≤` and covering `U`. -/
@[ext]
structure BiIntFrame (W : Type uW) [Preorder W] (U : Type uU) : Type (max uW uU) where
  /-- The world set `W` is nonempty. -/
  nonempty_W : Nonempty W
  /-- Domain `domain w ⊆ U` of individuals existing at world `w`. -/
  domain : W → Set U
  /-- Every world has a nonempty domain. -/
  nonempty_domain : ∀ w : W, (domain w).Nonempty
  /-- The ambient universe `U` equals the union of all world domains. -/
  univ_eq_iUnion : (⋃ w : W, domain w) = Set.univ
  /-- Increasing-domain condition: accessibility `w ≤ u` implies `domain w ⊆ domain u`. -/
  mono : ∀ {w u : W}, w ≤ u → domain w ⊆ domain u

namespace BiIntFrame

section FrameAPI

variable {W : Type uW} [Preorder W] {U : Type uU}

/-- The ambient universe `U` of any increasing-domain Kripke frame is nonempty. -/
theorem nonempty_U (F : BiIntFrame W U) : Nonempty U := by
  obtain ⟨w⟩ := F.nonempty_W
  obtain ⟨d, _⟩ := F.nonempty_domain w
  exact ⟨d⟩

/-- Predicate characterizing constant-domain (`CD`) Kripke frames, where all worlds share the
same domain. -/
@[expose]
def IsConstantDomain (F : BiIntFrame W U) : Prop :=
  ∀ w u : W, F.domain w = F.domain u

/-- Definitional unfolding of `BiIntFrame.IsConstantDomain`. -/
lemma isConstantDomain_def (F : BiIntFrame W U) :
    F.IsConstantDomain = (∀ w u : W, F.domain w = F.domain u) := rfl

/-- Characterization of `BiIntFrame.IsConstantDomain` as equality of all world domains. -/
lemma isConstantDomain_iff (F : BiIntFrame W U) :
    F.IsConstantDomain ↔ ∀ w u : W, F.domain w = F.domain u := Iff.rfl

/-- In a constant-domain Kripke frame, every world domain equals `Set.univ`. -/
theorem IsConstantDomain.domain_eq_univ {F : BiIntFrame W U} (h : F.IsConstantDomain) (w : W) :
    F.domain w = Set.univ := by
  ext d
  refine ⟨fun _ ↦ Set.mem_univ d, fun hd ↦ ?_⟩
  rw [← F.univ_eq_iUnion] at hd
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hd
  exact h w u ▸ hu

/-- A Kripke frame has constant domains if and only if every world domain equals `Set.univ`. -/
theorem isConstantDomain_iff_forall_domain_eq_univ (F : BiIntFrame W U) :
    F.IsConstantDomain ↔ ∀ w : W, F.domain w = Set.univ :=
  ⟨fun h ↦ h.domain_eq_univ, fun h w u ↦ (h w).trans (h u).symm⟩

/-- Every Kripke frame over a subsingleton world type has constant domains. -/
theorem isConstantDomain_of_subsingleton [Subsingleton W] (F : BiIntFrame W U) :
    F.IsConstantDomain :=
  fun w u ↦ by rw [Subsingleton.elim w u]

end FrameAPI

section ConstFrame

/-- The canonical constant-domain frame on nonempty `(W, U)` assigning `Set.univ` to every
world. -/
@[expose]
def const (W : Type uW) [Preorder W] [hW : Nonempty W] (U : Type uU) [Nonempty U] :
    BiIntFrame W U where
  nonempty_W := hW
  domain _ := Set.univ
  nonempty_domain _ := Set.univ_nonempty
  univ_eq_iUnion := Set.iUnion_const Set.univ
  mono _ := Set.Subset.rfl

/-- Every world in `BiIntFrame.const W U` has domain `Set.univ`. -/
@[simp, grind =]
lemma domain_const (W : Type uW) [Preorder W] [Nonempty W] (U : Type uU) [Nonempty U] (w : W) :
    (const W U).domain w = Set.univ := rfl

/-- `BiIntFrame.const W U` is a constant-domain Kripke frame. -/
theorem isConstantDomain_const (W : Type uW) [Preorder W] [Nonempty W] (U : Type uU)
    [Nonempty U] : (const W U).IsConstantDomain :=
  fun _ _ ↦ rfl

end ConstFrame

end BiIntFrame

/-! ### Bi-Intuitionistic Kripke Structures and Term Evaluation -/

/-- A first-order bi-intuitionistic Kripke structure over language `L`, preordered worlds `W`,
and ambient universe `U`, pairing an increasing-domain frame with world-independent function
interpretations preserving every world domain (`C₁`, `C₂`) and world-indexed relation
interpretations restricted to and persistent across world domains (`M`). -/
@[ext]
structure BiIntKripke (L : FirstOrder.Language.{uL, vL}) (W : Type uW) [Preorder W]
    (U : Type uU) : Type (max uL vL uW uU) where
  /-- Underlying increasing-domain Kripke frame. -/
  frame : BiIntFrame W U
  /-- World-independent interpretation of function symbols on `U`. -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → U) → U
  /-- World-indexed interpretation of relation symbols on `U`. -/
  relInterp : W → ∀ {l : ℕ}, L.Relations l → Set (Fin l → U)
  /-- Every world domain is closed under and reflects function application (`C₁` and `C₂`). -/
  funMap_mem_domain_iff : ∀ (w : W) {n : ℕ} (f : L.Functions n) (ts : Fin n → U),
    (∀ i, ts i ∈ frame.domain w) ↔ funMap f ts ∈ frame.domain w
  /-- Every tuple satisfying `relInterp w R` lies in `frame.domain w`. -/
  rel_mem_domain : ∀ {w : W} {l : ℕ} {R : L.Relations l} {ts : Fin l → U},
    ts ∈ relInterp w R → ∀ i, ts i ∈ frame.domain w
  /-- Persistence (`M`): relation satisfaction propagates upward along `w ≤ u`. -/
  rel_mono : ∀ {w u : W}, w ≤ u → ∀ {l : ℕ} {R : L.Relations l} {ts : Fin l → U},
    ts ∈ relInterp w R → ts ∈ relInterp u R

namespace BiIntKripke

section StructureAndTerms

variable {L : FirstOrder.Language.{uL, vL}} {W : Type uW} [Preorder W] {U : Type uU}
  {α : Type uα} {β : Type uβ}

/-- Forgetful `L.Structure U` recording only the world-independent function interpretations of
`M` (with empty relations), used to evaluate `L`-terms via `Term.realize`. -/
@[expose, instance_reducible]
def funStructure (M : BiIntKripke L W U) : L.Structure U where
  funMap := M.funMap
  RelMap _ _ := False

/-- Function interpretation of `M.funStructure` equals `M.funMap`. -/
lemma funStructure_funMap (M : BiIntKripke L W U) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → U) : @Structure.funMap L U M.funStructure n f ts = M.funMap f ts := rfl

/-- Relation interpretation of `M.funStructure` is identically false. -/
lemma funStructure_relMap (M : BiIntKripke L W U) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → U) : @Structure.RelMap L U M.funStructure l R ts ↔ False := Iff.rfl

/-- Classical `L.Structure U` induced by `M` at world `w : W`. -/
@[expose, instance_reducible]
def toStructureAt (M : BiIntKripke L W U) (w : W) : L.Structure U where
  funMap := M.funMap
  RelMap R ts := ts ∈ M.relInterp w R

/-- Function interpretation of `M.toStructureAt w` equals `M.funMap`. -/
lemma toStructureAt_funMap (M : BiIntKripke L W U) (w : W) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → U) : @Structure.funMap L U (M.toStructureAt w) n f ts = M.funMap f ts := rfl

/-- Relation interpretation of `M.toStructureAt w` equals `M.relInterp w`. -/
lemma toStructureAt_relMap (M : BiIntKripke L W U) (w : W) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → U) :
    @Structure.RelMap L U (M.toStructureAt w) l R ts ↔ ts ∈ M.relInterp w R := Iff.rfl

/-- World-independent evaluation of an `L.Term α` in a Kripke structure `M` under `ρ : α → U`. -/
@[expose]
def evalTerm (M : BiIntKripke L W U) (ρ : α → U) (t : L.Term α) : U :=
  @FirstOrder.Language.Term.realize L U M.funStructure α ρ t

/-- Definitional unfolding of `BiIntKripke.evalTerm`. -/
lemma evalTerm_def (M : BiIntKripke L W U) (ρ : α → U) (t : L.Term α) :
    M.evalTerm ρ t = @FirstOrder.Language.Term.realize L U M.funStructure α ρ t := rfl

/-- Evaluation of a variable term `Term.var a` returns `ρ a`. -/
@[simp, grind =]
lemma evalTerm_var (M : BiIntKripke L W U) (ρ : α → U) (a : α) :
    M.evalTerm ρ (.var a) = ρ a := rfl

/-- Evaluation of a function application `Term.func f ts` applies `M.funMap f`. -/
@[simp, grind =]
lemma evalTerm_func (M : BiIntKripke L W U) (ρ : α → U) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) :
    M.evalTerm ρ (.func f ts) = M.funMap f (fun i ↦ M.evalTerm ρ (ts i)) := rfl

/-- Relabelling a term commutes with `BiIntKripke.evalTerm`. -/
@[simp, grind =]
theorem evalTerm_relabel (M : BiIntKripke L W U) (ρ : β → U) (f : α → β) (t : L.Term α) :
    M.evalTerm ρ (t.relabel f) = M.evalTerm (ρ ∘ f) t :=
  @Term.realize_relabel L U M.funStructure _ _ t f ρ

/-- Term substitution commutes with `BiIntKripke.evalTerm`. -/
@[simp, grind =]
theorem evalTerm_subst (M : BiIntKripke L W U) (ρ : β → U) (σ : α → L.Term β) (t : L.Term α) :
    M.evalTerm ρ (t.subst σ) = M.evalTerm (fun a ↦ M.evalTerm ρ (σ a)) t :=
  @Term.realize_subst L U M.funStructure _ _ t σ ρ

/-- Evaluation of a term depends only on the restriction of `ρ` to `termVarSet t`. -/
theorem evalTerm_congr (M : BiIntKripke L W U) {ρ₁ ρ₂ : α → U} {t : L.Term α}
    (h : ∀ a ∈ BiIntBoundedFormula.termVarSet t, ρ₁ a = ρ₂ a) :
    M.evalTerm ρ₁ t = M.evalTerm ρ₂ t := by
  induction t with
  | var a => exact h a (Set.mem_singleton a)
  | func f ts ih =>
    simp only [evalTerm_func]
    congr 1
    funext i
    exact ih i fun a ha ↦ h a (Set.mem_iUnion.mpr ⟨i, ha⟩)

/-- Evaluation of a term over `α ⊕ β` depends only on the left assignment on `termVarSetLeft t`
once the right assignment `xs` is fixed. -/
theorem evalTerm_congr_left (M : BiIntKripke L W U) {ρ₁ ρ₂ : α → U} (xs : β → U)
    {t : L.Term (α ⊕ β)}
    (h : ∀ a ∈ BiIntBoundedFormula.termVarSetLeft t, ρ₁ a = ρ₂ a) :
    M.evalTerm (Sum.elim ρ₁ xs) t = M.evalTerm (Sum.elim ρ₂ xs) t := by
  refine M.evalTerm_congr fun x hx ↦ ?_
  cases x with
  | inl a => exact h a (BiIntBoundedFormula.mem_termVarSetLeft_iff.mpr hx)
  | inr _ => rfl

/-- Evaluating a term lifted along `Sum.inl` under `Sum.elim ρ xs` coincides with evaluating
under `ρ`. -/
@[grind =]
theorem evalTerm_relabel_sumInl (M : BiIntKripke L W U) (ρ : α → U) (xs : β → U)
    (t : L.Term α) : M.evalTerm (Sum.elim ρ xs) (t.relabel Sum.inl) = M.evalTerm ρ t := by
  rw [evalTerm_relabel]; rfl

/-- Evaluating `liftTermStep t` under `Sum.elim ρ (Fin.snoc xs d)` recovers the evaluation of
`t` under `Sum.elim ρ xs`. -/
@[simp, grind =]
theorem evalTerm_liftTermStep (M : BiIntKripke L W U) {n : ℕ} (ρ : α → U) (xs : Fin n → U)
    (d : U) (t : L.Term (α ⊕ Fin n)) :
    M.evalTerm (Sum.elim ρ (Fin.snoc xs d)) (BiIntBoundedFormula.liftTermStep t) =
      M.evalTerm (Sum.elim ρ xs) t := by
  rw [BiIntBoundedFormula.liftTermStep_def, evalTerm_relabel]
  congr 1
  funext x
  cases x with
  | inl a => rfl
  | inr i => simp

/-- Every constant symbol of `L` evaluates inside every world domain (`C₁`). -/
theorem const_mem_domain (M : BiIntKripke L W U) (w : W) (c : L.Constants) :
    M.funMap c default ∈ M.frame.domain w :=
  (M.funMap_mem_domain_iff w c default).mp fun i ↦ Fin.elim0 i

/-- Domain preservation (`C₁` and `C₂`) for arbitrary terms: `M.evalTerm ρ t ∈ M.frame.domain w`
iff `ρ a ∈ M.frame.domain w` for every variable `a ∈ termVarSet t`. -/
theorem evalTerm_mem_domain_iff (M : BiIntKripke L W U) (w : W) (ρ : α → U) (t : L.Term α) :
    M.evalTerm ρ t ∈ M.frame.domain w ↔
      ∀ a ∈ BiIntBoundedFormula.termVarSet t, ρ a ∈ M.frame.domain w := by
  induction t with
  | var a => simp
  | func f ts ih =>
    simp only [evalTerm_func, BiIntBoundedFormula.termVarSet_func, Set.mem_iUnion,
      forall_exists_index]
    rw [← M.funMap_mem_domain_iff w f (fun i ↦ M.evalTerm ρ (ts i))]
    simp only [ih]
    exact ⟨fun h a i ha ↦ h i a ha, fun h i a ha ↦ h a i ha⟩

/-- Domain preservation for terms over `α ⊕ Fin n` split into free and bound variables. -/
theorem evalTerm_sum_mem_domain_iff (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U)
    (xs : Fin n → U) (t : L.Term (α ⊕ Fin n)) :
    M.evalTerm (Sum.elim ρ xs) t ∈ M.frame.domain w ↔
      (∀ a ∈ BiIntBoundedFormula.termVarSetLeft t, ρ a ∈ M.frame.domain w) ∧
        (∀ i : Fin n, Sum.inr i ∈ BiIntBoundedFormula.termVarSet t → xs i ∈ M.frame.domain w) := by
  rw [evalTerm_mem_domain_iff]
  constructor
  · intro h
    refine ⟨fun a ha ↦ h (Sum.inl a) (BiIntBoundedFormula.mem_termVarSetLeft_iff.mp ha),
      fun i hi ↦ h (Sum.inr i) hi⟩
  · rintro ⟨hL, hR⟩ x hx
    cases x with
    | inl a => exact hL a (BiIntBoundedFormula.mem_termVarSetLeft_iff.mpr hx)
    | inr i => exact hR i hx

/-- Term evaluation in `M` agrees with `Term.realize` in `M.toStructureAt w` at every world. -/
theorem evalTerm_eq_realize_toStructureAt (M : BiIntKripke L W U) (w : W) (ρ : α → U)
    (t : L.Term α) :
    M.evalTerm ρ t = @Term.realize L U (M.toStructureAt w) α ρ t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [evalTerm_func, @Term.realize_func L U (M.toStructureAt w), toStructureAt_funMap]
    congr 1
    funext i
    exact ih i

/-- Views any nonempty classical `L.Structure U` as a constant-domain Kripke structure over the
one-world frame `PUnit.{1}`. -/
@[expose]
def ofStructure (L : FirstOrder.Language.{uL, vL}) (U : Type uU) [S : L.Structure U]
    [Nonempty U] : BiIntKripke L PUnit.{1} U where
  frame := BiIntFrame.const PUnit.{1} U
  funMap := S.funMap
  relInterp _ {_} R := {ts | S.RelMap R ts}
  funMap_mem_domain_iff _ _ _ := by simp
  rel_mem_domain _ _ := Set.mem_univ _
  rel_mono _ _ := id

/-- The classical structure extracted from `BiIntKripke.ofStructure L U` at `()` is `S` itself. -/
@[simp, grind =]
lemma ofStructure_toStructureAt (L : FirstOrder.Language.{uL, vL}) (U : Type uU)
    [S : L.Structure U] [Nonempty U] : (ofStructure L U).toStructureAt () = S := rfl

/-- Pullback of a Kripke structure `M` along an order isomorphism `eW : W' ≃o W` and a domain
bijection `eU : U' ≃ U`, preserving increasing domains and all forcing relations. -/
def comapEquiv {W' : Type*} [Preorder W'] {U' : Type*} (eW : W' ≃o W) (eU : U' ≃ U)
    (M : BiIntKripke L W U) : BiIntKripke L W' U' where
  frame :=
    { nonempty_W := let ⟨w⟩ := M.frame.nonempty_W; ⟨eW.symm w⟩
      domain := fun w' ↦ eU ⁻¹' M.frame.domain (eW w')
      nonempty_domain := fun w' ↦
        let ⟨d, hd⟩ := M.frame.nonempty_domain (eW w')
        ⟨eU.symm d, by simp [hd]⟩
      univ_eq_iUnion := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        have hx : eU x ∈ ⋃ w : W, M.frame.domain w := M.frame.univ_eq_iUnion.symm ▸ Set.mem_univ _
        obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
        exact ⟨eW.symm w, by simpa using hw⟩
      mono := fun hwu _ hx ↦ M.frame.mono (eW.monotone hwu) hx }
  funMap := fun f ts ↦ eU.symm (M.funMap f (eU ∘ ts))
  relInterp := fun w' {l} R ↦ {ts | eU ∘ ts ∈ M.relInterp (eW w') R}
  funMap_mem_domain_iff := fun w' n f ts ↦ by
    simp only [Set.mem_preimage, Equiv.apply_symm_apply]
    exact M.funMap_mem_domain_iff (eW w') f (eU ∘ ts)
  rel_mem_domain := fun hrel i ↦ M.rel_mem_domain hrel i
  rel_mono := fun hwu ↦ by intro _ _ _ hrel; exact M.rel_mono (eW.monotone hwu) hrel

/-- Term evaluation in `M.comapEquiv eW eU` transports via `eU`. -/
@[simp]
theorem evalTerm_comapEquiv {W' : Type*} [Preorder W'] {U' : Type*} (eW : W' ≃o W)
    (eU : U' ≃ U) (M : BiIntKripke L W U) (ρ : α → U') (t : L.Term α) :
    (M.comapEquiv eW eU).evalTerm ρ t = eU.symm (M.evalTerm (eU ∘ ρ) t) := by
  induction t with
  | var a => simp [comapEquiv]
  | func f ts ih =>
    simp only [evalTerm_func]
    rw [show (M.comapEquiv eW eU).funMap f (fun i ↦ (M.comapEquiv eW eU).evalTerm ρ (ts i)) =
        eU.symm (M.funMap f (eU ∘ fun i ↦ (M.comapEquiv eW eU).evalTerm ρ (ts i))) from rfl]
    congr 1; congr 1
    funext i
    simp only [Function.comp_apply, ih i, Equiv.apply_symm_apply]

end StructureAndTerms

end BiIntKripke

/-! ### Kripke Forcing, Heredity, Coincidence, and Semantic Substitution -/

namespace BiIntBoundedFormula

section Forcing

variable {L : FirstOrder.Language.{uL, vL}} {W : Type uW} [Preorder W] {U : Type uU}
  {α : Type uα} {β : Type uβ}

/-- Bi-intuitionistic Kripke forcing `φ.Forces M w ρ xs` at world `w : W` under free assignment
`ρ : α → U` and bound assignment `xs : Fin n → U`. -/
@[expose]
def Forces (M : BiIntKripke L W U) :
    ∀ {n : ℕ}, W → (α → U) → (Fin n → U) → BiIntBoundedFormula L α n → Prop
  | _, _, _, _, .bot => False
  | _, _, _, _, .top => True
  | _, w, ρ, xs, .rel R ts =>
    (fun i ↦ M.evalTerm (Sum.elim ρ xs) (ts i)) ∈ M.relInterp w R
  | _, w, ρ, xs, .and φ ψ => φ.Forces M w ρ xs ∧ ψ.Forces M w ρ xs
  | _, w, ρ, xs, .or φ ψ => φ.Forces M w ρ xs ∨ ψ.Forces M w ρ xs
  | _, w, ρ, xs, .imp φ ψ => ∀ u : W, w ≤ u → φ.Forces M u ρ xs → ψ.Forces M u ρ xs
  | _, w, ρ, xs, .exc φ ψ => ∃ u : W, u ≤ w ∧ φ.Forces M u ρ xs ∧ ¬ ψ.Forces M u ρ xs
  | _, w, ρ, xs, .all φ =>
    ∀ (u : W) (d : U), w ≤ u → d ∈ M.frame.domain u → φ.Forces M u ρ (Fin.snoc xs d)
  | _, w, ρ, xs, .ex φ =>
    ∃ d ∈ M.frame.domain w, φ.Forces M w ρ (Fin.snoc xs d)

/-- Falsum `bot` is never forced. -/
@[simp, grind =]
lemma forces_bot (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U) :
    (bot : BiIntBoundedFormula L α n).Forces M w ρ xs ↔ False := Iff.rfl

/-- Verum `top` is always forced. -/
@[simp, grind =]
lemma forces_top (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U) :
    (top : BiIntBoundedFormula L α n).Forces M w ρ xs ↔ True := Iff.rfl

/-- Atomic relation forcing evaluates the terms and queries `M.relInterp w R`. -/
@[simp, grind =]
lemma forces_rel (M : BiIntKripke L W U) {n l : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).Forces M w ρ xs ↔
      (fun i ↦ M.evalTerm (Sum.elim ρ xs) (ts i)) ∈ M.relInterp w R := Iff.rfl

/-- Conjunction forcing clause. -/
@[simp, grind =]
lemma forces_and (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.and ψ).Forces M w ρ xs ↔ φ.Forces M w ρ xs ∧ ψ.Forces M w ρ xs := Iff.rfl

/-- Disjunction forcing clause. -/
@[simp, grind =]
lemma forces_or (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.or ψ).Forces M w ρ xs ↔ φ.Forces M w ρ xs ∨ ψ.Forces M w ρ xs := Iff.rfl

/-- Implication forcing clause. -/
@[simp, grind =]
lemma forces_imp (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.imp ψ).Forces M w ρ xs ↔
      ∀ u : W, w ≤ u → φ.Forces M u ρ xs → ψ.Forces M u ρ xs := Iff.rfl

/-- Co-implication (exclusion) forcing clause. -/
@[simp, grind =]
lemma forces_exc (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.exc ψ).Forces M w ρ xs ↔
      ∃ u : W, u ≤ w ∧ φ.Forces M u ρ xs ∧ ¬ ψ.Forces M u ρ xs := Iff.rfl

/-- Universal quantifier forcing clause over increasing domains. -/
@[simp, grind =]
lemma forces_all (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.all.Forces M w ρ xs ↔
      ∀ (u : W) (d : U), w ≤ u → d ∈ M.frame.domain u →
        φ.Forces M u ρ (Fin.snoc xs d) := Iff.rfl

/-- Existential quantifier forcing clause at world `w`. -/
@[simp, grind =]
lemma forces_ex (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ : BiIntBoundedFormula L α (n + 1)) :
    φ.ex.Forces M w ρ xs ↔
      ∃ d ∈ M.frame.domain w, φ.Forces M w ρ (Fin.snoc xs d) := Iff.rfl

/-- Intuitionistic negation forcing clause. -/
@[simp, grind =]
lemma forces_neg (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ : BiIntBoundedFormula L α n) :
    φ.neg.Forces M w ρ xs ↔ ∀ u : W, w ≤ u → ¬ φ.Forces M u ρ xs := by
  simp [neg_def]

/-- Bi-implication forcing clause. -/
@[simp, grind =]
lemma forces_biimp (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ ψ : BiIntBoundedFormula L α n) :
    (φ.biimp ψ).Forces M w ρ xs ↔
      ∀ u : W, w ≤ u → (φ.Forces M u ρ xs ↔ ψ.Forces M u ρ xs) := by
  simp only [biimp_def, forces_and, forces_imp]
  exact ⟨fun ⟨h₁, h₂⟩ u hwu ↦ ⟨h₁ u hwu, h₂ u hwu⟩,
    fun h ↦ ⟨fun u hwu ↦ (h u hwu).mp, fun u hwu ↦ (h u hwu).mpr⟩⟩

/-- Finite list conjunction forcing clause. -/
@[simp, grind =]
lemma forces_bigAnd (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (l : List (BiIntBoundedFormula L α n)) :
    (bigAnd l).Forces M w ρ xs ↔ ∀ φ ∈ l, φ.Forces M w ρ xs := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Finite list disjunction forcing clause. -/
@[simp, grind =]
lemma forces_bigOr (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (l : List (BiIntBoundedFormula L α n)) :
    (bigOr l).Forces M w ρ xs ↔ ∃ φ ∈ l, φ.Forces M w ρ xs := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Any two zero-length bound-variable tuples `Fin 0 → U` induce the same forcing truth value. -/
lemma forces_finZero_eq (M : BiIntKripke L W U) (w : W) (ρ : α → U) (xs ys : Fin 0 → U)
    (φ : BiIntFormula L α) : φ.Forces M w ρ xs ↔ φ.Forces M w ρ ys := by
  rw [Subsingleton.elim xs ys]

/-- Forcing is invariant under pulling back a Kripke structure along `eW : W' ≃o W` and
`eU : U' ≃ U`. -/
@[simp]
theorem forces_comapEquiv_iff {W' : Type*} [Preorder W'] {U' : Type*} (eW : W' ≃o W)
    (eU : U' ≃ U) (M : BiIntKripke L W U) {n : ℕ} (w' : W') (ρ : α → U') (xs : Fin n → U')
    (φ : BiIntBoundedFormula L α n) :
    φ.Forces (M.comapEquiv eW eU) w' ρ xs ↔ φ.Forces M (eW w') (eU ∘ ρ) (eU ∘ xs) := by
  induction φ generalizing w' with
  | bot => simp
  | top => simp
  | rel R ts =>
    rw [forces_rel, forces_rel]
    have hts : (fun i ↦ eU ((M.comapEquiv eW eU).evalTerm (Sum.elim ρ xs) (ts i))) =
        (fun i ↦ M.evalTerm (Sum.elim (eU ∘ ρ) (eU ∘ xs)) (ts i)) := by
      funext i
      rw [BiIntKripke.evalTerm_comapEquiv, Equiv.apply_symm_apply]
      congr 1
      funext x
      cases x <;> rfl
    change (fun i ↦ eU ((M.comapEquiv eW eU).evalTerm (Sum.elim ρ xs) (ts i))) ∈
      M.relInterp (eW w') R ↔ _
    rw [hts]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [forces_imp]
    constructor
    · intro h u hwu h1
      have h1' := (ih₁ (eW.symm u) xs).mpr (by simpa using h1)
      have h2 := h (eW.symm u) (eW.le_symm_apply.mpr hwu) h1'
      simpa using (ih₂ (eW.symm u) xs).mp h2
    · intro h u' hwu h1
      exact (ih₂ u' xs).mpr (h (eW u') (eW.monotone hwu) ((ih₁ u' xs).mp h1))
  | exc _ _ ih₁ ih₂ =>
    simp only [forces_exc]
    constructor
    · rintro ⟨u', huw, h1, h2⟩
      exact ⟨eW u', eW.monotone huw, (ih₁ u' xs).mp h1, fun h ↦ h2 ((ih₂ u' xs).mpr h)⟩
    · rintro ⟨u, huw, h1, h2⟩
      refine ⟨eW.symm u, eW.symm_apply_le.mpr huw,
        (ih₁ (eW.symm u) xs).mpr (by simpa using h1), fun h ↦ h2 ?_⟩
      simpa using (ih₂ (eW.symm u) xs).mp h
  | all _ ih =>
    simp only [forces_all, BiIntKripke.comapEquiv]
    constructor
    · intro h u d hwu hd
      have hu := h (eW.symm u) (eU.symm d) (eW.le_symm_apply.mpr hwu) (by simpa using hd)
      have hcomp : eU ∘ Fin.snoc xs (eU.symm d) = Fin.snoc (eU ∘ xs) d := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast i => simp
      simpa [hcomp] using (ih (eW.symm u) (Fin.snoc xs (eU.symm d))).mp hu
    · intro h u' d' hwu hd
      have hcomp : eU ∘ Fin.snoc xs d' = Fin.snoc (eU ∘ xs) (eU d') := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast i => simp
      exact (ih u' (Fin.snoc xs d')).mpr (hcomp ▸ h (eW u') (eU d') (eW.monotone hwu) hd)
  | ex _ ih =>
    simp only [forces_ex, BiIntKripke.comapEquiv]
    constructor
    · rintro ⟨d', hd', h1⟩
      have hcomp : eU ∘ Fin.snoc xs d' = Fin.snoc (eU ∘ xs) (eU d') := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast i => simp
      exact ⟨eU d', hd', hcomp ▸ (ih w' (Fin.snoc xs d')).mp h1⟩
    · rintro ⟨d, hd, h1⟩
      have hcomp : eU ∘ Fin.snoc xs (eU.symm d) = Fin.snoc (eU ∘ xs) d := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast i => simp
      exact ⟨eU.symm d, by simpa using hd, (ih w' (Fin.snoc xs (eU.symm d))).mpr (hcomp ▸ h1)⟩

/-- Kripke heredity (monotonicity): if `w ≤ u` and `φ.Forces M w ρ xs`, then
`φ.Forces M u ρ xs`. -/
theorem Forces.mono {M : BiIntKripke L W U} {n : ℕ} {w u : W} (hwu : w ≤ u)
    {ρ : α → U} {xs : Fin n → U} {φ : BiIntBoundedFormula L α n}
    (h : φ.Forces M w ρ xs) : φ.Forces M u ρ xs := by
  induction φ generalizing w u with
  | bot => exact h
  | top => trivial
  | rel R ts => exact M.rel_mono hwu h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwu) (ih₂ hwu)
  | imp _ _ _ _ => exact fun v huv hφ ↦ h v (hwu.trans huv) hφ
  | exc _ _ _ _ =>
    rcases h with ⟨v, hvw, hφ, hψ⟩
    exact ⟨v, hvw.trans hwu, hφ, hψ⟩
  | all _ _ => exact fun v d huv hd ↦ h v d (hwu.trans huv) hd
  | ex _ ih =>
    rcases h with ⟨d, hd, hφ⟩
    exact ⟨d, M.frame.mono hwu hd, ih hwu hφ⟩

/-- Free-variable coincidence: forcing of `φ` depends only on `ρ` on `φ.freeVarSet`. -/
theorem Forces.congr {M : BiIntKripke L W U} {n : ℕ} {w : W} {ρ₁ ρ₂ : α → U}
    {xs : Fin n → U} {φ : BiIntBoundedFormula L α n}
    (h : ∀ a ∈ φ.freeVarSet, ρ₁ a = ρ₂ a) :
    φ.Forces M w ρ₁ xs ↔ φ.Forces M w ρ₂ xs := by
  induction φ generalizing w with
  | bot | top => rfl
  | rel R ts =>
    simp only [forces_rel]
    have hts : (fun i ↦ M.evalTerm (Sum.elim ρ₁ xs) (ts i)) =
        (fun i ↦ M.evalTerm (Sum.elim ρ₂ xs) (ts i)) := by
      funext i
      refine M.evalTerm_congr_left xs fun a ha ↦ ?_
      exact h a (Set.mem_iUnion.mpr ⟨i, ha⟩)
    rw [hts]
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | imp _ _ ih₁ ih₂ =>
    refine forall₂_congr fun u _ ↦ imp_congr
      (ih₁ fun a ha ↦ h a (Or.inl ha)) (ih₂ fun a ha ↦ h a (Or.inr ha))
  | exc _ _ ih₁ ih₂ =>
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr
      (ih₁ fun a ha ↦ h a (Or.inl ha)) (not_congr (ih₂ fun a ha ↦ h a (Or.inr ha)))
  | all _ ih =>
    exact forall₂_congr fun u d ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ih h
  | ex _ ih =>
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ ih h

/-- Free-variable coincidence formulated with `freeVarFinset`. -/
theorem Forces.congr_freeVarFinset [DecidableEq α] {M : BiIntKripke L W U} {n : ℕ} {w : W}
    {ρ₁ ρ₂ : α → U} {xs : Fin n → U} {φ : BiIntBoundedFormula L α n}
    (h : ∀ a ∈ φ.freeVarFinset, ρ₁ a = ρ₂ a) :
    φ.Forces M w ρ₁ xs ↔ φ.Forces M w ρ₂ xs :=
  Forces.congr fun a ha ↦ h a (mem_freeVarFinset_iff.mpr ha)

/-- Forcing of a closed formula (`φ.freeVarSet = ∅`) is independent of `ρ`. -/
theorem Forces.congr_of_closed {M : BiIntKripke L W U} {n : ℕ} {w : W} (ρ₁ ρ₂ : α → U)
    {xs : Fin n → U} {φ : BiIntBoundedFormula L α n} (hcl : φ.freeVarSet = ∅) :
    φ.Forces M w ρ₁ xs ↔ φ.Forces M w ρ₂ xs :=
  Forces.congr fun a ha ↦ False.elim (by rw [hcl] at ha; exact Set.notMem_empty a ha)

/-- Semantic simultaneous substitution law for `BiIntBoundedFormula.bind`. -/
theorem forces_bind (M : BiIntKripke L W U) {m n : ℕ} (w : W) (ρ : β → U) (xs : Fin n → U)
    (σ : α → L.Term (β ⊕ Fin n)) (τ : Fin m → L.Term (β ⊕ Fin n))
    (φ : BiIntBoundedFormula L α m) :
    (φ.bind σ τ).Forces M w ρ xs ↔
      φ.Forces M w (fun a ↦ M.evalTerm (Sum.elim ρ xs) (σ a))
        (fun i ↦ M.evalTerm (Sum.elim ρ xs) (τ i)) := by
  induction φ generalizing n w xs with
  | bot | top => simp
  | rel R ts =>
    simp only [bind_rel, forces_rel, BiIntKripke.evalTerm_subst]
    have hts : (fun i ↦ M.evalTerm (fun x ↦ M.evalTerm (Sum.elim ρ xs) (Sum.elim σ τ x))
        (ts i)) =
        (fun i ↦ M.evalTerm (Sum.elim (fun a ↦ M.evalTerm (Sum.elim ρ xs) (σ a))
          (fun j ↦ M.evalTerm (Sum.elim ρ xs) (τ j))) (ts i)) := by
      funext i
      congr 1
      funext x
      cases x <;> rfl
    rw [hts]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [bind_imp, forces_imp]
    exact forall₂_congr fun u _ ↦ imp_congr (ih₁ u xs σ τ) (ih₂ u xs σ τ)
  | exc _ _ ih₁ ih₂ =>
    simp only [bind_exc, forces_exc]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr
      (ih₁ u xs σ τ) (not_congr (ih₂ u xs σ τ))
  | all ψ ih =>
    simp only [bind_all, forces_all]
    refine forall₂_congr fun u d ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [ih u (Fin.snoc xs d)]
    have hρ : (fun a ↦ M.evalTerm (Sum.elim ρ (Fin.snoc xs d)) ((liftTermStep ∘ σ) a)) =
        fun a ↦ M.evalTerm (Sum.elim ρ xs) (σ a) := by
      funext a
      exact M.evalTerm_liftTermStep ρ xs d (σ a)
    have hτ : (fun j ↦ M.evalTerm (Sum.elim ρ (Fin.snoc xs d))
        (Fin.snoc (α := fun _ ↦ L.Term (β ⊕ Fin (n + 1))) (fun i ↦ liftTermStep (τ i))
          (Term.var (Sum.inr (Fin.last n))) j)) =
        Fin.snoc (fun i ↦ M.evalTerm (Sum.elim ρ xs) (τ i)) d := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [hρ, hτ]
  | ex ψ ih =>
    simp only [bind_ex, forces_ex]
    refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
    rw [ih w (Fin.snoc xs d)]
    have hρ : (fun a ↦ M.evalTerm (Sum.elim ρ (Fin.snoc xs d)) ((liftTermStep ∘ σ) a)) =
        fun a ↦ M.evalTerm (Sum.elim ρ xs) (σ a) := by
      funext a
      exact M.evalTerm_liftTermStep ρ xs d (σ a)
    have hτ : (fun j ↦ M.evalTerm (Sum.elim ρ (Fin.snoc xs d))
        (Fin.snoc (α := fun _ ↦ L.Term (β ⊕ Fin (n + 1))) (fun i ↦ liftTermStep (τ i))
          (Term.var (Sum.inr (Fin.last n))) j)) =
        Fin.snoc (fun i ↦ M.evalTerm (Sum.elim ρ xs) (τ i)) d := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [hρ, hτ]

/-- Semantic free-variable substitution law for `BiIntBoundedFormula.substFree`. -/
theorem forces_substFree (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : β → U) (xs : Fin n → U)
    (σ : α → L.Term β) (φ : BiIntBoundedFormula L α n) :
    (φ.substFree σ).Forces M w ρ xs ↔ φ.Forces M w (fun a ↦ M.evalTerm ρ (σ a)) xs := by
  rw [substFree_def, forces_bind]
  have hρ : (fun a ↦ M.evalTerm (Sum.elim ρ xs) ((σ a).relabel Sum.inl)) =
      fun a ↦ M.evalTerm ρ (σ a) := by
    funext a
    exact M.evalTerm_relabel_sumInl ρ xs (σ a)
  have hτ : (fun i ↦ M.evalTerm (Sum.elim ρ xs) ((Term.var ∘ Sum.inr) i)) = xs := rfl
  rw [hρ, hτ]

/-- Semantic free-variable relabelling law for `BiIntBoundedFormula.relabelFree`. -/
theorem forces_relabelFree (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : β → U) (xs : Fin n → U)
    (f : α → β) (φ : BiIntBoundedFormula L α n) :
    (φ.relabelFree f).Forces M w ρ xs ↔ φ.Forces M w (ρ ∘ f) xs := by
  rw [relabelFree_def, forces_substFree]
  rfl

/-- Semantic single-variable substitution law for `BiIntBoundedFormula.substSingle`. -/
theorem forces_substSingle [DecidableEq α] (M : BiIntKripke L W U) {n : ℕ} (w : W)
    (ρ : α → U) (xs : Fin n → U) (x : α) (t : L.Term α) (φ : BiIntBoundedFormula L α n) :
    (φ.substSingle x t).Forces M w ρ xs ↔
      φ.Forces M w (Function.update ρ x (M.evalTerm ρ t)) xs := by
  rw [substSingle_def, forces_substFree]
  have hρ : (fun a ↦ M.evalTerm ρ (Function.update Term.var x t a)) =
      Function.update ρ x (M.evalTerm ρ t) := by
    funext a
    by_cases ha : a = x <;> simp [ha]
  rw [hρ]

/-- Semantic bound-variable instantiation law for `BiIntBoundedFormula.instantiate`. -/
theorem forces_instantiate (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U) (xs : Fin n → U)
    (φ : BiIntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.instantiate t).Forces M w ρ xs ↔
      φ.Forces M w ρ (Fin.snoc xs (M.evalTerm (Sum.elim ρ xs) t)) := by
  rw [instantiate_def, forces_bind]
  have hρ : (fun a ↦ M.evalTerm (Sum.elim ρ xs) ((Term.var ∘ Sum.inl) a)) = ρ := rfl
  have hτ : (fun j ↦ M.evalTerm (Sum.elim ρ xs)
      (Fin.snoc (α := fun _ ↦ L.Term (α ⊕ Fin n)) (Term.var ∘ Sum.inr) t j)) =
      Fin.snoc xs (M.evalTerm (Sum.elim ρ xs) t) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hρ, hτ]

/-- Semantic zero-context bound-variable instantiation law for
`BiIntBoundedFormula.instantiate₀`. -/
theorem forces_instantiate₀ (M : BiIntKripke L W U) (w : W) (ρ : α → U) (xs : Fin 0 → U)
    (φ : BiIntBoundedFormula L α 1) (t : L.Term α) :
    (φ.instantiate₀ t).Forces M w ρ xs ↔
      φ.Forces M w ρ (Fin.snoc xs (M.evalTerm ρ t)) := by
  rw [instantiate₀_def, forces_instantiate, M.evalTerm_relabel_sumInl]

/-- Semantic variable abstraction law for `BiIntBoundedFormula.closeVar`. -/
theorem forces_closeVar [DecidableEq α] (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U)
    (ys : Fin (n + 1) → U) (x : α) (φ : BiIntBoundedFormula L α n) :
    (φ.closeVar x).Forces M w ρ ys ↔
      φ.Forces M w (Function.update ρ x (ys (Fin.last n))) (ys ∘ Fin.castSucc) := by
  rw [closeVar_def, forces_bind]
  have hρ : (fun a ↦ M.evalTerm (Sum.elim ρ ys)
      (Function.update (Term.var ∘ Sum.inl) x (.var (.inr (Fin.last n))) a)) =
      Function.update ρ x (ys (Fin.last n)) := by
    funext a
    by_cases ha : a = x <;> simp [ha]
  have hτ : (fun i ↦ M.evalTerm (Sum.elim ρ ys) ((Term.var ∘ Sum.inr ∘ Fin.castSucc) i)) =
      ys ∘ Fin.castSucc := rfl
  rw [hρ, hτ]

/-- Semantic variable abstraction at a `Fin.snoc` tuple. -/
theorem forces_closeVar_snoc [DecidableEq α] (M : BiIntKripke L W U) {n : ℕ} (w : W)
    (ρ : α → U) (xs : Fin n → U) (d : U) (x : α) (φ : BiIntBoundedFormula L α n) :
    (φ.closeVar x).Forces M w ρ (Fin.snoc xs d) ↔
      φ.Forces M w (Function.update ρ x d) xs := by
  rw [forces_closeVar, Fin.snoc_last]
  have hxs : Fin.snoc xs d ∘ Fin.castSucc = xs := by
    funext i
    simp
  rw [hxs]

/-- Semantic universal quantification over an abstracted free variable `x`. -/
theorem forces_all_closeVar [DecidableEq α] (M : BiIntKripke L W U) {n : ℕ} (w : W) (ρ : α → U)
    (xs : Fin n → U) (x : α) (φ : BiIntBoundedFormula L α n) :
    (φ.closeVar x).all.Forces M w ρ xs ↔
      ∀ (u : W) (d : U), w ≤ u → d ∈ M.frame.domain u →
        φ.Forces M u (Function.update ρ x d) xs := by
  simp only [forces_all, forces_closeVar_snoc]

/-- Successively updates a free-variable assignment `ρ : α → U` along a variable list
`xs : List α` with corresponding values `cs : Fin xs.length → U`. -/
@[expose]
def updateVars [DecidableEq α] (ρ : α → U) : (xs : List α) → (Fin xs.length → U) → α → U
  | [], _ => ρ
  | x :: xs, cs => updateVars (Function.update ρ x (cs 0)) xs (cs ∘ Fin.succ)

/-- Updating no variables leaves the assignment unchanged. -/
@[simp, grind =]
lemma updateVars_nil [DecidableEq α] (ρ : α → U) (cs : Fin ([] : List α).length → U) :
    updateVars ρ [] cs = ρ := rfl

/-- Updating along `x :: xs` updates `x` with `cs 0` and recurses on `xs` with `cs ∘ Fin.succ`. -/
@[simp, grind =]
lemma updateVars_cons [DecidableEq α] (ρ : α → U) (x : α) (xs : List α)
    (cs : Fin (x :: xs).length → U) :
    updateVars ρ (x :: xs) cs = updateVars (Function.update ρ x (cs 0)) xs (cs ∘ Fin.succ) := rfl

/-- Variables outside `xs` are unchanged by `updateVars ρ xs cs`. -/
theorem updateVars_eq_of_not_mem [DecidableEq α] (ρ : α → U) (xs : List α)
    (cs : Fin xs.length → U) {a : α} (ha : a ∉ xs) :
    updateVars ρ xs cs a = ρ a := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    rw [updateVars_cons, ih _ _ ha.2, Function.update_of_ne ha.1]

/-- Semantic universal closure law for `BiIntBoundedFormula.allClosure`. -/
theorem forces_allClosure [DecidableEq α] (M : BiIntKripke L W U) (w : W) (ρ : α → U)
    (bd : Fin 0 → U) (xs : List α) (φ : BiIntFormula L α) :
    (φ.allClosure xs).Forces M w ρ bd ↔
      ∀ (u : W) (cs : Fin xs.length → U),
        w ≤ u → (∀ i, cs i ∈ M.frame.domain u) →
        φ.Forces M u (updateVars ρ xs cs) bd := by
  induction xs generalizing w ρ with
  | nil =>
    constructor
    · intro h u _ hwu _
      exact h.mono hwu
    · intro h
      exact h w finZeroElim le_rfl fun i ↦ Fin.elim0 i
  | cons x xs ih =>
    simp only [allClosure_cons, forces_all_closeVar]
    constructor
    · intro h u cs hwu hcs
      have ihu := (ih u (Function.update ρ x (cs 0))).mp (h u (cs 0) hwu (hcs 0))
      exact ihu u (cs ∘ Fin.succ) le_rfl fun i ↦ hcs i.succ
    · intro h u c hwu hc
      refine (ih u (Function.update ρ x c)).mpr fun v cs' huv hcs' ↦ ?_
      have hdom : ∀ i : Fin (x :: xs).length,
          (Fin.cons (α := fun _ ↦ U) c cs') i ∈ M.frame.domain v := by
        intro i
        induction i using Fin.cases with
        | zero => exact M.frame.mono huv hc
        | succ j => exact hcs' j
      exact h v (Fin.cons (α := fun _ ↦ U) c cs') (hwu.trans huv) hdom

end Forcing

/-! ### Validity, Semantic Entailment, and Bridge to Classical Semantics -/

section ValidityAndBridge

variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα} {β : Type uβ}

/-- Increasing-domain Kripke validity (`⊩_ID φ`) across world universe `uW` and domain
universe `uU`. -/
@[expose]
def ValidInID (φ : BiIntFormula L α) : Prop :=
  ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
    φ.Forces M w ρ finZeroElim

/-- Definitional unfolding of `BiIntBoundedFormula.ValidInID`. -/
lemma validInID_def (φ : BiIntFormula L α) :
    ValidInID.{uL, vL, uα, uW, uU} φ =
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        φ.Forces M w ρ finZeroElim := rfl

/-- Characterization of `BiIntBoundedFormula.ValidInID`. -/
lemma validInID_iff (φ : BiIntFormula L α) :
    ValidInID.{uL, vL, uα, uW, uU} φ ↔
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        φ.Forces M w ρ finZeroElim := Iff.rfl

/-- Constant-domain Kripke validity (`⊩_CD φ`) across world universe `uW` and domain
universe `uU`. -/
@[expose]
def ValidInCD (φ : BiIntFormula L α) : Prop :=
  ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
    M.frame.IsConstantDomain → φ.Forces M w ρ finZeroElim

/-- Definitional unfolding of `BiIntBoundedFormula.ValidInCD`. -/
lemma validInCD_def (φ : BiIntFormula L α) :
    ValidInCD.{uL, vL, uα, uW, uU} φ =
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        M.frame.IsConstantDomain → φ.Forces M w ρ finZeroElim := rfl

/-- Characterization of `BiIntBoundedFormula.ValidInCD`. -/
lemma validInCD_iff (φ : BiIntFormula L α) :
    ValidInCD.{uL, vL, uα, uW, uU} φ ↔
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        M.frame.IsConstantDomain → φ.Forces M w ρ finZeroElim := Iff.rfl

/-- Increasing-domain semantic entailment (`Γ ⊩_ID φ`) across world universe `uW` and domain
universe `uU`. -/
@[expose]
def SemanticEntailsID (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) : Prop :=
  ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
    (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim

/-- Definitional unfolding of `BiIntBoundedFormula.SemanticEntailsID`. -/
lemma semanticEntailsID_def (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) :
    SemanticEntailsID.{uL, vL, uα, uW, uU} Γ φ =
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim := rfl

/-- Characterization of `BiIntBoundedFormula.SemanticEntailsID`. -/
lemma semanticEntailsID_iff (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) :
    SemanticEntailsID.{uL, vL, uα, uW, uU} Γ φ ↔
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim := Iff.rfl

/-- Constant-domain semantic entailment (`Γ ⊩_CD φ`) across world universe `uW` and domain
universe `uU`. -/
@[expose]
def SemanticEntailsCD (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) : Prop :=
  ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
    M.frame.IsConstantDomain →
    (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim

/-- Definitional unfolding of `BiIntBoundedFormula.SemanticEntailsCD`. -/
lemma semanticEntailsCD_def (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) :
    SemanticEntailsCD.{uL, vL, uα, uW, uU} Γ φ =
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        M.frame.IsConstantDomain →
        (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim := rfl

/-- Characterization of `BiIntBoundedFormula.SemanticEntailsCD`. -/
lemma semanticEntailsCD_iff (Γ : Set (BiIntFormula L α)) (φ : BiIntFormula L α) :
    SemanticEntailsCD.{uL, vL, uα, uW, uU} Γ φ ↔
      ∀ {W : Type uW} [Preorder W] {U : Type uU} (M : BiIntKripke L W U) (w : W) (ρ : α → U),
        M.frame.IsConstantDomain →
        (∀ ψ ∈ Γ, ψ.Forces M w ρ finZeroElim) → φ.Forces M w ρ finZeroElim := Iff.rfl

/-- Every increasing-domain valid formula is constant-domain valid. -/
theorem ValidInID.validInCD {φ : BiIntFormula L α}
    (h : ValidInID.{uL, vL, uα, uW, uU} φ) : ValidInCD.{uL, vL, uα, uW, uU} φ :=
  fun M w ρ _ ↦ h M w ρ

/-- Increasing-domain semantic entailment implies constant-domain semantic entailment. -/
theorem SemanticEntailsID.semanticEntailsCD {Γ : Set (BiIntFormula L α)}
    {φ : BiIntFormula L α} (h : SemanticEntailsID.{uL, vL, uα, uW, uU} Γ φ) :
    SemanticEntailsCD.{uL, vL, uα, uW, uU} Γ φ :=
  fun M w ρ _ hΓ ↦ h M w ρ hΓ

/-- Empty-premise increasing-domain entailment coincides with `ValidInID`. -/
theorem semanticEntailsID_empty_iff_validInID (φ : BiIntFormula L α) :
    SemanticEntailsID.{uL, vL, uα, uW, uU} ∅ φ ↔ ValidInID.{uL, vL, uα, uW, uU} φ :=
  ⟨fun h _ _ _ M w ρ ↦ h M w ρ fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem),
    fun h _ _ _ M w ρ _ ↦ h M w ρ⟩

/-- Empty-premise constant-domain entailment coincides with `ValidInCD`. -/
theorem semanticEntailsCD_empty_iff_validInCD (φ : BiIntFormula L α) :
    SemanticEntailsCD.{uL, vL, uα, uW, uU} ∅ φ ↔ ValidInCD.{uL, vL, uα, uW, uU} φ :=
  ⟨fun h _ _ _ M w ρ hcd ↦ h M w ρ hcd fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem),
    fun h _ _ _ M w ρ hcd _ ↦ h M w ρ hcd⟩

/-- Increasing-domain validity is preserved under free-variable substitution. -/
theorem ValidInID.substFree {φ : BiIntFormula L α} (h : ValidInID.{uL, vL, uα, uW, uU} φ)
    (σ : α → L.Term β) : ValidInID.{uL, vL, uβ, uW, uU} (φ.substFree σ) := by
  intro W _ U M w ρ
  rw [forces_substFree]
  exact h M w fun a ↦ M.evalTerm ρ (σ a)

/-- Constant-domain validity is preserved under free-variable substitution. -/
theorem ValidInCD.substFree {φ : BiIntFormula L α} (h : ValidInCD.{uL, vL, uα, uW, uU} φ)
    (σ : α → L.Term β) : ValidInCD.{uL, vL, uβ, uW, uU} (φ.substFree σ) := by
  intro W _ U M w ρ hcd
  rw [forces_substFree]
  exact h M w (fun a ↦ M.evalTerm ρ (σ a)) hcd

/-- Increasing-domain validity is preserved under finite universal closure. -/
theorem ValidInID.allClosure [DecidableEq α] {φ : BiIntFormula L α}
    (h : ValidInID.{uL, vL, uα, uW, uU} φ) (xs : List α) :
    ValidInID.{uL, vL, uα, uW, uU} (φ.allClosure xs) := by
  intro W _ U M w ρ
  rw [forces_allClosure]
  intro u cs _ _
  exact h M u (updateVars ρ xs cs)

/-- Constant-domain validity is preserved under finite universal closure. -/
theorem ValidInCD.allClosure [DecidableEq α] {φ : BiIntFormula L α}
    (h : ValidInCD.{uL, vL, uα, uW, uU} φ) (xs : List α) :
    ValidInCD.{uL, vL, uα, uW, uU} (φ.allClosure xs) := by
  intro W _ U M w ρ hcd
  rw [forces_allClosure]
  intro u cs _ _
  exact h M u (updateVars ρ xs cs) hcd

/-- Over the one-world constant-domain frame `PUnit.{1}`, Kripke forcing of any `exc`-free
(`IsIntuitionistic`) formula coincides with Mathlib's classical `BoundedFormula.Realize` in
`M.toStructureAt ()`. -/
theorem forces_toFirstOrderFormula_iff_realize {U : Type uU} (M : BiIntKripke L PUnit.{1} U)
    (ρ : α → U) {n : ℕ} (φ : BiIntBoundedFormula L α n) (h : φ.IsIntuitionistic)
    (xs : Fin n → U) :
    φ.Forces M () ρ xs ↔
      @BoundedFormula.Realize L U (M.toStructureAt ()) α n (φ.toFirstOrderFormula h) ρ xs := by
  induction φ with
  | bot => simp
  | top => simp
  | rel R ts =>
    rw [forces_rel, toFirstOrderFormula_rel]
    have hts : (fun i ↦ M.evalTerm (Sum.elim ρ xs) (ts i)) =
        (fun i ↦ @Term.realize L U (M.toStructureAt ()) (α ⊕ Fin _) (Sum.elim ρ xs) (ts i)) := by
      funext i
      exact M.evalTerm_eq_realize_toStructureAt () (Sum.elim ρ xs) (ts i)
    rw [hts]
    change (M.toStructureAt ()).RelMap R _ ↔
      @BoundedFormula.Realize L U (M.toStructureAt ()) α _ (R.boundedFormula ts) ρ xs
    rw [@BoundedFormula.realize_rel L U (M.toStructureAt ()) α _ ρ xs _ R ts]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h' := (isIntuitionistic_and ψ₁ ψ₂).mp h
    rw [forces_and, toFirstOrderFormula_and,
      @BoundedFormula.realize_inf L U (M.toStructureAt ()) α _]
    exact and_congr (ih₁ h'.1 xs) (ih₂ h'.2 xs)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have h' := (isIntuitionistic_or ψ₁ ψ₂).mp h
    rw [forces_or, toFirstOrderFormula_or,
      @BoundedFormula.realize_sup L U (M.toStructureAt ()) α _]
    exact or_congr (ih₁ h'.1 xs) (ih₂ h'.2 xs)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    have h' := (isIntuitionistic_imp ψ₁ ψ₂).mp h
    have himp : (∀ u : PUnit.{1}, () ≤ u → ψ₁.Forces M u ρ xs → ψ₂.Forces M u ρ xs) ↔
        (ψ₁.Forces M () ρ xs → ψ₂.Forces M () ρ xs) :=
      ⟨fun hi h1 ↦ hi () le_rfl h1, fun hi u _ h1 ↦ Subsingleton.elim u () ▸ hi h1⟩
    rw [forces_imp, himp, toFirstOrderFormula_imp,
      @BoundedFormula.realize_imp L U (M.toStructureAt ()) α _]
    exact imp_congr (ih₁ h'.1 xs) (ih₂ h'.2 xs)
  | exc _ _ => exact False.elim ((isIntuitionistic_exc _ _).mp h)
  | all ψ ih =>
    rw [forces_all, toFirstOrderFormula_all,
      @BoundedFormula.realize_all L U (M.toStructureAt ()) α _]
    have hcd : M.frame.IsConstantDomain := BiIntFrame.isConstantDomain_of_subsingleton M.frame
    constructor
    · intro hall d
      exact (ih h (Fin.snoc xs d)).mp (hall () d le_rfl (hcd.domain_eq_univ () ▸ Set.mem_univ d))
    · intro hall u d _ _
      rw [Subsingleton.elim u ()]
      exact (ih h (Fin.snoc xs d)).mpr (hall d)
  | ex ψ ih =>
    rw [forces_ex, toFirstOrderFormula_ex,
      @BoundedFormula.realize_ex L U (M.toStructureAt ()) α _]
    have hcd : M.frame.IsConstantDomain := BiIntFrame.isConstantDomain_of_subsingleton M.frame
    constructor
    · rintro ⟨d, _, hd⟩
      exact ⟨d, (ih h (Fin.snoc xs d)).mp hd⟩
    · rintro ⟨d, hd⟩
      exact ⟨d, hcd.domain_eq_univ () ▸ Set.mem_univ d, (ih h (Fin.snoc xs d)).mpr hd⟩

/-- Over any nonempty classical `L.Structure U`, forcing in `BiIntKripke.ofStructure L U`
coincides with classical `BoundedFormula.Realize` for every intuitionistic formula. -/
theorem forces_ofStructure_toFirstOrderFormula_iff_realize {U : Type uU} [L.Structure U]
    [Nonempty U] {n : ℕ} (ρ : α → U) (xs : Fin n → U) (φ : BiIntBoundedFormula L α n)
    (h : φ.IsIntuitionistic) :
    φ.Forces (BiIntKripke.ofStructure L U) () ρ xs ↔
      (φ.toFirstOrderFormula h).Realize ρ xs :=
  forces_toFirstOrderFormula_iff_realize (BiIntKripke.ofStructure L U) ρ φ h xs

/-- Any `CD`-valid intuitionistic formula is classically realized in every nonempty
`L.Structure U`. -/
theorem ValidInCD.realize_toFirstOrderFormula {φ : BiIntFormula L α} (hφ : φ.IsIntuitionistic)
    (hcd : ValidInCD.{uL, vL, uα, 0, uU} φ) (U : Type uU) [L.Structure U] [Nonempty U]
    (ρ : α → U) : (φ.toFirstOrderFormula hφ).Realize ρ default := by
  have h1 := (forces_ofStructure_toFirstOrderFormula_iff_realize ρ finZeroElim φ hφ).mp
    (hcd (BiIntKripke.ofStructure L U) () ρ
      (BiIntFrame.isConstantDomain_const PUnit.{1} U))
  simpa only [Subsingleton.elim (default : Fin 0 → U) finZeroElim] using h1

end ValidityAndBridge

/-! ### Bi-Intuitionistic Validities and Constant- vs. Increasing-Domain Separation -/

section ValiditiesAndWitnesses

variable {L : FirstOrder.Language.{uL, vL}} {α : Type uα}

/-- Closed bi-intuitionistic formula `∀ x, ((p(x) ≺ ∃ y, p(y)) → ⊥)` for a unary predicate
`R : L.Relations 1`. -/
@[expose]
def exclWitnessFormula (R : L.Relations 1) : BiIntFormula L α :=
  all ((rel R ![Term.var (.inr 0)]).exc (ex (rel R ![Term.var (.inr 1)]))).neg

/-- Abstracting free variables `y` and `x` out of `((p(x) ≺ ∃ y, p(y)) → ⊥)` recovers
`exclWitnessFormula R`. -/
theorem exclWitnessFormula_eq_allClosure [DecidableEq α] (R : L.Relations 1) (x y : α) :
    (((rel R ![Term.var (.inl x)]).exc
        (((rel R ![Term.var (.inl y)]).closeVar y).ex)).neg).allClosure [x] =
      exclWitnessFormula R := by
  have hy : (rel R ![Term.var (.inl y)] : BiIntFormula L α).closeVar y =
      rel R ![Term.var (.inr 0)] := by
    rw [closeVar_rel]
    congr 1
    funext i
    rw [Fin.eq_zero i]
    change Function.update (Term.var ∘ Sum.inl) y (Term.var (Sum.inr (Fin.last 0))) y = _
    rw [Function.update_self]
    rfl
  rw [hy, allClosure_cons, allClosure_nil, closeVar_neg, closeVar_exc, closeVar_rel]
  simp only [exclWitnessFormula]
  congr 1; congr 1; congr 1
  · congr 1
    funext i
    rw [Fin.eq_zero i]
    change Function.update (Term.var ∘ Sum.inl) x (Term.var (Sum.inr (Fin.last 0))) x = _
    rw [Function.update_self]
    rfl
  · rw [closeVar_def, bind_ex, bind_rel]
    congr 1; congr 1
    funext i
    rw [Fin.eq_zero i]
    change Fin.snoc (α := fun _ ↦ L.Term (α ⊕ Fin 2))
      (fun i ↦ liftTermStep ((Term.var ∘ Sum.inr ∘ Fin.castSucc) i))
      (Term.var (Sum.inr (Fin.last 1))) (Fin.last 0) = _
    rw [Fin.snoc_last]
    rfl

/-- Increasing-domain validity of `∀ x, ((p(x) ≺ ∃ y, p(y)) → ⊥)` over arbitrary language `L`
and unary relation symbol `R : L.Relations 1`. -/
theorem validInID_exists_exc_example (R : L.Relations 1) :
    ValidInID.{uL, vL, uα, uW, uU} (exclWitnessFormula R : BiIntFormula L α) := by
  intro W _ U M w ρ
  simp only [exclWitnessFormula, forces_all, forces_neg, forces_exc, forces_ex, forces_rel]
  rintro u c _ _ v _ ⟨z, _, hrel, hnot⟩
  have h0 := M.rel_mem_domain hrel 0
  have hc : c ∈ M.frame.domain z := by
    have heq : M.evalTerm (Sum.elim ρ (Fin.snoc finZeroElim c))
        ((![Term.var (.inr 0)] : Fin 1 → L.Term (α ⊕ Fin 1)) 0) = c := by
      simp only [Nat.reduceAdd, Fin.isValue, Matrix.cons_val_fin_one, BiIntKripke.evalTerm_var,
        Sum.elim_inr]
      rw [← Fin.last_zero, Fin.snoc_last]
    exact heq ▸ h0
  refine hnot ⟨c, hc, ?_⟩
  have hts : (fun i : Fin 1 ↦
      M.evalTerm (Sum.elim ρ (Fin.snoc (Fin.snoc finZeroElim c) c))
        ((![Term.var (.inr 1)] : Fin 1 → L.Term (α ⊕ Fin 2)) i)) =
      (fun i : Fin 1 ↦
        M.evalTerm (Sum.elim ρ (Fin.snoc finZeroElim c))
          ((![Term.var (.inr 0)] : Fin 1 → L.Term (α ⊕ Fin 1)) i)) := by
    funext i
    rw [Fin.eq_zero i]
    simp only [Nat.reduceAdd, Fin.isValue, Matrix.cons_val_fin_one, BiIntKripke.evalTerm_var,
      Sum.elim_inr]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last, ← Fin.last_zero, Fin.snoc_last]
  rw [hts]
  exact hrel

/-- Closed quantifier-shift formula `∀ x, (p(x) ∨ q) → ((∀ x, p(x)) ∨ q)` for unary
`p : L.Relations 1` and nullary `q : L.Relations 0`. -/
@[expose]
def quantifierShiftFormula (p : L.Relations 1) (q : L.Relations 0) : BiIntFormula L α :=
  (all ((rel p ![Term.var (.inr 0)]).or (rel q Fin.elim0))).imp
    ((all (rel p ![Term.var (.inr 0)])).or (rel q Fin.elim0))

/-- Abstracting a free variable `x` out of `(p(x) ∨ q)` yields `quantifierShiftFormula p q`. -/
theorem quantifierShiftFormula_eq_allClosure [DecidableEq α] (p : L.Relations 1)
    (q : L.Relations 0) (x : α) :
    ((((rel p ![Term.var (.inl x)]).or (rel q Fin.elim0)).allClosure [x]).imp
        (((rel p ![Term.var (.inl x)]).allClosure [x]).or (rel q Fin.elim0))) =
      quantifierShiftFormula p q := by
  simp only [allClosure_cons, allClosure_nil, closeVar_or, closeVar_rel, quantifierShiftFormula]
  congr 1
  · congr 1; congr 1
    · congr 1
      funext i
      rw [Fin.eq_zero i]
      change Function.update (Term.var ∘ Sum.inl) x (Term.var (Sum.inr (Fin.last 0))) x = _
      rw [Function.update_self]
      rfl
    · congr 1; funext i; exact Fin.elim0 i
  · congr 1; congr 1; congr 1
    funext i
    rw [Fin.eq_zero i]
    change Function.update (Term.var ∘ Sum.inl) x (Term.var (Sum.inr (Fin.last 0))) x = _
    rw [Function.update_self]
    rfl

/-- Constant-domain validity of the general quantifier-shift schema
`∀ x, (ψ ∨ θ) → ((∀ x, ψ) ∨ θ)` whenever `x ∉ θ.freeVarSet`. -/
theorem validInCD_quantifierShift_of_not_mem [DecidableEq α] {ψ θ : BiIntFormula L α} {x : α}
    (hx : x ∉ θ.freeVarSet) :
    ValidInCD.{uL, vL, uα, uW, uU}
      ((((ψ.or θ).closeVar x).all).imp ((((ψ.closeVar x).all).or θ))) := by
  intro W _ U M w ρ hcd
  simp only [forces_imp, forces_or, forces_all_closeVar]
  intro u _ hall
  by_cases hθ : θ.Forces M u ρ finZeroElim
  · exact Or.inr hθ
  · left
    intro v d huv hdv
    have hdu : d ∈ M.frame.domain u := hcd v u ▸ hdv
    have hor := hall u d le_rfl hdu
    rcases hor with hψ | hθ'
    · exact hψ.mono huv
    · refine False.elim (hθ ?_)
      refine (Forces.congr (ρ₁ := Function.update ρ x d) (ρ₂ := ρ) ?_).mp hθ'
      intro a ha
      have hax : a ≠ x := fun h ↦ hx (h ▸ ha)
      simp [Function.update, hax]

/-- Constant-domain validity of `∀ x, (p(x) ∨ q) → ((∀ x, p(x)) ∨ q)`. -/
theorem validInCD_quantifierShift (p : L.Relations 1) (q : L.Relations 0) :
    ValidInCD.{uL, vL, uα, uW, uU} (quantifierShiftFormula p q : BiIntFormula L α) := by
  intro W _ U M w ρ hcd
  simp only [quantifierShiftFormula, forces_imp, forces_or, forces_all]
  intro u _ hall
  by_cases hq : (rel q (Fin.elim0 : Fin 0 → L.Term (α ⊕ Fin 0))).Forces M u ρ finZeroElim
  · exact Or.inr hq
  · left
    intro v d huv hdv
    have hdu : d ∈ M.frame.domain u := hcd v u ▸ hdv
    rcases hall u d le_rfl hdu with hp | hq'
    · exact hp.mono huv
    · refine False.elim (hq ?_)
      simpa only [forces_rel, Subsingleton.elim
        (fun i : Fin 0 ↦ M.evalTerm (Sum.elim ρ (Fin.snoc finZeroElim d)) (Fin.elim0 i))
        (fun i : Fin 0 ↦ M.evalTerm (Sum.elim ρ finZeroElim) (Fin.elim0 i))] using hq'

private lemma fin2_le_one (x : Fin 2) : x ≤ 1 :=
  Fin.le_def.mpr (Nat.le_of_lt_succ x.isLt)

private lemma fin2_ite_le_zero_iff {n : ℕ} (ts : Fin n → Fin 2) :
    (∀ i, ts i ≤ 0) ↔ (if ∃ i, ts i = 1 then (1 : Fin 2) else 0) ≤ 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    constructor
    · intro hall
      exact absurd (hall i) (by simp [hi])
    · intro h1
      exact absurd h1 (by decide)
  · constructor
    · intro _
      exact le_rfl
    · intro _ i
      rcases hti : ts i with ⟨_ | _ | v, hv⟩
      · exact le_rfl
      · exact False.elim (h ⟨i, hti⟩)
      · omega

/-- Explicit two-world (`Fin 2`, `0 ≤ 1`), two-element (`Fin 2`) increasing-domain Kripke
structure with `domain 0 = {0}` and `domain 1 = {0, 1}`, refuting quantifier shift. -/
def quantifierShiftCountermodel (p : L.Relations 1) (q : L.Relations 0) :
    BiIntKripke L (Fin 2) (Fin 2) where
  frame :=
    { nonempty_W := ⟨0⟩
      domain := fun w ↦ {x : Fin 2 | x ≤ w}
      nonempty_domain := fun w ↦ ⟨0, Fin.zero_le w⟩
      univ_eq_iUnion := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨x, le_rfl⟩
      mono := fun hwu _ hxw ↦ hxw.trans hwu }
  funMap _ ts := if ∃ i, ts i = 1 then 1 else 0
  relInterp w l R := {ts |
    match l with
    | 0 => R = q ∧ w = 1
    | 1 => R = p ∧ ts 0 = 0
    | _ + 2 => False}
  funMap_mem_domain_iff w _ _ ts := by
    rcases w with ⟨_ | _ | w, hw⟩
    · simpa [show (⟨0, hw⟩ : Fin 2) = 0 from rfl] using fin2_ite_le_zero_iff ts
    · simp only [Set.mem_ofPred_eq]
      exact ⟨fun _ ↦ fin2_le_one _, fun _ i ↦ fin2_le_one (ts i)⟩
    · omega
  rel_mem_domain {w l R ts} hrel i := by
    cases l with
    | zero => exact Fin.elim0 i
    | succ l =>
      cases l with
      | zero =>
        simp only [Set.mem_ofPred_eq]
        rcases hrel with ⟨_, h0⟩
        rw [Fin.eq_zero i, h0]
        exact Fin.zero_le w
      | succ l => exact False.elim hrel
  rel_mono {w u} hwu {l R ts} hrel := by
    cases l with
    | zero =>
      rcases hrel with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      rcases u with ⟨_ | _ | u, hu⟩
      · have h10 : (1 : Fin 2) ≤ 0 := hwu
        exact absurd h10 (by decide)
      · rfl
      · omega
    | succ l =>
      cases l with
      | zero => exact hrel
      | succ l => exact False.elim hrel

/-- World `0` of `quantifierShiftCountermodel p q` has domain `{0}`. -/
@[simp]
lemma quantifierShiftCountermodel_domain_zero (p : L.Relations 1) (q : L.Relations 0) :
    (quantifierShiftCountermodel p q).frame.domain 0 = {0} := by
  ext x
  simp [quantifierShiftCountermodel]

/-- World `1` of `quantifierShiftCountermodel p q` has domain `{0, 1}`. -/
@[simp]
lemma quantifierShiftCountermodel_domain_one (p : L.Relations 1) (q : L.Relations 0) :
    (quantifierShiftCountermodel p q).frame.domain 1 = {0, 1} := by
  ext x
  rcases x with ⟨_ | _ | x, hx⟩
  · simp [quantifierShiftCountermodel]
  · simp [quantifierShiftCountermodel]
  · omega

/-- At world `0` of `quantifierShiftCountermodel p q`, `quantifierShiftFormula p q` fails under
every free-variable assignment `ρ` and zero-length tuple `bd`. -/
theorem quantifierShiftCountermodel_not_forces (p : L.Relations 1) (q : L.Relations 0)
    (ρ : α → Fin 2) (bd : Fin 0 → Fin 2) :
    ¬ (quantifierShiftFormula p q).Forces (quantifierShiftCountermodel p q) 0 ρ bd := by
  intro h
  simp only [quantifierShiftFormula, forces_imp, forces_or, forces_all] at h
  have hall : ∀ (u : Fin 2) (d : Fin 2), 0 ≤ u →
      d ∈ (quantifierShiftCountermodel p q).frame.domain u →
      (rel p ![Term.var (.inr 0)]).Forces (quantifierShiftCountermodel p q) u ρ (Fin.snoc bd d) ∨
        (rel q (Fin.elim0 : Fin 0 → L.Term (α ⊕ Fin 1))).Forces
          (quantifierShiftCountermodel p q) u ρ (Fin.snoc bd d) := by
    intro u d _ hd
    rcases u with ⟨_ | _ | u, hu⟩
    · left
      have hd0 : d = 0 := by simpa using hd
      simp only [forces_rel]
      refine ⟨rfl, ?_⟩
      simp only [quantifierShiftCountermodel, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_fin_one,
        BiIntKripke.evalTerm_var, Sum.elim_inr]
      rw [← Fin.last_zero, Fin.snoc_last]
      exact hd0
    · right
      simp only [forces_rel]
      exact ⟨rfl, rfl⟩
    · omega
  rcases h 0 le_rfl hall with hp | hq
  · have h1 := hp 1 1 (by decide) (by simp)
    simp only [forces_rel] at h1
    have h01 : (1 : Fin 2) = 0 := by
      have h1' := h1.2
      simp only [quantifierShiftCountermodel, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_fin_one,
        BiIntKripke.evalTerm_var, Sum.elim_inr] at h1'
      rw [← Fin.last_zero, Fin.snoc_last] at h1'
      exact h1'
    exact absurd h01 (by decide)
  · simp only [forces_rel] at hq
    have h01 : (0 : Fin 2) = 1 := hq.2
    exact absurd h01 (by decide)

/-- Explicit two-world, two-element increasing-domain countermodel separating `ValidInID` from
`ValidInCD` on the quantifier-shift formula. -/
theorem exists_countermodel_quantifierShift_id (p : L.Relations 1) (q : L.Relations 0) :
    ∃ (M : BiIntKripke L (Fin 2) (Fin 2)) (w : Fin 2) (ρ : α → Fin 2),
      M.frame.domain 0 = {0} ∧ M.frame.domain 1 = {0, 1} ∧
        ¬ (quantifierShiftFormula p q).Forces M w ρ finZeroElim :=
  ⟨quantifierShiftCountermodel p q, 0, fun _ ↦ 0,
    quantifierShiftCountermodel_domain_zero p q,
    quantifierShiftCountermodel_domain_one p q,
    quantifierShiftCountermodel_not_forces p q (fun _ ↦ 0) finZeroElim⟩

/-- The quantifier-shift formula is not increasing-domain valid at world/domain universes
`(0, 0)`. -/
theorem not_validInID_quantifierShift (p : L.Relations 1) (q : L.Relations 0) :
    ¬ ValidInID.{uL, vL, uα, 0, 0} (quantifierShiftFormula p q : BiIntFormula L α) := by
  intro hvalid
  exact quantifierShiftCountermodel_not_forces p q (fun _ ↦ 0) finZeroElim
    (hvalid (quantifierShiftCountermodel p q) 0 fun _ ↦ 0)

/-- The quantifier-shift formula is not increasing-domain valid in arbitrary world and domain
universes `(uW, uU)`. -/
theorem not_validInID_quantifierShift_univ (p : L.Relations 1) (q : L.Relations 0) :
    ¬ ValidInID.{uL, vL, uα, uW, uU} (quantifierShiftFormula p q : BiIntFormula L α) := by
  intro hvalid
  let instW : Preorder (ULift.{uW} (Fin 2)) := Preorder.lift ULift.down
  let eW : ULift.{uW} (Fin 2) ≃o Fin 2 :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  let eU : ULift.{uU} (Fin 2) ≃ Fin 2 := Equiv.ulift
  let M : BiIntKripke L (ULift.{uW} (Fin 2)) (ULift.{uU} (Fin 2)) :=
    (quantifierShiftCountermodel p q).comapEquiv eW eU
  let ρ : α → ULift.{uU} (Fin 2) := fun _ ↦ ⟨0⟩
  have h0 := @hvalid (ULift.{uW} (Fin 2)) instW (ULift.{uU} (Fin 2)) M ⟨0⟩ ρ
  have h0' : (quantifierShiftFormula p q).Forces (quantifierShiftCountermodel p q) 0
      (eU ∘ ρ) (eU ∘ finZeroElim) :=
    (forces_comapEquiv_iff eW eU (quantifierShiftCountermodel p q)
      ⟨0⟩ ρ finZeroElim (quantifierShiftFormula p q)).mp h0
  exact quantifierShiftCountermodel_not_forces p q (eU ∘ ρ) (eU ∘ finZeroElim) h0'

end ValiditiesAndWitnesses

end BiIntBoundedFormula

end PaperLib.BiIntFirstOrder
