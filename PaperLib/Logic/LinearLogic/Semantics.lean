module

public import PaperLib.Logic.LinearLogic.Calculus
public import PaperLib.Logic.LinearLogic.PhaseSpace
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.ModelTheory.Semantics

/-!
# Phase, Residuated, and Kripke Semantics for First-Order ILL

This module develops three sound model classes for first-order intuitionistic linear logic
($\mathrm{ILL}$) over an arbitrary `FirstOrder.Language`:

1. **Phase-exponential spaces (`LinearLogic.PhaseExpSpace`)**:
   an `IntuitionisticPhaseSpace` equipped with a distinguished closed falsum `bot` absorbing
   pointwise multiplication and an idempotent submonoid `expMonoid` contained in `closure {1}`.
   Defines the exponential modality `PhaseExpSpace.bang`, verifies its algebraic properties
   (`bang_mem`, `bang_subset`, `bang_subset_one`, `bang_subset_mul_self`,
   `closure_mul_bang_subset_bang`), defines formula interpretation `PhaseExpSpace.interp` (and
   general valuation interpretation `PhaseExpSpace.interpWith`) with `relabel`/`subst`/`inst`
   lemmas, and proves soundness `PhaseExpSpace.sound`.
2. **Complete residuated exponential algebras (`LinearLogic.ResiduatedExpAlgebra`)**:
   a `CompleteLattice` with a residuated `CommMonoid` and an interior exponential `bang` whose
   image forms a submonoid of idempotent sub-unit elements. Defines `ResiduatedExpAlgebra.interp`
   and `ResiduatedExpAlgebra.interpWith`, proves soundness `ResiduatedExpAlgebra.sound`, and
   constructs `ResiduatedExpAlgebra.ofHeytingAlgebra` (which validates the `PRO` axiom).
3. **First-order Kripke structures (`LinearLogic.KripkeStructure`)**:
   persistent relational Kripke models over a preorder `(W, ≤)` and nonempty `L`-structure `D`,
   with forcing `KripkeStructure.Forces`, persistence `KripkeStructure.Forces.mono`, substitution
   and relabelling laws, and soundness `KripkeStructure.sound` (and `KripkeStructure.sound_pro`
   for `ProAx`, i.e., `A ⊢ !A`).

## Main declarations

- `LinearLogic.PhaseExpSpace`, `LinearLogic.PhaseExpSpace.bang`,
  `LinearLogic.PhaseExpSpace.interpWith`, `LinearLogic.PhaseExpSpace.interp`,
  `LinearLogic.PhaseExpSpace.soundWith`, `LinearLogic.PhaseExpSpace.sound`,
  `LinearLogic.PhaseExpSpace.sound_proves`, `LinearLogic.PhaseExpSpace.discrete`,
  `LinearLogic.PhaseExpSpace.indiscrete`, `LinearLogic.PhaseExpSpace.upwardNat`:
  phase-exponential spaces, formula semantics, soundness, and benchmark instances.
- `LinearLogic.ResiduatedExpAlgebra`, `LinearLogic.ResiduatedExpAlgebra.interpWith`,
  `LinearLogic.ResiduatedExpAlgebra.interp`, `LinearLogic.ResiduatedExpAlgebra.soundWith`,
  `LinearLogic.ResiduatedExpAlgebra.sound`, `LinearLogic.ResiduatedExpAlgebra.sound_proves`,
  `LinearLogic.ResiduatedExpAlgebra.ofHeytingAlgebra`:
  complete residuated exponential algebras, soundness, and Heyting algebra constructor.
- `LinearLogic.ProAx`, `LinearLogic.KripkeStructure`, `LinearLogic.KripkeStructure.Forces`,
  `LinearLogic.KripkeStructure.Forces.mono`, `LinearLogic.KripkeStructure.sound`,
  `LinearLogic.KripkeStructure.sound_pro`:
  promotion axiom schema and Kripke forcing semantics for `ILL + PRO`.
-/

@[expose] public section

open scoped Pointwise

namespace LinearLogic

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Phase-exponential spaces and soundness -/

/-- A phase-exponential space on a commutative monoid `M` extends an `IntuitionisticPhaseSpace M`
with a distinguished bottom closed set `bot` absorbing pointwise multiplication and an idempotent
submonoid `expMonoid` contained in `closure {1}`. -/
@[ext]
structure PhaseExpSpace (M : Type*) [CommMonoid M] extends IntuitionisticPhaseSpace M where
  /-- The distinguished closed falsum set `⊥₀`. -/
  bot : Set M
  /-- `bot` is closed. -/
  bot_mem' : bot ∈ closedSets
  /-- `bot` is contained in every closed set. -/
  bot_subset' : ∀ Z ∈ closedSets, bot ⊆ Z
  /-- Pointwise multiplication preserves `bot`. -/
  mul_bot_subset' : ∀ X : Set M, X * bot ⊆ bot
  /-- The exponential submonoid `K`. -/
  expMonoid : Submonoid M
  /-- `K` is contained in `closure {1}`. -/
  exp_subset_one' : (expMonoid : Set M) ⊆ toIntuitionisticPhaseSpace.closure {1}
  /-- Every element of `K` belongs to the closure of `{k * k}`. -/
  exp_idempotent' : ∀ k ∈ expMonoid, k ∈ toIntuitionisticPhaseSpace.closure {k * k}

namespace PhaseExpSpace

section Algebra

variable {M : Type*} [CommMonoid M] (P : PhaseExpSpace M)

/-- The bottom set `P.bot` belongs to `P.closedSets`. -/
@[simp]
theorem bot_mem : P.bot ∈ P.closedSets :=
  P.bot_mem'

/-- The bottom set `P.bot` is contained in every closed set `Z ∈ P.closedSets`. -/
theorem bot_subset {Z : Set M} (hZ : Z ∈ P.closedSets) : P.bot ⊆ Z :=
  P.bot_subset' Z hZ

/-- Pointwise multiplication by any set maps `P.bot` into `P.bot`. -/
theorem mul_bot_subset (X : Set M) : X * P.bot ⊆ P.bot :=
  P.mul_bot_subset' X

/-- Pointwise multiplication on the right by any set maps `P.bot` into `P.bot`. -/
theorem bot_mul_subset (X : Set M) : P.bot * X ⊆ P.bot := by
  rw [mul_comm]
  exact P.mul_bot_subset X

/-- `P.bot` coincides with `P.closure ∅`. -/
theorem bot_eq_closure_empty : P.bot = P.closure ∅ :=
  Set.Subset.antisymm
    (P.bot_subset (P.closure_mem ∅))
    (P.closure_minimal (Set.empty_subset P.bot) P.bot_mem)

/-- Every element of `P.expMonoid` belongs to `P.closure {1}`. -/
theorem exp_subset_one : (P.expMonoid : Set M) ⊆ P.closure {1} :=
  P.exp_subset_one'

/-- Every `k ∈ P.expMonoid` belongs to `P.closure {k * k}`. -/
theorem exp_idempotent {k : M} (hk : k ∈ P.expMonoid) : k ∈ P.closure {k * k} :=
  P.exp_idempotent' k hk

private lemma closure_mul_eq (X Y : Set M) :
    P.closure (P.closure X * Y) = P.closure (X * Y) :=
  Set.Subset.antisymm
    (P.closure_minimal (P.closure_mul_subset X Y) (P.closure_mem (X * Y)))
    (P.closure_mono (Set.mul_subset_mul (P.subset_closure X) Set.Subset.rfl))

private lemma mul_closure_eq (X Y : Set M) :
    P.closure (X * P.closure Y) = P.closure (X * Y) := by
  rw [mul_comm, mul_comm X Y]
  exact P.closure_mul_eq Y X

/-- The phase-exponential operator `!X := closure (X ∩ expMonoid)`. -/
def bang (X : Set M) : Set M :=
  P.closure (X ∩ (P.expMonoid : Set M))

/-- Definitional unfolding of `PhaseExpSpace.bang`. -/
theorem bang_def (X : Set M) : P.bang X = P.closure (X ∩ (P.expMonoid : Set M)) := rfl

/-- `P.bang X` is always a closed set in `P`. -/
@[simp]
theorem bang_mem (X : Set M) : P.bang X ∈ P.closedSets :=
  P.closure_mem _

/-- Monotonicity of `PhaseExpSpace.bang`. -/
theorem bang_mono {X Y : Set M} (h : X ⊆ Y) : P.bang X ⊆ P.bang Y :=
  P.closure_mono (Set.inter_subset_inter_left _ h)

/-- `P.bang X` is contained in `P.closure X`. -/
theorem bang_subset_closure (X : Set M) : P.bang X ⊆ P.closure X :=
  P.closure_mono Set.inter_subset_left

/-- Dereliction in phase spaces: when `X` is closed, `P.bang X ⊆ X`. -/
theorem bang_subset {X : Set M} (hX : X ∈ P.closedSets) : P.bang X ⊆ X :=
  P.closure_minimal Set.inter_subset_left hX

/-- Weakening bound in phase spaces: `P.bang X ⊆ P.closure {1}`. -/
theorem bang_subset_one (X : Set M) : P.bang X ⊆ P.closure {1} :=
  P.closure_minimal (Set.inter_subset_right.trans P.exp_subset_one) (P.closure_mem {1})

/-- Contraction bound in phase spaces: `P.bang X ⊆ P.closure (P.bang X * P.bang X)`. -/
theorem bang_subset_mul_self (X : Set M) :
    P.bang X ⊆ P.closure (P.bang X * P.bang X) := by
  refine P.closure_minimal ?_ (P.closure_mem _)
  rintro k ⟨hkX, hkK⟩
  have hkBang : k ∈ P.bang X := P.subset_closure _ ⟨hkX, hkK⟩
  have hkk : {k * k} ⊆ P.bang X * P.bang X :=
    Set.singleton_subset_iff.mpr (Set.mul_mem_mul hkBang hkBang)
  exact P.closure_mono hkk (P.exp_idempotent hkK)

private lemma closure_map_closure_prod {ι : Type*} (Γ : Multiset ι) (g : ι → Set M) :
    P.closure ((Γ.map (fun i ↦ P.closure (g i))).prod) = P.closure ((Γ.map g).prod) := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons a Γ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    calc
      P.closure (P.closure (g a) * (Γ.map (fun i ↦ P.closure (g i))).prod)
        = P.closure (P.closure (g a) * P.closure ((Γ.map (fun i ↦ P.closure (g i))).prod)) :=
          (P.mul_closure_eq _ _).symm
      _ = P.closure (P.closure (g a) * P.closure ((Γ.map g).prod)) := by rw [ih]
      _ = P.closure (g a * (Γ.map g).prod) := P.closure_mul_closure_eq _ _

private lemma map_prod_subset_expMonoid {ι : Type*} (Γ : Multiset ι) (g : ι → Set M)
    (hg : ∀ i ∈ Γ, g i ⊆ (P.expMonoid : Set M)) :
    (Γ.map g).prod ⊆ (P.expMonoid : Set M) := by
  induction Γ using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    intro x hx
    rw [Set.mem_one.mp hx]
    exact P.expMonoid.one_mem
  | cons a Γ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha : g a ⊆ (P.expMonoid : Set M) := hg a (Multiset.mem_cons_self a Γ)
    have hΓ : ∀ i ∈ Γ, g i ⊆ (P.expMonoid : Set M) :=
      fun i hi ↦ hg i (Multiset.mem_cons_of_mem hi)
    rintro z hz
    rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact P.expMonoid.mul_mem (ha hx) (ih hΓ hy)

/-- Promotion rule (`!R`) on a `!`-prefixed multiset context: if `closure (∏ i ∈ Γ, !f i) ⊆ A`,
then `closure (∏ i ∈ Γ, !f i) ⊆ !A`. -/
theorem closure_mul_bang_subset_bang {ι : Type*} (Γ : Multiset ι) (f : ι → Set M) {A : Set M}
    (h : P.closure ((Γ.map (fun i ↦ P.bang (f i))).prod) ⊆ A) :
    P.closure ((Γ.map (fun i ↦ P.bang (f i))).prod) ⊆ P.bang A := by
  have heq : P.closure ((Γ.map (fun i ↦ P.bang (f i))).prod) =
      P.closure ((Γ.map (fun i ↦ f i ∩ (P.expMonoid : Set M))).prod) := by
    simpa only [bang_def] using P.closure_map_closure_prod Γ (fun i ↦ f i ∩ (P.expMonoid : Set M))
  rw [heq]
  refine P.closure_mono ?_
  intro x hx
  refine ⟨?_, P.map_prod_subset_expMonoid Γ (fun i ↦ f i ∩ (P.expMonoid : Set M))
    (fun _ _ ↦ Set.inter_subset_right) hx⟩
  refine h (P.subset_closure _ ?_)
  have hsub : (Γ.map (fun i ↦ f i ∩ (P.expMonoid : Set M))).prod ⊆
      (Γ.map (fun i ↦ P.bang (f i))).prod := by
    clear h heq x hx
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons a Γ ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact Set.mul_subset_mul (P.subset_closure _) ih
  exact hsub hx

end Algebra

section Semantics

/-- Interprets an `ILLFormula L α` in `PhaseExpSpace` `P` over an `L`-structure `D`, a relation
valuation `V`, and a variable assignment `ρ : α → D`. -/
def interpWith {M : Type*} [CommMonoid M] (P : PhaseExpSpace M) {L : FirstOrder.Language.{u, v}}
    {D : Type*} (_S : L.Structure D) (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → Set M)
    {α : Type w} (ρ : α → D) : ILLFormula L α → Set M
  | .atom R ts => V R (fun i ↦ (ts i).realize ρ)
  | .zero => P.bot
  | .one => P.closure {1}
  | .top => Set.univ
  | .tensor φ ψ => P.closure (P.interpWith _S V ρ φ * P.interpWith _S V ρ ψ)
  | .awith φ ψ => P.interpWith _S V ρ φ ∩ P.interpWith _S V ρ ψ
  | .oplus φ ψ => P.closure (P.interpWith _S V ρ φ ∪ P.interpWith _S V ρ ψ)
  | .lolli φ ψ => setLolli (P.interpWith _S V ρ φ) (P.interpWith _S V ρ ψ)
  | .bang φ => P.bang (P.interpWith _S V ρ φ)
  | .all φ => ⋂ d : D, P.interpWith _S V (Option.elim · d ρ) φ
  | .ex φ => P.closure (⋃ d : D, P.interpWith _S V (Option.elim · d ρ) φ)

/-- Interprets an `ILLFormula L α` in `PhaseExpSpace` `P` using the crisp relation interpretation
of `S : L.Structure D` (`P.closure {1}` when true, `P.bot` when false). -/
noncomputable def interp {M : Type*} [CommMonoid M] (P : PhaseExpSpace M)
    {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D) {α : Type w}
    (ρ : α → D) (φ : ILLFormula L α) : Set M :=
  P.interpWith S
    (fun {l} R v ↦ by
      classical
      exact if S.RelMap R v then P.closure {1} else P.bot)
    ρ φ

/-- Definitional expansion of `PhaseExpSpace.interp` in terms of `interpWith`. -/
theorem interp_eq_interpWith {M : Type*} [CommMonoid M] (P : PhaseExpSpace M)
    {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D) {α : Type w}
    (ρ : α → D) (φ : ILLFormula L α) :
    P.interp S ρ φ = P.interpWith S
      (fun {l} R v ↦ by
        classical
        exact if S.RelMap R v then P.closure {1} else P.bot)
      ρ φ := rfl

section InterpWithLemmas

variable {M : Type*} [CommMonoid M] (P : PhaseExpSpace M)
variable {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D)
variable (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → Set M)

@[simp] theorem interpWith_atom {α : Type w} (ρ : α → D) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term α) :
    P.interpWith S V ρ (.atom R ts) = V R (fun i ↦ (ts i).realize ρ) := rfl

@[simp] theorem interpWith_zero {α : Type w} (ρ : α → D) :
    P.interpWith S V ρ .zero = P.bot := rfl

@[simp] theorem interpWith_one {α : Type w} (ρ : α → D) :
    P.interpWith S V ρ .one = P.closure {1} := rfl

@[simp] theorem interpWith_top {α : Type w} (ρ : α → D) :
    P.interpWith S V ρ .top = Set.univ := rfl

@[simp] theorem interpWith_tensor {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    P.interpWith S V ρ (.tensor φ ψ) =
      P.closure (P.interpWith S V ρ φ * P.interpWith S V ρ ψ) := rfl

@[simp] theorem interpWith_awith {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    P.interpWith S V ρ (.awith φ ψ) =
      P.interpWith S V ρ φ ∩ P.interpWith S V ρ ψ := rfl

@[simp] theorem interpWith_oplus {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    P.interpWith S V ρ (.oplus φ ψ) =
      P.closure (P.interpWith S V ρ φ ∪ P.interpWith S V ρ ψ) := rfl

@[simp] theorem interpWith_lolli {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    P.interpWith S V ρ (.lolli φ ψ) =
      setLolli (P.interpWith S V ρ φ) (P.interpWith S V ρ ψ) := rfl

@[simp] theorem interpWith_bang {α : Type w} (ρ : α → D) (φ : ILLFormula L α) :
    P.interpWith S V ρ (.bang φ) = P.bang (P.interpWith S V ρ φ) := rfl

@[simp] theorem interpWith_all {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) :
    P.interpWith S V ρ (.all φ) = ⋂ d : D, P.interpWith S V (Option.elim · d ρ) φ := rfl

@[simp] theorem interpWith_ex {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) :
    P.interpWith S V ρ (.ex φ) =
      P.closure (⋃ d : D, P.interpWith S V (Option.elim · d ρ) φ) := rfl

/-- Every formula interpretation `P.interpWith S V ρ φ` is closed whenever `V` takes values in
`P.closedSets`. -/
theorem interpWith_mem (hV : ∀ {l : ℕ} (R : L.Relations l) (v : Fin l → D), V R v ∈ P.closedSets)
    {α : Type w} (ρ : α → D) (φ : ILLFormula L α) :
    P.interpWith S V ρ φ ∈ P.closedSets := by
  induction φ with
  | atom R ts => exact hV R _
  | zero => exact P.bot_mem
  | one => exact P.closure_mem _
  | top => exact P.univ_mem
  | tensor _ _ _ _ => exact P.closure_mem _
  | awith _ _ ih₁ ih₂ => exact P.inter_mem (ih₁ ρ) (ih₂ ρ)
  | oplus _ _ _ _ => exact P.closure_mem _
  | lolli _ _ _ ih₂ => exact P.setLolli_mem _ (ih₂ ρ)
  | bang _ _ => exact P.bang_mem _
  | all _ ih => exact P.iInter_mem fun d ↦ ih (Option.elim · d ρ)
  | ex _ _ => exact P.closure_mem _

/-- Every formula interpretation `P.interp S ρ φ` belongs to `P.closedSets`. -/
@[simp]
theorem interp_mem {α : Type w} (ρ : α → D) (φ : ILLFormula L α) :
    P.interp S ρ φ ∈ P.closedSets := by
  refine P.interpWith_mem S _ ?_ ρ φ
  intro l R v
  classical
  split_ifs
  · exact P.closure_mem _
  · exact P.bot_mem

private lemma optionElim_comp_map {α β : Type w} (d : D) (ρ : β → D) (f : α → β) :
    (Option.elim · d ρ) ∘ Option.map f = (Option.elim · d (ρ ∘ f)) := by
  funext x; cases x <;> rfl

/-- Relabelling invariance of `PhaseExpSpace.interpWith`. -/
theorem interpWith_relabel {α β : Type w} (f : α → β) (ρ : β → D) (φ : ILLFormula L α) :
    P.interpWith S V ρ (φ.relabel f) = P.interpWith S V (ρ ∘ f) φ := by
  induction φ generalizing β with
  | atom R ts => simp [interpWith_atom, Term.realize_relabel, Function.comp_def]
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.relabel_all, interpWith_all]
    refine Set.iInter_congr fun d ↦ ?_; rw [ih (Option.map f), optionElim_comp_map]
  | ex _ ih =>
    simp only [ILLFormula.relabel_ex, interpWith_ex]; congr 1
    refine Set.iUnion_congr fun d ↦ ?_; rw [ih (Option.map f), optionElim_comp_map]

/-- Relabelling invariance of `PhaseExpSpace.interp`. -/
@[simp]
theorem interp_relabel {α β : Type w} (f : α → β) (ρ : β → D) (φ : ILLFormula L α) :
    P.interp S ρ (φ.relabel f) = P.interp S (ρ ∘ f) φ :=
  P.interpWith_relabel S _ f ρ φ

/-- Simultaneous substitution lemma for `PhaseExpSpace.interpWith`. -/
theorem interpWith_subst {α β : Type w} (σ : α → L.Term β) (ρ : β → D) (φ : ILLFormula L α) :
    P.interpWith S V ρ (φ.subst σ) = P.interpWith S V (fun a ↦ (σ a).realize ρ) φ := by
  induction φ generalizing β with
  | atom R ts => simp [interpWith_atom, Term.realize_subst]
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.subst_all, interpWith_all]
    refine Set.iInter_congr fun d ↦ ?_; rw [ih (ILLFormula.liftSubst σ)]
    congr 1; funext x; cases x with
    | none => rfl
    | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl
  | ex _ ih =>
    simp only [ILLFormula.subst_ex, interpWith_ex]; congr 1
    refine Set.iUnion_congr fun d ↦ ?_; rw [ih (ILLFormula.liftSubst σ)]
    congr 1; funext x; cases x with
    | none => rfl
    | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl

/-- Simultaneous substitution lemma for `PhaseExpSpace.interp`. -/
@[simp]
theorem interp_subst {α β : Type w} (σ : α → L.Term β) (ρ : β → D) (φ : ILLFormula L α) :
    P.interp S ρ (φ.subst σ) = P.interp S (fun a ↦ (σ a).realize ρ) φ :=
  P.interpWith_subst S _ σ ρ φ

/-- Single-variable instantiation lemma for `PhaseExpSpace.interpWith`. -/
theorem interpWith_inst {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) (t : L.Term α) :
    P.interpWith S V ρ (φ.inst t) = P.interpWith S V (Option.elim · (t.realize ρ) ρ) φ := by
  rw [ILLFormula.inst_def, P.interpWith_subst]; congr 1; funext x; cases x <;> rfl

/-- Single-variable instantiation lemma for `PhaseExpSpace.interp`. -/
@[simp]
theorem interp_inst {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) (t : L.Term α) :
    P.interp S ρ (φ.inst t) = P.interp S (Option.elim · (t.realize ρ) ρ) φ :=
  P.interpWith_inst S _ ρ φ t

end InterpWithLemmas

section Soundness

variable {M : Type*} [CommMonoid M] (P : PhaseExpSpace M)

/-- Soundness of `ILLDeriv` in a `PhaseExpSpace` with respect to an arbitrary `closedSets`-valued
relation valuation `V`. -/
theorem soundWith {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D)
    (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → Set M)
    (hV : ∀ {l : ℕ} (R : L.Relations l) (v : Fin l → D), V R v ∈ P.closedSets)
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → P.interpWith S V ρ A ⊆ P.interpWith S V ρ B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L Ax Γ C) (ρ : α → D) :
    P.closure ((Γ.map (P.interpWith S V ρ)).prod) ⊆ P.interpWith S V ρ C := by
  induction h with
  | id A =>
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    exact P.closure_minimal Set.Subset.rfl (P.interpWith_mem S V hV ρ A)
  | @cut α Γ Δ A C d₁ d₂ ih₁ ih₂ =>
    rw [Multiset.map_add, Multiset.prod_add]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h₁ : (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ A :=
      (P.subset_closure _).trans (ih₁ ρ)
    have h₂ : P.interpWith S V ρ A * (Δ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ C := by
      have h₂' := (P.subset_closure _).trans (ih₂ ρ)
      simpa only [Multiset.map_cons, Multiset.prod_cons] using h₂'
    exact (Set.mul_subset_mul h₁ Set.Subset.rfl).trans h₂
  | ax ha =>
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    exact P.closure_minimal (hAx ρ ha) (P.interpWith_mem S V hV ρ _)
  | @oneL α Γ C _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_one]; rw [P.closure_mul_eq]
    have hsub : {1} * (Γ.map (P.interpWith S V ρ)).prod = (Γ.map (P.interpWith S V ρ)).prod := by
      change (1 : Set M) * _ = _; rw [one_mul]
    rw [hsub]; exact ih ρ
  | oneR => simp only [Multiset.map_zero, Multiset.prod_zero, interpWith_one]; exact Set.Subset.rfl
  | topR => simp only [interpWith_top]; exact Set.subset_univ _
  | @zeroL α Γ C =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_zero]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    exact (P.bot_mul_subset _).trans (P.bot_subset (P.interpWith_mem S V hV ρ C))
  | @tensorR α Γ Δ A B d₁ d₂ ih₁ ih₂ =>
    rw [Multiset.map_add, Multiset.prod_add, interpWith_tensor]
    refine P.closure_minimal ?_ (P.closure_mem _)
    have h₁ : (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ A :=
      (P.subset_closure _).trans (ih₁ ρ)
    have h₂ : (Δ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ B :=
      (P.subset_closure _).trans (ih₂ ρ)
    exact (Set.mul_subset_mul h₁ h₂).trans (P.subset_closure _)
  | @tensorL α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_tensor]
    rw [P.closure_mul_eq, mul_assoc]; simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ
  | @lolliR α Γ A B d ih =>
    rw [interpWith_lolli]
    refine P.closure_minimal ?_ (P.setLolli_mem _ (P.interpWith_mem S V hV ρ B))
    rw [← mul_subset_iff_subset_setLolli]
    have h' := (P.subset_closure _).trans (ih ρ)
    simpa only [Multiset.map_cons, Multiset.prod_cons] using h'
  | @lolliL α Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add,
      interpWith_lolli]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h₁ : (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ A :=
      (P.subset_closure _).trans (ih₁ ρ)
    have h₂ : P.interpWith S V ρ B * (Δ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ C := by
      have h₂' := (P.subset_closure _).trans (ih₂ ρ)
      simpa only [Multiset.map_cons, Multiset.prod_cons] using h₂'
    have hmp : setLolli (P.interpWith S V ρ A) (P.interpWith S V ρ B) *
        (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ B :=
      (Set.mul_subset_mul Set.Subset.rfl h₁).trans (setLolli_mul_subset _ _)
    rw [← mul_assoc]; exact (Set.mul_subset_mul hmp Set.Subset.rfl).trans h₂
  | @awithR α Γ A B d₁ d₂ ih₁ ih₂ =>
    rw [interpWith_awith]; exact Set.subset_inter (ih₁ ρ) (ih₂ ρ)
  | @awithL₁ α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_awith]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := (P.subset_closure _).trans (ih ρ)
    simp only [Multiset.map_cons, Multiset.prod_cons] at h'
    exact (Set.mul_subset_mul Set.inter_subset_left Set.Subset.rfl).trans h'
  | @awithL₂ α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_awith]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := (P.subset_closure _).trans (ih ρ)
    simp only [Multiset.map_cons, Multiset.prod_cons] at h'
    exact (Set.mul_subset_mul Set.inter_subset_right Set.Subset.rfl).trans h'
  | @oplusR₁ α Γ A B d ih =>
    rw [interpWith_oplus]; exact (ih ρ).trans (Set.subset_union_left.trans (P.subset_closure _))
  | @oplusR₂ α Γ A B d ih =>
    rw [interpWith_oplus]; exact (ih ρ).trans (Set.subset_union_right.trans (P.subset_closure _))
  | @oplusL α Γ A B C d₁ d₂ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_oplus]; rw [P.closure_mul_eq]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h₁ : P.interpWith S V ρ A * (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ C := by
      have h' := (P.subset_closure _).trans (ih₁ ρ)
      simpa only [Multiset.map_cons, Multiset.prod_cons] using h'
    have h₂ : P.interpWith S V ρ B * (Γ.map (P.interpWith S V ρ)).prod ⊆ P.interpWith S V ρ C := by
      have h' := (P.subset_closure _).trans (ih₂ ρ)
      simpa only [Multiset.map_cons, Multiset.prod_cons] using h'
    rintro z hz; rcases Set.mem_mul.mp hz with ⟨x, hx | hx, y, hy, rfl⟩
    · exact h₁ (Set.mul_mem_mul hx hy)
    · exact h₂ (Set.mul_mem_mul hx hy)
  | @allR α Γ A d ih =>
    rw [interpWith_all]; refine Set.subset_iInter fun d' ↦ ?_
    have h' := ih (Option.elim · d' ρ)
    have hmap : (Γ.map (ILLFormula.relabel some)).map (P.interpWith S V (Option.elim · d' ρ)) =
        Γ.map (P.interpWith S V ρ) := by
      simp only [Multiset.map_map]; refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp only [Function.comp_apply, P.interpWith_relabel]; rfl
    rwa [hmap] at h'
  | @allL α Γ A t C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_all]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := (P.subset_closure _).trans (ih ρ)
    simp only [Multiset.map_cons, Multiset.prod_cons, P.interpWith_inst] at h'
    exact (Set.mul_subset_mul (Set.iInter_subset _ (t.realize ρ)) Set.Subset.rfl).trans h'
  | @exR α Γ A t d ih =>
    rw [interpWith_ex]; refine (ih ρ).trans ?_; rw [P.interpWith_inst]
    refine Set.Subset.trans ?_ (P.subset_closure _)
    exact Set.subset_iUnion (fun d ↦ P.interpWith S V (Option.elim · d ρ) A) (t.realize ρ)
  | @exL α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_ex]; rw [P.closure_mul_eq]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    rintro z hz; rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Set.mem_iUnion.mp hx with ⟨d', hd'⟩
    have h' := (P.subset_closure _).trans (ih (Option.elim · d' ρ))
    have hmap : (Γ.map (ILLFormula.relabel some)).map (P.interpWith S V (Option.elim · d' ρ)) =
        Γ.map (P.interpWith S V ρ) := by
      simp only [Multiset.map_map]; refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp only [Function.comp_apply, P.interpWith_relabel]; rfl
    simp only [Multiset.map_cons, Multiset.prod_cons, hmap, P.interpWith_relabel] at h'
    exact h' (Set.mul_mem_mul hd' hy)
  | @con α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := (P.subset_closure _).trans (ih ρ)
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang] at h'
    have hcon : P.bang (P.interpWith S V ρ A) * (Γ.map (P.interpWith S V ρ)).prod ⊆
        P.closure ((P.bang (P.interpWith S V ρ A) * P.bang (P.interpWith S V ρ A)) *
          (Γ.map (P.interpWith S V ρ)).prod) :=
      (Set.mul_subset_mul (P.bang_subset_mul_self _) Set.Subset.rfl).trans
        (P.closure_mul_subset _ _)
    refine hcon.trans (P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C))
    simpa only [mul_assoc] using h'
  | @wkn α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := ih ρ
    have hwkn : P.bang (P.interpWith S V ρ A) * (Γ.map (P.interpWith S V ρ)).prod ⊆
        P.closure ({1} * (Γ.map (P.interpWith S V ρ)).prod) :=
      (Set.mul_subset_mul (P.bang_subset_one _) Set.Subset.rfl).trans (P.closure_mul_subset _ _)
    refine hwkn.trans ?_
    have h1 : {1} * (Γ.map (P.interpWith S V ρ)).prod = (Γ.map (P.interpWith S V ρ)).prod := by
      change (1 : Set M) * _ = _; rw [one_mul]
    rw [h1]; exact h'
  | @bangR α Γ A d ih =>
    have hmap : (Γ.map ILLFormula.bang).map (P.interpWith S V ρ) =
        Γ.map (fun B ↦ P.bang (P.interpWith S V ρ B)) := by
      simp only [Multiset.map_map]; exact Multiset.map_congr rfl fun B _ ↦ rfl
    rw [hmap, interpWith_bang]
    have h' := ih ρ; rw [hmap] at h'
    exact P.closure_mul_bang_subset_bang Γ (P.interpWith S V ρ) h'
  | @bangL α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    refine P.closure_minimal ?_ (P.interpWith_mem S V hV ρ C)
    have h' := (P.subset_closure _).trans (ih ρ)
    simp only [Multiset.map_cons, Multiset.prod_cons] at h'
    exact (Set.mul_subset_mul (P.bang_subset (P.interpWith_mem S V hV ρ A)) Set.Subset.rfl).trans
      h'

/-- Soundness of `ILLDeriv` in `PhaseExpSpace` `P` over an `L`-structure `S`. -/
theorem sound {L : FirstOrder.Language.{u, v}} {D : Type*} [S : L.Structure D]
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → P.interp S ρ A ⊆ P.interp S ρ B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L Ax Γ C) (ρ : α → D) :
    P.closure ((Γ.map (P.interp S ρ)).prod) ⊆ P.interp S ρ C := by
  refine P.soundWith S _ ?_ hAx h ρ
  intro l R v
  classical
  split_ifs
  · exact P.closure_mem _
  · exact P.bot_mem

/-- Soundness corollary for theorems (`∅ ⊢_Ax C`): `1 ∈ P.interp S ρ C`. -/
theorem sound_proves {L : FirstOrder.Language.{u, v}} {D : Type*} [S : L.Structure D]
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → P.interp S ρ A ⊆ P.interp S ρ B)
    {α : Type w} {C : ILLFormula L α}
    (h : ILLProves L Ax C) (ρ : α → D) :
    (1 : M) ∈ P.interp S ρ C := by
  have hsound := P.sound hAx h ρ
  simp only [Multiset.map_zero, Multiset.prod_zero] at hsound
  exact hsound (P.subset_closure _ (Set.mem_one.mpr rfl))

end Soundness

end Semantics

section Examples

/-- The discrete phase-exponential space on `M`, with `bot = ∅` and trivial exponential submonoid
`expMonoid = ⊥`. -/
def discrete (M : Type*) [CommMonoid M] : PhaseExpSpace M where
  toIntuitionisticPhaseSpace := IntuitionisticPhaseSpace.discrete M
  bot := ∅; bot_mem' := Set.mem_univ _; bot_subset' _ _ := Set.empty_subset _
  mul_bot_subset' X := by simp
  expMonoid := ⊥
  exp_subset_one' x hx := by
    rw [IntuitionisticPhaseSpace.closure_discrete]; simpa [Submonoid.mem_bot] using hx
  exp_idempotent' k hk := by
    rw [IntuitionisticPhaseSpace.closure_discrete]
    have hk1 : k = 1 := Submonoid.mem_bot.mp hk; subst hk1; simp

/-- The indiscrete phase-exponential space on `M`, with `bot = Set.univ` and `expMonoid = ⊤`. -/
def indiscrete (M : Type*) [CommMonoid M] : PhaseExpSpace M where
  toIntuitionisticPhaseSpace := IntuitionisticPhaseSpace.indiscrete M
  bot := Set.univ; bot_mem' := Set.mem_singleton _
  bot_subset' Z hZ := by rw [Set.mem_singleton_iff.mp hZ]
  mul_bot_subset' _ := Set.subset_univ _; expMonoid := ⊤
  exp_subset_one' := by rw [IntuitionisticPhaseSpace.closure_indiscrete]; exact Set.subset_univ _
  exp_idempotent' _ _ := by rw [IntuitionisticPhaseSpace.closure_indiscrete]; trivial

/-- The upward-closed phase-exponential space on `Multiplicative ℕ`, with `bot = ∅` and
`expMonoid = ⊥`. -/
def upwardNat : PhaseExpSpace (Multiplicative ℕ) where
  toIntuitionisticPhaseSpace := IntuitionisticPhaseSpace.upwardNat
  bot := ∅; bot_mem' _ ha _ _ := False.elim ha; bot_subset' _ _ := Set.empty_subset _
  mul_bot_subset' X := by simp
  expMonoid := ⊥
  exp_subset_one' x hx := by
    have hx1 : x = 1 := Submonoid.mem_bot.mp hx; subst hx1
    exact IntuitionisticPhaseSpace.subset_closure _ _ rfl
  exp_idempotent' k hk := by
    have hk1 : k = 1 := Submonoid.mem_bot.mp hk; subst hk1
    exact IntuitionisticPhaseSpace.subset_closure _ _ (by simp)

/-- Benchmark witness: `upwardNat` is a non-trivial `PhaseExpSpace` in which `bot ≠ closure {1}`,
`expMonoid = {1}`, and the underlying phase space is not indiscrete. -/
theorem exists_nontrivial_phaseExpSpace :
    ∃ (M : Type) (_ : CommMonoid M) (P : PhaseExpSpace M),
      P.bot ≠ P.closure {1} ∧ (P.expMonoid : Set M) = {1} ∧
        P.toIntuitionisticPhaseSpace ≠ IntuitionisticPhaseSpace.indiscrete M := by
  refine ⟨Multiplicative ℕ, inferInstance, upwardNat, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : Multiplicative ℕ) ∈ upwardNat.bot := by
      rw [h]; exact upwardNat.subset_closure {1} rfl
    exact h1
  · ext x; simp [upwardNat]
  · exact IntuitionisticPhaseSpace.upwardNat_ne_discrete_and_ne_indiscrete.2

end Examples

end PhaseExpSpace

/-! ### Complete residuated exponential algebras and soundness -/

/-- A complete residuated exponential algebra is a complete lattice carrying a residuated
commutative monoid structure together with an interior exponential operator `bang` whose image
forms a submonoid of idempotent sub-unit elements. -/
class ResiduatedExpAlgebra (R : Type*) extends CompleteLattice R, CommMonoid R, HImp R where
  /-- Residuation adjunction `x * y ≤ z ↔ y ≤ x ⇨ z`. -/
  mul_le_iff_le_himp {x y z : R} : x * y ≤ z ↔ y ≤ x ⇨ z
  /-- The exponential interior operator `!`. -/
  bang : R → R
  /-- Dereliction: `!x ≤ x`. -/
  bang_le (x : R) : bang x ≤ x
  /-- Monotonicity of `!`. -/
  bang_mono {x y : R} : x ≤ y → bang x ≤ bang y
  /-- Idempotence of `!`: `!!x = !x`. -/
  bang_bang (x : R) : bang (bang x) = bang x
  /-- `!1 = 1`. -/
  bang_one : bang 1 = 1
  /-- Multiplicative closure of the image of `!`: `!x * !y = !(!x * !y)`. -/
  bang_mul_bang (x y : R) : bang x * bang y = bang (bang x * bang y)
  /-- Contraction: `!x ≤ !x * !x`. -/
  bang_le_mul_self (x : R) : bang x ≤ bang x * bang x
  /-- Weakening: `!x ≤ 1`. -/
  bang_le_one (x : R) : bang x ≤ 1

namespace ResiduatedExpAlgebra

section Algebra

variable {R : Type*} [ResiduatedExpAlgebra R]

/-- Left residuation adjunction `x * y ≤ z ↔ x ≤ y ⇨ z`. -/
theorem mul_le_iff_le_himp_left {x y z : R} : x * y ≤ z ↔ x ≤ y ⇨ z := by
  rw [mul_comm, mul_le_iff_le_himp]

/-- Multiplication is monotone in both arguments. -/
theorem mul_mono {x₁ x₂ y₁ y₂ : R} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ * y₁ ≤ x₂ * y₂ :=
  (mul_le_iff_le_himp.mpr (hy.trans (mul_le_iff_le_himp.mp le_rfl))).trans
    (mul_le_iff_le_himp_left.mpr (hx.trans (mul_le_iff_le_himp_left.mp le_rfl)))

/-- Modus ponens: `x * (x ⇨ y) ≤ y`. -/
theorem mul_himp_le (x y : R) : x * (x ⇨ y) ≤ y := mul_le_iff_le_himp.mpr le_rfl

/-- Commuted modus ponens: `(x ⇨ y) * x ≤ y`. -/
theorem himp_mul_le (x y : R) : (x ⇨ y) * x ≤ y := by rw [mul_comm]; exact mul_himp_le x y

/-- Multiplication by `⊥` on the right collapses to `⊥`. -/
@[simp] theorem mul_bot (x : R) : x * ⊥ = ⊥ := le_bot_iff.mp (mul_le_iff_le_himp.mpr bot_le)

/-- Multiplication by `⊥` on the left collapses to `⊥`. -/
@[simp] theorem bot_mul (x : R) : ⊥ * x = ⊥ := by rw [mul_comm, mul_bot]

/-- A product of `bang`-elements is fixed by `bang`. -/
theorem bang_prod_bang_eq {ι : Type*} (Γ : Multiset ι) (f : ι → R) :
    bang ((Γ.map (fun i ↦ bang (f i))).prod) = (Γ.map (fun i ↦ bang (f i))).prod := by
  induction Γ using Multiset.induction_on with
  | empty => simp [bang_one]
  | cons a Γ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]; nth_rw 1 [← ih]; rw [← bang_mul_bang, ih]

end Algebra

section Semantics

variable {R : Type*} [ResiduatedExpAlgebra R]

/-- Interprets an `ILLFormula L α` in `ResiduatedExpAlgebra R` over an `L`-structure `D`, a
relation valuation `V`, and a variable assignment `ρ : α → D`. -/
def interpWith {L : FirstOrder.Language.{u, v}} {D : Type*} (_S : L.Structure D)
    (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → R) {α : Type w} (ρ : α → D) :
    ILLFormula L α → R
  | .atom rel ts => V rel (fun i ↦ (ts i).realize ρ)
  | .zero => ⊥
  | .one => 1
  | .top => ⊤
  | .tensor φ ψ => interpWith _S V ρ φ * interpWith _S V ρ ψ
  | .awith φ ψ => interpWith _S V ρ φ ⊓ interpWith _S V ρ ψ
  | .oplus φ ψ => interpWith _S V ρ φ ⊔ interpWith _S V ρ ψ
  | .lolli φ ψ => interpWith _S V ρ φ ⇨ interpWith _S V ρ ψ
  | .bang φ => bang (interpWith _S V ρ φ)
  | .all φ => ⨅ d : D, interpWith _S V (Option.elim · d ρ) φ
  | .ex φ => ⨆ d : D, interpWith _S V (Option.elim · d ρ) φ

/-- Interprets an `ILLFormula L α` in `ResiduatedExpAlgebra R` using the crisp `{1, ⊥}` relation
interpretation of `S : L.Structure D`. -/
noncomputable def interp {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D)
    {α : Type w} (ρ : α → D) (φ : ILLFormula L α) : R :=
  interpWith (R := R) S
    (fun {l} rel v ↦ by classical exact if S.RelMap rel v then 1 else ⊥)
    ρ φ

section InterpLemmas

variable {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D)
variable (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → R)

@[simp] theorem interpWith_atom {α : Type w} (ρ : α → D) {l : ℕ} (rel : L.Relations l)
    (ts : Fin l → L.Term α) :
    interpWith (R := R) S V ρ (.atom rel ts) = V rel (fun i ↦ (ts i).realize ρ) := rfl

@[simp] theorem interpWith_zero {α : Type w} (ρ : α → D) :
    interpWith (R := R) S V ρ .zero = ⊥ := rfl

@[simp] theorem interpWith_one {α : Type w} (ρ : α → D) :
    interpWith (R := R) S V ρ .one = 1 := rfl

@[simp] theorem interpWith_top {α : Type w} (ρ : α → D) :
    interpWith (R := R) S V ρ .top = ⊤ := rfl

@[simp] theorem interpWith_tensor {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    interpWith (R := R) S V ρ (.tensor φ ψ) = interpWith S V ρ φ * interpWith S V ρ ψ := rfl

@[simp] theorem interpWith_awith {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    interpWith (R := R) S V ρ (.awith φ ψ) = interpWith S V ρ φ ⊓ interpWith S V ρ ψ := rfl

@[simp] theorem interpWith_oplus {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    interpWith (R := R) S V ρ (.oplus φ ψ) = interpWith S V ρ φ ⊔ interpWith S V ρ ψ := rfl

@[simp] theorem interpWith_lolli {α : Type w} (ρ : α → D) (φ ψ : ILLFormula L α) :
    interpWith (R := R) S V ρ (.lolli φ ψ) = interpWith S V ρ φ ⇨ interpWith S V ρ ψ := rfl

@[simp] theorem interpWith_bang {α : Type w} (ρ : α → D) (φ : ILLFormula L α) :
    interpWith (R := R) S V ρ (.bang φ) = bang (interpWith S V ρ φ) := rfl

@[simp] theorem interpWith_all {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) :
    interpWith (R := R) S V ρ (.all φ) = ⨅ d : D, interpWith S V (Option.elim · d ρ) φ := rfl

@[simp] theorem interpWith_ex {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) :
    interpWith (R := R) S V ρ (.ex φ) = ⨆ d : D, interpWith S V (Option.elim · d ρ) φ := rfl

private lemma optionElim_comp_map_alg {α β : Type w} (d : D) (ρ : β → D) (f : α → β) :
    (Option.elim · d ρ) ∘ Option.map f = (Option.elim · d (ρ ∘ f)) := by
  funext x; cases x <;> rfl

/-- Relabelling invariance of `ResiduatedExpAlgebra.interpWith`. -/
theorem interpWith_relabel {α β : Type w} (f : α → β) (ρ : β → D) (φ : ILLFormula L α) :
    interpWith (R := R) S V ρ (φ.relabel f) = interpWith S V (ρ ∘ f) φ := by
  induction φ generalizing β with
  | atom rel ts => simp [interpWith_atom, Term.realize_relabel, Function.comp_def]
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.relabel_all, interpWith_all]
    refine iInf_congr fun d ↦ ?_; rw [ih (Option.map f), optionElim_comp_map_alg]
  | ex _ ih =>
    simp only [ILLFormula.relabel_ex, interpWith_ex]
    refine iSup_congr fun d ↦ ?_; rw [ih (Option.map f), optionElim_comp_map_alg]

/-- Relabelling invariance of `ResiduatedExpAlgebra.interp`. -/
@[simp]
theorem interp_relabel {α β : Type w} (f : α → β) (ρ : β → D) (φ : ILLFormula L α) :
    interp (R := R) S ρ (φ.relabel f) = interp S (ρ ∘ f) φ :=
  interpWith_relabel S _ f ρ φ

/-- Simultaneous substitution lemma for `ResiduatedExpAlgebra.interpWith`. -/
theorem interpWith_subst {α β : Type w} (σ : α → L.Term β) (ρ : β → D) (φ : ILLFormula L α) :
    interpWith (R := R) S V ρ (φ.subst σ) = interpWith S V (fun a ↦ (σ a).realize ρ) φ := by
  induction φ generalizing β with
  | atom rel ts => simp [interpWith_atom, Term.realize_subst]
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.subst_all, interpWith_all]
    refine iInf_congr fun d ↦ ?_; rw [ih (ILLFormula.liftSubst σ)]
    congr 1; funext x; cases x with
    | none => rfl
    | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl
  | ex _ ih =>
    simp only [ILLFormula.subst_ex, interpWith_ex]
    refine iSup_congr fun d ↦ ?_; rw [ih (ILLFormula.liftSubst σ)]
    congr 1; funext x; cases x with
    | none => rfl
    | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl

/-- Simultaneous substitution lemma for `ResiduatedExpAlgebra.interp`. -/
@[simp]
theorem interp_subst {α β : Type w} (σ : α → L.Term β) (ρ : β → D) (φ : ILLFormula L α) :
    interp (R := R) S ρ (φ.subst σ) = interp S (fun a ↦ (σ a).realize ρ) φ :=
  interpWith_subst S _ σ ρ φ

/-- Single-variable instantiation lemma for `ResiduatedExpAlgebra.interpWith`. -/
theorem interpWith_inst {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) (t : L.Term α) :
    interpWith (R := R) S V ρ (φ.inst t) =
      interpWith S V (Option.elim · (t.realize ρ) ρ) φ := by
  rw [ILLFormula.inst_def, interpWith_subst]; congr 1; funext x; cases x <;> rfl

/-- Single-variable instantiation lemma for `ResiduatedExpAlgebra.interp`. -/
@[simp]
theorem interp_inst {α : Type w} (ρ : α → D) (φ : ILLFormula L (Option α)) (t : L.Term α) :
    interp (R := R) S ρ (φ.inst t) = interp S (Option.elim · (t.realize ρ) ρ) φ :=
  interpWith_inst S _ ρ φ t

end InterpLemmas

/-- Soundness of `ILLDeriv` in a `ResiduatedExpAlgebra` with respect to an arbitrary relation
valuation `V`. -/
theorem soundWith {L : FirstOrder.Language.{u, v}} {D : Type*} (S : L.Structure D)
    (V : ∀ {l : ℕ}, L.Relations l → (Fin l → D) → R)
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → interpWith (R := R) S V ρ A ≤ interpWith S V ρ B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L Ax Γ C) (ρ : α → D) :
    (Γ.map (interpWith (R := R) S V ρ)).prod ≤ interpWith S V ρ C := by
  induction h with
  | id A => simp only [Multiset.map_singleton, Multiset.prod_singleton, le_rfl]
  | @cut α Γ Δ A C d₁ d₂ ih₁ ih₂ =>
    rw [Multiset.map_add, Multiset.prod_add]
    have h₂ := ih₂ ρ; simp only [Multiset.map_cons, Multiset.prod_cons] at h₂
    exact (mul_mono (ih₁ ρ) le_rfl).trans h₂
  | ax ha => simp only [Multiset.map_singleton, Multiset.prod_singleton]; exact hAx ρ ha
  | oneL _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_one, one_mul]; exact ih ρ
  | oneR => simp only [Multiset.map_zero, Multiset.prod_zero, interpWith_one, le_rfl]
  | topR => simp only [interpWith_top, le_top]
  | zeroL => simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_zero, bot_mul, bot_le]
  | @tensorR α Γ Δ A B d₁ d₂ ih₁ ih₂ =>
    rw [Multiset.map_add, Multiset.prod_add, interpWith_tensor]
    exact mul_mono (ih₁ ρ) (ih₂ ρ)
  | @tensorL α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_tensor, mul_assoc]
    simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ
  | @lolliR α Γ A B d ih =>
    rw [interpWith_lolli, ← mul_le_iff_le_himp]
    simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ
  | @lolliL α Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.prod_cons, Multiset.prod_add,
      interpWith_lolli]
    have h₂ := ih₂ ρ; simp only [Multiset.map_cons, Multiset.prod_cons] at h₂
    have hmp : (interpWith (R := R) S V ρ A ⇨ interpWith S V ρ B) *
        (Γ.map (interpWith S V ρ)).prod ≤ interpWith S V ρ B :=
      (mul_mono le_rfl (ih₁ ρ)).trans (himp_mul_le _ _)
    rw [← mul_assoc]
    exact (mul_mono hmp le_rfl).trans h₂
  | @awithR α Γ A B d₁ d₂ ih₁ ih₂ => exact le_inf (ih₁ ρ) (ih₂ ρ)
  | @awithL₁ α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_awith]
    exact (mul_mono inf_le_left le_rfl).trans
      (by simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ)
  | @awithL₂ α Γ A B C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_awith]
    exact (mul_mono inf_le_right le_rfl).trans
      (by simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ)
  | @oplusR₁ α Γ A B d ih => exact (ih ρ).trans le_sup_left
  | @oplusR₂ α Γ A B d ih => exact (ih ρ).trans le_sup_right
  | @oplusL α Γ A B C d₁ d₂ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_oplus]
    have h₁ : interpWith (R := R) S V ρ A * (Γ.map (interpWith S V ρ)).prod ≤
        interpWith S V ρ C := by simpa only [Multiset.map_cons, Multiset.prod_cons] using ih₁ ρ
    have h₂ : interpWith (R := R) S V ρ B * (Γ.map (interpWith S V ρ)).prod ≤
        interpWith S V ρ C := by simpa only [Multiset.map_cons, Multiset.prod_cons] using ih₂ ρ
    rw [mul_le_iff_le_himp_left] at h₁ h₂ ⊢
    exact sup_le h₁ h₂
  | @allR α Γ A d ih =>
    rw [interpWith_all]; refine le_iInf fun d' ↦ ?_
    have h' := ih (Option.elim · d' ρ)
    have hmap :
        (Γ.map (ILLFormula.relabel some)).map (interpWith (R := R) S V (Option.elim · d' ρ)) =
          Γ.map (interpWith S V ρ) := by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp only [Function.comp_apply, interpWith_relabel]; rfl
    rwa [hmap] at h'
  | @allL α Γ A t C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_all]
    have h' := ih ρ; simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_inst] at h'
    refine (mul_mono ?_ le_rfl).trans h'
    exact iInf_le (fun d ↦ interpWith S V (Option.elim · d ρ) A) (t.realize ρ)
  | @exR α Γ A t d ih =>
    rw [interpWith_ex]; refine (ih ρ).trans ?_; rw [interpWith_inst]
    exact le_iSup (fun d ↦ interpWith S V (Option.elim · d ρ) A) (t.realize ρ)
  | @exL α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_ex]
    rw [mul_le_iff_le_himp_left]; refine iSup_le fun d' ↦ ?_; rw [← mul_le_iff_le_himp_left]
    have h' := ih (Option.elim · d' ρ)
    have hmap :
        (Γ.map (ILLFormula.relabel some)).map (interpWith (R := R) S V (Option.elim · d' ρ)) =
          Γ.map (interpWith S V ρ) := by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp only [Function.comp_apply, interpWith_relabel]; rfl
    simp only [Multiset.map_cons, Multiset.prod_cons, hmap, interpWith_relabel] at h'
    exact h'
  | @con α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    have h' := ih ρ; simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang] at h'
    rw [← mul_assoc] at h'; exact (mul_mono (bang_le_mul_self _) le_rfl).trans h'
  | @wkn α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    exact (mul_mono (bang_le_one _) le_rfl).trans (by simpa only [one_mul] using ih ρ)
  | @bangR α Γ A d ih =>
    have hmap : (Γ.map ILLFormula.bang).map (interpWith (R := R) S V ρ) =
        Γ.map (fun B ↦ bang (interpWith S V ρ B)) := by
      simp only [Multiset.map_map]; exact Multiset.map_congr rfl fun B _ ↦ rfl
    rw [hmap, interpWith_bang]
    have h' := ih ρ; rw [hmap] at h'
    rw [← bang_prod_bang_eq Γ (fun B ↦ interpWith S V ρ B)]; exact bang_mono h'
  | @bangL α Γ A C d ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, interpWith_bang]
    exact (mul_mono (bang_le _) le_rfl).trans
      (by simpa only [Multiset.map_cons, Multiset.prod_cons] using ih ρ)

/-- Soundness of `ILLDeriv` in `ResiduatedExpAlgebra R` over an `L`-structure `S`. -/
theorem sound {L : FirstOrder.Language.{u, v}} {D : Type*} [S : L.Structure D]
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → interp (R := R) S ρ A ≤ interp S ρ B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L Ax Γ C) (ρ : α → D) :
    (Γ.map (interp (R := R) S ρ)).prod ≤ interp S ρ C :=
  soundWith S _ hAx h ρ

/-- Soundness corollary for theorems (`∅ ⊢_Ax C`): `1 ≤ interp S ρ C`. -/
theorem sound_proves {L : FirstOrder.Language.{u, v}} {D : Type*} [S : L.Structure D]
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (ρ : α → D),
      Ax A B → interp (R := R) S ρ A ≤ interp S ρ B)
    {α : Type w} {C : ILLFormula L α}
    (h : ILLProves L Ax C) (ρ : α → D) :
    (1 : R) ≤ interp S ρ C := by
  have hsound := sound (R := R) hAx h ρ
  simpa only [Multiset.map_zero, Multiset.prod_zero] using hsound

end Semantics

section Heyting

/-- Every complete Heyting algebra (`CompleteLattice H`, `HImp H`, and `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`)
carries a `ResiduatedExpAlgebra` structure with `mul := (· ⊓ ·)`, `one := ⊤`, and `bang := id`. -/
@[instance_reducible]
def ofHeytingAlgebra (H : Type*) [CompleteLattice H] [HImp H]
    (hle : ∀ a b c : H, a ≤ b ⇨ c ↔ a ⊓ b ≤ c) :
    ResiduatedExpAlgebra H where
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one := ⊤
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  mul_le_iff_le_himp := by
    intro x y z
    change x ⊓ y ≤ z ↔ y ≤ x ⇨ z
    rw [inf_comm, ← hle y x z]
  bang := id
  bang_le _ := le_rfl
  bang_mono h := h
  bang_bang _ := rfl
  bang_one := rfl
  bang_mul_bang _ _ := rfl
  bang_le_mul_self _ := le_inf le_rfl le_rfl
  bang_le_one _ := le_top

/-- Convenience constructor from a `CompleteBooleanAlgebra` (which carries both `CompleteLattice`
and `HeytingAlgebra` without instance diamonds). -/
@[instance_reducible]
def ofCompleteBooleanAlgebra (H : Type*) [CompleteBooleanAlgebra H] :
    ResiduatedExpAlgebra H :=
  ofHeytingAlgebra H (fun _ _ _ ↦ le_himp_iff)

/-- Benchmark witness: `Prop` equipped with `ofCompleteBooleanAlgebra Prop` is a non-trivial
complete residuated exponential algebra (`⊥ ≠ 1`). -/
theorem exists_nontrivial_residuatedExpAlgebra :
    ∃ (R : Type) (_ : ResiduatedExpAlgebra R), (⊥ : R) ≠ (1 : R) := by
  let inst : ResiduatedExpAlgebra Prop := ofCompleteBooleanAlgebra Prop
  refine ⟨Prop, inst, ?_⟩
  intro h
  have h1 : (1 : Prop) := True.intro
  have hf : (⊥ : Prop) := by rw [h]; exact h1
  exact hf

end Heyting

end ResiduatedExpAlgebra

/-! ### Promotion axiom and first-order Kripke models for `ILL + PRO` -/

/-- The promotion axiom schema `PRO`: `A ⊢ !A` for every formula `A`. -/
def ProAx (L : FirstOrder.Language.{u, v}) {α : Type w} (A B : ILLFormula L α) : Prop :=
  B = A.bang

/-- Definitional expansion of `ProAx`. -/
theorem proAx_def (L : FirstOrder.Language.{u, v}) {α : Type w} (A B : ILLFormula L α) :
    ProAx L A B = (B = A.bang) := rfl

/-- Characterization of `ProAx`. -/
@[simp, grind =]
theorem proAx_iff {L : FirstOrder.Language.{u, v}} {α : Type w} {A B : ILLFormula L α} :
    ProAx L A B ↔ B = A.bang := Iff.rfl

/-- `ProAx L` is closed under arbitrary variable relabelling. -/
theorem isRelabelClosed_proAx (L : FirstOrder.Language.{u, v}) :
    IsRelabelClosed.{u, v, w} (ProAx L) := by
  intro α β f A B h
  rw [proAx_iff] at h ⊢
  subst h
  rfl

/-- `ResiduatedExpAlgebra.ofHeytingAlgebra` validates every instance of `ProAx L`. -/
theorem ResiduatedExpAlgebra.ofHeytingAlgebra_models_proAx (H : Type*)
    [CompleteLattice H] [HImp H] (hle : ∀ a b c : H, a ≤ b ⇨ c ↔ a ⊓ b ≤ c)
    {L : FirstOrder.Language.{u, v}} {D : Type*} [S : L.Structure D]
    {α : Type w} {A B : ILLFormula L α} (ρ : α → D) (h : ProAx L A B) :
    @ResiduatedExpAlgebra.interp H (ResiduatedExpAlgebra.ofHeytingAlgebra H hle) L D S α ρ A ≤
      @ResiduatedExpAlgebra.interp H (ResiduatedExpAlgebra.ofHeytingAlgebra H hle) L D S α ρ B := by
  rw [proAx_iff] at h
  cases h
  exact le_rfl

/-- A first-order Kripke model over a language `L`, a preorder of worlds `W`, and a nonempty
domain `D` carrying an `L`-structure consists of a monotone relation valuation `relVal`. -/
structure KripkeStructure (L : FirstOrder.Language.{u, v}) (W : Type*) (D : Type*)
    [Preorder W] [Nonempty D] [L.Structure D] where
  /-- World-indexed valuation of relation symbols on tuples in `D`. -/
  relVal : W → ∀ {l : ℕ}, L.Relations l → Set (Fin l → D)
  /-- Persistence of `relVal` along `w ≤ w'`. -/
  relVal_mono : ∀ {w w' : W}, w ≤ w' → ∀ {l : ℕ} (R : L.Relations l) (v : Fin l → D),
    v ∈ relVal w R → v ∈ relVal w' R

namespace KripkeStructure

section Forces

variable {L : FirstOrder.Language.{u, v}} {W : Type*} {D : Type*}
variable [Preorder W] [Nonempty D] [L.Structure D]

/-- Kripke forcing `w ⊩ A[ρ]` in a `KripkeStructure`, interpreting `!A` as `A`
(modelling `ILL + PRO`). -/
def Forces (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D) : ILLFormula L α → Prop
  | .atom R ts => (fun i ↦ (ts i).realize ρ) ∈ M.relVal w R
  | .zero => False
  | .one => True
  | .top => True
  | .tensor φ ψ => M.Forces w ρ φ ∧ M.Forces w ρ ψ
  | .awith φ ψ => M.Forces w ρ φ ∧ M.Forces w ρ ψ
  | .oplus φ ψ => M.Forces w ρ φ ∨ M.Forces w ρ ψ
  | .lolli φ ψ => ∀ w', w ≤ w' → M.Forces w' ρ φ → M.Forces w' ρ ψ
  | .bang φ => M.Forces w ρ φ
  | .all φ => ∀ d : D, M.Forces w (Option.elim · d ρ) φ
  | .ex φ => ∃ d : D, M.Forces w (Option.elim · d ρ) φ

@[simp] theorem forces_atom (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D) {l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term α) :
    M.Forces w ρ (.atom R ts) ↔ (fun i ↦ (ts i).realize ρ) ∈ M.relVal w R := Iff.rfl

@[simp] theorem forces_zero (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D) :
    M.Forces w ρ .zero ↔ False := Iff.rfl

@[simp] theorem forces_one (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D) :
    M.Forces w ρ .one ↔ True := Iff.rfl

@[simp] theorem forces_top (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D) :
    M.Forces w ρ .top ↔ True := Iff.rfl

@[simp] theorem forces_tensor (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ ψ : ILLFormula L α) :
    M.Forces w ρ (.tensor φ ψ) ↔ M.Forces w ρ φ ∧ M.Forces w ρ ψ := Iff.rfl

@[simp] theorem forces_awith (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ ψ : ILLFormula L α) :
    M.Forces w ρ (.awith φ ψ) ↔ M.Forces w ρ φ ∧ M.Forces w ρ ψ := Iff.rfl

@[simp] theorem forces_oplus (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ ψ : ILLFormula L α) :
    M.Forces w ρ (.oplus φ ψ) ↔ M.Forces w ρ φ ∨ M.Forces w ρ ψ := Iff.rfl

@[simp] theorem forces_lolli (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ ψ : ILLFormula L α) :
    M.Forces w ρ (.lolli φ ψ) ↔ ∀ w', w ≤ w' → M.Forces w' ρ φ → M.Forces w' ρ ψ := Iff.rfl

@[simp] theorem forces_bang (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ : ILLFormula L α) : M.Forces w ρ (.bang φ) ↔ M.Forces w ρ φ := Iff.rfl

@[simp] theorem forces_all (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ : ILLFormula L (Option α)) :
    M.Forces w ρ (.all φ) ↔ ∀ d : D, M.Forces w (Option.elim · d ρ) φ := Iff.rfl

@[simp] theorem forces_ex (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ : ILLFormula L (Option α)) :
    M.Forces w ρ (.ex φ) ↔ ∃ d : D, M.Forces w (Option.elim · d ρ) φ := Iff.rfl

/-- Persistence of Kripke forcing along `w ≤ w'`. -/
theorem Forces.mono (M : KripkeStructure L W D) {w w' : W} (hww' : w ≤ w') {α : Type w} (ρ : α → D)
    {φ : ILLFormula L α} (h : M.Forces w ρ φ) : M.Forces w' ρ φ := by
  induction φ generalizing w w' with
  | atom R ts =>
    change _ ∈ M.relVal w R at h; change _ ∈ M.relVal w' R; exact M.relVal_mono hww' R _ h
  | zero => exact h
  | one | top => exact trivial
  | tensor _ _ ih₁ ih₂ => exact ⟨ih₁ hww' ρ h.1, ih₂ hww' ρ h.2⟩
  | awith _ _ ih₁ ih₂ => exact ⟨ih₁ hww' ρ h.1, ih₂ hww' ρ h.2⟩
  | oplus _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ hww' ρ h₁)) (fun h₂ ↦ Or.inr (ih₂ hww' ρ h₂))
  | lolli φ ψ _ _ =>
    change ∀ w'', w' ≤ w'' → M.Forces w'' ρ φ → M.Forces w'' ρ ψ
    intro w'' hw'w'' hφ; exact h w'' (le_trans hww' hw'w'') hφ
  | bang _ ih => exact ih hww' ρ h
  | all _ ih => exact fun d ↦ ih hww' (Option.elim · d ρ) (h d)
  | ex _ ih => exact ⟨h.choose, ih hww' (Option.elim · h.choose ρ) h.choose_spec⟩

omit [Nonempty D] in
private lemma optionElim_comp_map_kripke {α β : Type w} (d : D) (ρ : β → D) (f : α → β) :
    (Option.elim · d ρ) ∘ Option.map f = (Option.elim · d (ρ ∘ f)) := by
  funext x; cases x <;> rfl

/-- Relabelling invariance of `KripkeStructure.Forces`. -/
@[simp]
theorem forces_relabel (M : KripkeStructure L W D) (w : W) {α β : Type w} (f : α → β) (ρ : β → D)
    (φ : ILLFormula L α) :
    M.Forces w ρ (φ.relabel f) ↔ M.Forces w (ρ ∘ f) φ := by
  induction φ generalizing w β with
  | atom R ts => simp [forces_atom, Term.realize_relabel]
  | zero => simp [forces_zero]
  | one => simp [forces_one]
  | top => simp [forces_top]
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ =>
    simp only [ILLFormula.relabel_lolli, forces_lolli]
    exact ⟨fun h w' hw' hφ ↦ (ih₂ w' f ρ).mp (h w' hw' ((ih₁ w' f ρ).mpr hφ)),
      fun h w' hw' hφ ↦ (ih₂ w' f ρ).mpr (h w' hw' ((ih₁ w' f ρ).mp hφ))⟩
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.relabel_all, forces_all]
    refine forall_congr' fun d ↦ ?_; rw [ih w (Option.map f), optionElim_comp_map_kripke]
  | ex _ ih =>
    simp only [ILLFormula.relabel_ex, forces_ex]
    refine exists_congr fun d ↦ ?_; rw [ih w (Option.map f), optionElim_comp_map_kripke]

/-- Simultaneous substitution lemma for `KripkeStructure.Forces`. -/
@[simp]
theorem forces_subst (M : KripkeStructure L W D) (w : W) {α β : Type w} (σ : α → L.Term β)
    (ρ : β → D) (φ : ILLFormula L α) :
    M.Forces w ρ (φ.subst σ) ↔ M.Forces w (fun a ↦ (σ a).realize ρ) φ := by
  induction φ generalizing w β with
  | atom R ts => simp [forces_atom, Term.realize_subst]
  | zero => simp [forces_zero]
  | one => simp [forces_one]
  | top => simp [forces_top]
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ =>
    simp only [ILLFormula.subst_lolli, forces_lolli]
    exact ⟨fun h w' hw' hφ ↦ (ih₂ w' σ ρ).mp (h w' hw' ((ih₁ w' σ ρ).mpr hφ)),
      fun h w' hw' hφ ↦ (ih₂ w' σ ρ).mpr (h w' hw' ((ih₁ w' σ ρ).mp hφ))⟩
  | bang _ ih => simp [ih]
  | all _ ih =>
    simp only [ILLFormula.subst_all, forces_all]
    refine forall_congr' fun d ↦ ?_; rw [ih w (ILLFormula.liftSubst σ)]
    have hfun : (fun x ↦ (ILLFormula.liftSubst σ x).realize (Option.elim · d ρ)) =
        (Option.elim · d (fun a ↦ (σ a).realize ρ)) := by
      funext x; cases x with
      | none => rfl
      | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl
    rw [hfun]
  | ex _ ih =>
    simp only [ILLFormula.subst_ex, forces_ex]
    refine exists_congr fun d ↦ ?_; rw [ih w (ILLFormula.liftSubst σ)]
    have hfun : (fun x ↦ (ILLFormula.liftSubst σ x).realize (Option.elim · d ρ)) =
        (Option.elim · d (fun a ↦ (σ a).realize ρ)) := by
      funext x; cases x with
      | none => rfl
      | some a => simp only [ILLFormula.liftSubst_some, Term.realize_relabel]; rfl
    rw [hfun]

/-- Single-variable instantiation lemma for `KripkeStructure.Forces`. -/
@[simp]
theorem forces_inst (M : KripkeStructure L W D) (w : W) {α : Type w} (ρ : α → D)
    (φ : ILLFormula L (Option α)) (t : L.Term α) :
    M.Forces w ρ (φ.inst t) ↔ M.Forces w (Option.elim · (t.realize ρ) ρ) φ := by
  rw [ILLFormula.inst_def, forces_subst]
  have hfun : (fun x ↦ (Option.elim x t Term.var).realize ρ) =
      (Option.elim · (t.realize ρ) ρ) := by funext x; cases x <;> rfl
  rw [hfun]

end Forces

section Soundness

variable {L : FirstOrder.Language.{u, v}} {W : Type*} {D : Type*}
variable [Preorder W] [Nonempty D] [L.Structure D]

/-- Soundness of `ILLDeriv` in a `KripkeStructure` whenever all extra axioms `Ax` preserve
forcing. -/
theorem sound (M : KripkeStructure L W D)
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    (hAx : ∀ {α : Type w} {A B : ILLFormula L α} (w : W) (ρ : α → D),
      Ax A B → M.Forces w ρ A → M.Forces w ρ B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L Ax Γ C) (w : W) (ρ : α → D)
    (hΓ : ∀ A ∈ Γ, M.Forces w ρ A) :
    M.Forces w ρ C := by
  induction h generalizing w with
  | id A => exact hΓ A (Multiset.mem_singleton_self A)
  | @cut α Γ Δ A C d₁ d₂ ih₁ ih₂ =>
    have hA : M.Forces w ρ A := ih₁ w ρ fun X hX ↦ hΓ X (Multiset.mem_add.mpr (Or.inl hX))
    refine ih₂ w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΔ
    · exact hA
    · exact hΓ X (Multiset.mem_add.mpr (Or.inr hXΔ))
  | ax ha => exact hAx w ρ ha (hΓ _ (Multiset.mem_singleton_self _))
  | oneL _ ih => exact ih w ρ fun X hX ↦ hΓ X (Multiset.mem_cons_of_mem hX)
  | oneR => exact trivial
  | topR => exact trivial
  | zeroL => exact False.elim ((M.forces_zero w ρ).mp (hΓ .zero (Multiset.mem_cons_self _ _)))
  | tensorR _ _ ih₁ ih₂ =>
    exact ⟨ih₁ w ρ fun X hX ↦ hΓ X (Multiset.mem_add.mpr (Or.inl hX)),
      ih₂ w ρ fun X hX ↦ hΓ X (Multiset.mem_add.mpr (Or.inr hX))⟩
  | @tensorL α Γ A B C d ih =>
    have hAB : M.Forces w ρ (.tensor A B) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hX'
    · exact hAB.1
    · rcases Multiset.mem_cons.mp hX' with rfl | hXΓ
      · exact hAB.2
      · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | @lolliR α Γ A B d ih =>
    rw [forces_lolli]; intro w' hw' hA
    refine ih w' ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΓ
    · exact hA
    · exact Forces.mono M hw' ρ (hΓ X hXΓ)
  | @lolliL α Γ Δ A B C d₁ d₂ ih₁ ih₂ =>
    have hImp := (forces_lolli M w ρ _ _).mp (hΓ _ (Multiset.mem_cons_self _ _))
    have hA : M.Forces w ρ A := ih₁ w ρ fun X hX ↦
      hΓ X (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hX)))
    have hB : M.Forces w ρ B := hImp w le_rfl hA
    refine ih₂ w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΔ
    · exact hB
    · exact hΓ X (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hXΔ)))
  | awithR _ _ ih₁ ih₂ => exact ⟨ih₁ w ρ hΓ, ih₂ w ρ hΓ⟩
  | @awithL₁ α Γ A B C d ih =>
    have hAB : M.Forces w ρ (.awith A B) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΓ
    · exact hAB.1
    · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | @awithL₂ α Γ A B C d ih =>
    have hAB : M.Forces w ρ (.awith A B) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΓ
    · exact hAB.2
    · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | oplusR₁ _ ih => exact (forces_oplus M w ρ _ _).mpr (Or.inl (ih w ρ hΓ))
  | oplusR₂ _ ih => exact (forces_oplus M w ρ _ _).mpr (Or.inr (ih w ρ hΓ))
  | @oplusL α Γ A B C d₁ d₂ ih₁ ih₂ =>
    have hAB : M.Forces w ρ (.oplus A B) := hΓ _ (Multiset.mem_cons_self _ _)
    rcases hAB with hA | hB
    · refine ih₁ w ρ fun X hX ↦ ?_
      rcases Multiset.mem_cons.mp hX with rfl | hXΓ
      · exact hA
      · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
    · refine ih₂ w ρ fun X hX ↦ ?_
      rcases Multiset.mem_cons.mp hX with rfl | hXΓ
      · exact hB
      · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | @allR α Γ A d ih =>
    rw [forces_all]; intro d'
    refine ih w (Option.elim · d' ρ) fun X hX ↦ ?_
    rcases Multiset.mem_map.mp hX with ⟨Y, hY, rfl⟩
    exact (forces_relabel M w some (Option.elim · d' ρ) Y).mpr (hΓ Y hY)
  | @allL α Γ A t C d ih =>
    have hAll : M.Forces w ρ (.all A) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΓ
    · exact (forces_inst M w ρ A t).mpr (hAll (t.realize ρ))
    · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | @exR α Γ A t d ih =>
    have hinst := ih w ρ hΓ
    rw [forces_inst] at hinst
    exact ⟨t.realize ρ, hinst⟩
  | @exL α Γ A C d ih =>
    have hEx : M.Forces w ρ (.ex A) := hΓ _ (Multiset.mem_cons_self _ _)
    rcases hEx with ⟨d', hd'⟩
    refine (forces_relabel M w some (Option.elim · d' ρ) C).mp ?_
    refine ih w (Option.elim · d' ρ) fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXmap
    · exact hd'
    · rcases Multiset.mem_map.mp hXmap with ⟨Y, hY, rfl⟩
      exact (forces_relabel M w some (Option.elim · d' ρ) Y).mpr
        (hΓ Y (Multiset.mem_cons_of_mem hY))
  | @con α Γ A C d ih =>
    have hBang : M.Forces w ρ (.bang A) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hX'
    · exact hBang
    · rcases Multiset.mem_cons.mp hX' with rfl | hXΓ
      · exact hBang
      · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)
  | wkn _ ih => exact ih w ρ fun X hX ↦ hΓ X (Multiset.mem_cons_of_mem hX)
  | @bangR α Γ A d ih => rw [forces_bang]; exact ih w ρ hΓ
  | @bangL α Γ A C d ih =>
    have hBang : M.Forces w ρ (.bang A) := hΓ _ (Multiset.mem_cons_self _ _)
    refine ih w ρ fun X hX ↦ ?_
    rcases Multiset.mem_cons.mp hX with rfl | hXΓ
    · exact (forces_bang M w ρ _).mp hBang
    · exact hΓ X (Multiset.mem_cons_of_mem hXΓ)

/-- Soundness of `ILL + PRO` (`ILLDeriv L (ProAx L) Γ C`) in any first-order `KripkeStructure`. -/
theorem sound_pro (M : KripkeStructure L W D)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (h : ILLDeriv L (ProAx L) Γ C) (w : W) (ρ : α → D)
    (hΓ : ∀ A ∈ Γ, M.Forces w ρ A) :
    M.Forces w ρ C := by
  refine M.sound ?_ h w ρ hΓ
  intro α' A B w' ρ' hAx hA
  rw [proAx_iff] at hAx
  cases hAx
  exact (forces_bang M w' ρ' A).mpr hA

end Soundness

section Witness

/-- Benchmark witness: a non-trivial two-world Kripke model over a unary relational language
showing non-validity of `P(x) ⊕ ¬P(x)` at the root world. -/
theorem exists_nontrivial_kripkeModel :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.Structure PUnit) (M : KripkeStructure L Bool PUnit)
      (R : L.Relations 1),
      M.Forces false (fun _ : PUnit ↦ PUnit.unit) (.atom R fun _ ↦ .var PUnit.unit) = False ∧
      ¬ M.Forces false (fun _ : PUnit ↦ PUnit.unit)
        ((ILLFormula.atom R fun _ ↦ .var PUnit.unit).oplus
          (ILLFormula.atom R fun _ ↦ .var PUnit.unit).neg) := by
  let L : FirstOrder.Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun | 1 => PUnit | _ => Empty }
  let S : L.Structure PUnit := { funMap := fun f _ ↦ Empty.elim f, RelMap := fun _ _ ↦ True }
  let M : KripkeStructure L Bool PUnit :=
    { relVal := fun w {_} _ ↦ { _v | w = true }
      relVal_mono := fun hww' _ _ _ hw ↦ by
        change _ = true at hw; subst hw; exact Bool.eq_true_of_true_le hww' }
  refine ⟨L, S, M, PUnit.unit, ?_, ?_⟩
  · simp [M]
  · intro h; rcases h with h1 | h2
    · exact Bool.false_ne_true h1
    · exact h2 true (Bool.false_le true) rfl

end Witness

end KripkeStructure

end LinearLogic
