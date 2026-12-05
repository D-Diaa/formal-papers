module

public import PaperLib.ModelTheory.Classification.Basic

/-!
# Dividing, Forking, Global Invariant Types, and Coheirs

Shelah's syntactic calculus of dividing, forking, non-forking type extensions, global invariant
types, global coheirs, and Morley sequences over an arbitrary `L`-structure `M`, with `[Nontrivial]`
separation witnesses on `ℤ` in `Language.empty`.

## Main declarations
- `FirstOrder.Language.Formula.toAmbient`, `FirstOrder.Language.Formula.instParam`,
  `FirstOrder.Language.Equiv.mapAmbientFormula`: ambient formula transport and instantiation.
- `FirstOrder.Language.Formula.IsKInconsistentIn`, `FirstOrder.Language.Formula.KDividesOver`,
  `FirstOrder.Language.Formula.DividesOver`, `FirstOrder.Language.Formula.ForksOver`,
  `FirstOrder.Language.PartialTypeForksOver`, `FirstOrder.Language.NonForking`,
  `FirstOrder.Language.not_partialTypeForksOver_iff_exists_completeType`: dividing, forking,
  non-forking independence, and syntactic non-forking complete-type extensions.
- `FirstOrder.Language.Theory.CompleteType.IsInvariantOver`,
  `FirstOrder.Language.Theory.CompleteType.IsCoheirOver`,
  `FirstOrder.Language.Theory.CompleteType.IsMorleySeq`,
  `FirstOrder.Language.Theory.CompleteType.IsMorleySeq.isIndiscernibleSeq`,
  `FirstOrder.Language.Theory.CompleteType.exists_morleySeq_nat`,
  `FirstOrder.Language.ElementarySubstructure.exists_coheir_extension`: global invariant types,
  coheirs, Morley sequences, and coheir extensions over elementary substructures.
-/

@[expose] public section
universe u v w u' v' u₁ u₂ u₃
open FirstOrder Cardinal
namespace FirstOrder.Language

/-! ### 1. Ambient Formula Transport, Parameter Instantiation, and Automorphisms -/
section SyntacticTransportHelpers
variable {L : Language.{u, v}}
private theorem lhomWithConstantsMap_id {γ : Type*} :
    L.lhomWithConstantsMap (id : γ → γ) = LHom.id L[[γ]] := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

private theorem lhomWithConstantsMap_comp {γ δ ε : Type*} (g : δ → ε) (f : γ → δ) :
    (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

private theorem onFormula_lhomWithConstantsMap_comp {γ δ ε : Type*} (g : δ → ε) (f : γ → δ)
    {α : Type*} (ψ : L[[γ]].Formula α) :
    (L.lhomWithConstantsMap g).onFormula ((L.lhomWithConstantsMap f).onFormula ψ) =
      (L.lhomWithConstantsMap (g ∘ f)).onFormula ψ := by
  change ((L.lhomWithConstantsMap g).onBoundedFormula ∘
    (L.lhomWithConstantsMap f).onBoundedFormula) ψ = _
  rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp]; rfl
end SyntacticTransportHelpers

section SemanticTransportHelpers
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
private instance instConstantsOnMapValIsExpansionOn {B : Set M} :
    (LHom.constantsOnMap (Subtype.val : B → M)).IsExpansionOn M := constantsOnMap_isExpansionOn rfl

private instance instLhomWithConstantsMapValIsExpansionOn {B : Set M} :
    (L.lhomWithConstantsMap (Subtype.val : B → M)).IsExpansionOn M :=
  LHom.sumMap_isExpansionOn _ _ M

private theorem realize_onTerm_lhomWithConstantsMap_equiv {γ δ : Type*}
    [(constantsOn γ).Structure M] [(constantsOn δ).Structure M]
    (σ : M ≃[L] M) {f : γ → δ} (hf : ∀ c : γ, (L.con (f c) : M) = σ (L.con c : M))
    {β : Type*} (t : L[[γ]].Term β) (v : β → M) :
    ((L.lhomWithConstantsMap f).onTerm t).realize (σ ∘ v) = σ (t.realize v) := by
  induction t with
  | var _ => rfl
  | @func n g ts ih =>
    cases g with
    | inl g =>
      change Structure.funMap g (fun i ↦ ((L.lhomWithConstantsMap f).onTerm (ts i)).realize _) =
        σ (Structure.funMap g _)
      simp only [ih]; exact (σ.map_fun g _).symm
    | inr c =>
      cases n with
      | zero =>
        exact (withConstants_funMap_sumInr (L := L) (α := δ) (a := f c)).trans
          ((hf c).trans (congrArg σ (withConstants_funMap_sumInr (L := L) (α := γ) (a := c)).symm))
      | succ _ => exact isEmptyElim c

private theorem realize_onBoundedFormula_lhomWithConstantsMap_equiv {γ δ : Type*}
    [(constantsOn γ).Structure M] [(constantsOn δ).Structure M]
    (σ : M ≃[L] M) {f : γ → δ} (hf : ∀ c : γ, (L.con (f c) : M) = σ (L.con c : M))
    {α : Type*} : ∀ {k : ℕ} (ψ : L[[γ]].BoundedFormula α k) (v : α → M) (xs : Fin k → M),
    ((L.lhomWithConstantsMap f).onBoundedFormula ψ).Realize (σ ∘ v) (σ ∘ xs) ↔ ψ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    have hsum : Sum.elim (σ ∘ v) (σ ∘ xs) = σ ∘ Sum.elim v xs := by ext (_ | _) <;> rfl
    change ((L.lhomWithConstantsMap f).onTerm t₁).realize _ =
      ((L.lhomWithConstantsMap f).onTerm t₂).realize _ ↔ t₁.realize _ = t₂.realize _
    simp only [hsum, realize_onTerm_lhomWithConstantsMap_equiv σ hf, σ.injective.eq_iff]
  | _, .rel R ts, v, xs => by
    cases R with
    | inl R =>
      have hsum : Sum.elim (σ ∘ v) (σ ∘ xs) = σ ∘ Sum.elim v xs := by ext (_ | _) <;> rfl
      change Structure.RelMap R (fun i ↦ ((L.lhomWithConstantsMap f).onTerm (ts i)).realize _) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize _)
      simp only [hsum, realize_onTerm_lhomWithConstantsMap_equiv σ hf]; exact σ.map_rel R _
    | inr r => exact isEmptyElim r
  | _, .imp ψ₁ ψ₂, v, xs => by
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp,
      realize_onBoundedFormula_lhomWithConstantsMap_equiv σ hf ψ₁ v xs,
      realize_onBoundedFormula_lhomWithConstantsMap_equiv σ hf ψ₂ v xs]
  | _, .all ψ, v, xs => by
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
    refine σ.toEquiv.symm.forall_congr' fun x ↦ ?_
    change ((L.lhomWithConstantsMap f).onBoundedFormula ψ).Realize (σ ∘ v)
        (Fin.snoc (σ ∘ xs) (σ x)) ↔ ψ.Realize v (Fin.snoc xs x)
    rw [show Fin.snoc (σ ∘ xs) (σ x) = σ ∘ Fin.snoc xs x by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i]
    exact realize_onBoundedFormula_lhomWithConstantsMap_equiv σ hf ψ v (Fin.snoc xs x)

private theorem realize_onFormula_lhomWithConstantsMap_equiv {γ δ : Type*}
    [(constantsOn γ).Structure M] [(constantsOn δ).Structure M]
    (σ : M ≃[L] M) {f : γ → δ} (hf : ∀ c : γ, (L.con (f c) : M) = σ (L.con c : M))
    {α : Type*} (ψ : L[[γ]].Formula α) (v : α → M) :
    ((L.lhomWithConstantsMap f).onFormula ψ).Realize (σ ∘ v) ↔ ψ.Realize v := by
  simpa [Formula.Realize, LHom.onFormula, show σ ∘ (default : Fin 0 → M) = default from
    funext finZeroElim] using realize_onBoundedFormula_lhomWithConstantsMap_equiv σ hf ψ v default

private theorem sameTypeOver_congr_equiv_imp (σ : M ≃[L] M) {A : Set M} {β : Type u₂}
    {b₁ b₂ : β → M} (h : L.SameTupleTypeOver A b₁ b₂) :
    L.SameTupleTypeOver (σ '' A) (σ ∘ b₁) (σ ∘ b₂) := by
  rw [sameTupleTypeOver_iff] at h ⊢; intro ψ
  let e : ↥(σ '' A) → ↥A := fun x ↦ ⟨σ.symm x.1, by
    rcases x.2 with ⟨a₀, ha₀, hEq⟩; simpa [← hEq] using ha₀⟩
  let ψ₀ : L[[A]].Formula β := (L.lhomWithConstantsMap e).onFormula ψ
  have htr : ∀ v : β → M, ψ.Realize (σ ∘ v) ↔ ψ₀.Realize v := fun v ↦ by
    have hcomp : σ.symm ∘ (σ ∘ v) = v := by ext; simp
    simpa [ψ₀, hcomp] using (realize_onFormula_lhomWithConstantsMap_equiv σ.symm
      (f := e) (fun _ ↦ rfl) ψ (σ ∘ v)).symm
  exact (htr b₁).trans ((h ψ₀).trans (htr b₂).symm)
end SemanticTransportHelpers

namespace Formula
section AmbientAndInstParamSyntax
variable {L : Language.{u, v}} {M : Type w} {α : Type u₁} {β : Type u₂}
/-- Lifts an `L[[B]]`-formula (`B : Set M`) into `L[[M]]` along `Subtype.val : B → M`. -/
def toAmbient {B : Set M} (ψ : L[[B]].Formula α) : L[[M]].Formula α :=
  (L.lhomWithConstantsMap (Subtype.val : B → M)).onFormula ψ

/-- Definitional equality for `Formula.toAmbient`. -/
theorem toAmbient_def {B : Set M} (ψ : L[[B]].Formula α) :
    ψ.toAmbient = (L.lhomWithConstantsMap (Subtype.val : B → M)).onFormula ψ := rfl

/-- Lifting `⊤` to `L[[M]]` yields `⊤`. -/
@[simp] theorem toAmbient_top {B : Set M} : (⊤ : L[[B]].Formula α).toAmbient = ⊤ := rfl

/-- Lifting `⊥` to `L[[M]]` yields `⊥`. -/
@[simp] theorem toAmbient_bot {B : Set M} : (⊥ : L[[B]].Formula α).toAmbient = ⊥ := rfl

/-- Lifting to `L[[M]]` commutes with negation. -/
@[simp] theorem toAmbient_not {B : Set M} (ψ : L[[B]].Formula α) :
    Formula.toAmbient (∼ψ) = ∼ψ.toAmbient := rfl

/-- Lifting to `L[[M]]` commutes with implication. -/
@[simp] theorem toAmbient_imp {B : Set M} (ψ₁ ψ₂ : L[[B]].Formula α) :
    (ψ₁.imp ψ₂).toAmbient = ψ₁.toAmbient.imp ψ₂.toAmbient := rfl

/-- Lifting to `L[[M]]` commutes with conjunction. -/
@[simp] theorem toAmbient_inf {B : Set M} (ψ₁ ψ₂ : L[[B]].Formula α) :
    (ψ₁ ⊓ ψ₂).toAmbient = ψ₁.toAmbient ⊓ ψ₂.toAmbient := rfl

/-- Lifting to `L[[M]]` commutes with disjunction. -/
@[simp] theorem toAmbient_sup {B : Set M} (ψ₁ ψ₂ : L[[B]].Formula α) :
    (ψ₁ ⊔ ψ₂).toAmbient = ψ₁.toAmbient ⊔ ψ₂.toAmbient := rfl

/-- Lifting along an inclusion `B ⊆ C` and then to `L[[M]]` equals lifting directly from `B`. -/
@[simp] theorem toAmbient_onFormula_inclusion {B C : Set M} (hBC : B ⊆ C) (ψ : L[[B]].Formula α) :
    ((L.lhomWithConstantsMap (Set.inclusion hBC)).onFormula ψ).toAmbient = ψ.toAmbient :=
  onFormula_lhomWithConstantsMap_comp Subtype.val (Set.inclusion hBC) ψ

/-- Instantiates the `β`-variables of `φ : L.Formula (α ⊕ β)` at `b : β → M` in `L[[M]]`. -/
def instParam (φ : L.Formula (α ⊕ β)) (b : β → M) : L[[M]].Formula α :=
  ((L.lhomWithConstants M).onFormula φ).subst (Sum.elim Term.var fun j ↦ (L.con (b j)).term)

/-- Definitional equality for `Formula.instParam`. -/
theorem instParam_def (φ : L.Formula (α ⊕ β)) (b : β → M) :
    φ.instParam b = ((L.lhomWithConstants M).onFormula φ).subst
      (Sum.elim Term.var fun j ↦ (L.con (b j)).term) := rfl

/-- Instantiating parameters in `⊤` yields `⊤`. -/
@[simp] theorem instParam_top (b : β → M) : (⊤ : L.Formula (α ⊕ β)).instParam b = ⊤ := rfl

/-- Instantiating parameters in `⊥` yields `⊥`. -/
@[simp] theorem instParam_bot (b : β → M) : (⊥ : L.Formula (α ⊕ β)).instParam b = ⊥ := rfl

/-- Parameter instantiation commutes with negation. -/
@[simp] theorem instParam_not (φ : L.Formula (α ⊕ β)) (b : β → M) :
    Formula.instParam (∼φ) b = ∼(φ.instParam b) := rfl

/-- Parameter instantiation commutes with conjunction. -/
@[simp] theorem instParam_inf (φ₁ φ₂ : L.Formula (α ⊕ β)) (b : β → M) :
    (φ₁ ⊓ φ₂).instParam b = φ₁.instParam b ⊓ φ₂.instParam b := rfl

/-- Parameter instantiation commutes with disjunction. -/
@[simp] theorem instParam_sup (φ₁ φ₂ : L.Formula (α ⊕ β)) (b : β → M) :
    (φ₁ ⊔ φ₂).instParam b = φ₁.instParam b ⊔ φ₂.instParam b := rfl
end AmbientAndInstParamSyntax

section AmbientAndInstParamSemantics
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}
/-- Realization in `M` is unchanged by lifting an `L[[B]]`-formula to `L[[M]]`. -/
@[simp, grind =] theorem realize_toAmbient {B : Set M} (ψ : L[[B]].Formula α) {a : α → M} :
    ψ.toAmbient.Realize a ↔ ψ.Realize a :=
  LHom.realize_onFormula (L.lhomWithConstantsMap (Subtype.val : B → M)) ψ

/-- Realization of `φ.instParam b` at `a` agrees with realization of `φ` at `Sum.elim a b`. -/
@[simp, grind =] theorem realize_instParam (φ : L.Formula (α ⊕ β)) (b : β → M) {a : α → M} :
    (φ.instParam b).Realize a ↔ φ.Realize (Sum.elim a b) := by
  rw [instParam, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
    LHom.realize_onFormula]
  refine Eq.to_iff (congrArg φ.Realize ?_); ext (_ | _); · rfl
  simp only [Sum.elim_inr, Term.realize_constants]; rfl
end AmbientAndInstParamSemantics
end Formula

namespace Equiv
section MapAmbientFormula
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
/-- Pushes an `L[[M]]`-formula forward along `σ : M ≃[L] M`. -/
def mapAmbientFormula (σ : M ≃[L] M) (ψ : L[[M]].Formula α) : L[[M]].Formula α :=
  (L.lhomWithConstantsMap σ).onFormula ψ

/-- Definitional equality for `Equiv.mapAmbientFormula`. -/
theorem mapAmbientFormula_def (σ : M ≃[L] M) (ψ : L[[M]].Formula α) :
    σ.mapAmbientFormula ψ = (L.lhomWithConstantsMap σ).onFormula ψ := rfl

/-- Evaluating `σ.mapAmbientFormula ψ` at `σ ∘ a` is equivalent to evaluating `ψ` at `a`. -/
theorem realize_mapAmbientFormula_comp (σ : M ≃[L] M) (ψ : L[[M]].Formula α) (a : α → M) :
    (σ.mapAmbientFormula ψ).Realize (σ ∘ a) ↔ ψ.Realize a :=
  realize_onFormula_lhomWithConstantsMap_equiv σ (fun _ ↦ rfl) ψ a

/-- Realization of `σ.mapAmbientFormula ψ` at `a` agrees with realization of `ψ` at `σ.symm ∘ a`. -/
@[simp, grind =] theorem realize_mapAmbientFormula (σ : M ≃[L] M) (ψ : L[[M]].Formula α)
    {a : α → M} : (σ.mapAmbientFormula ψ).Realize a ↔ ψ.Realize (σ.symm ∘ a) := by
  have hcomp : σ ∘ (σ.symm ∘ a) = a := by ext; simp
  simpa [hcomp] using σ.realize_mapAmbientFormula_comp ψ (σ.symm ∘ a)

/-- Pushing an `L[[M]]`-formula along the identity automorphism leaves it unchanged. -/
@[simp] theorem mapAmbientFormula_refl (ψ : L[[M]].Formula α) :
    (Equiv.refl L M).mapAmbientFormula ψ = ψ :=
  congrFun (lhomWithConstantsMap_id (L := L) (γ := M) ▸ LHom.id_onBoundedFormula) ψ

/-- Functoriality of `Equiv.mapAmbientFormula` under composition of `L`-automorphisms. -/
theorem mapAmbientFormula_comp (σ₁ σ₂ : M ≃[L] M) (ψ : L[[M]].Formula α) :
    (σ₁.comp σ₂).mapAmbientFormula ψ = σ₁.mapAmbientFormula (σ₂.mapAmbientFormula ψ) :=
  (onFormula_lhomWithConstantsMap_comp σ₁ σ₂ ψ).symm

/-- Left inverse law for `Equiv.mapAmbientFormula` under `σ.symm` and `σ`. -/
@[simp] theorem mapAmbientFormula_symm_apply (σ : M ≃[L] M) (ψ : L[[M]].Formula α) :
    σ.symm.mapAmbientFormula (σ.mapAmbientFormula ψ) = ψ := by
  rw [← mapAmbientFormula_comp, show σ.symm.comp σ = .refl L M by ext; simp, mapAmbientFormula_refl]

/-- Right inverse law for `Equiv.mapAmbientFormula` under `σ` and `σ.symm`. -/
@[simp] theorem mapAmbientFormula_apply_symm (σ : M ≃[L] M) (ψ : L[[M]].Formula α) :
    σ.mapAmbientFormula (σ.symm.mapAmbientFormula ψ) = ψ := by
  rw [← mapAmbientFormula_comp, show σ.comp σ.symm = .refl L M by ext; simp, mapAmbientFormula_refl]
end MapAmbientFormula
end Equiv

/-! ### 2. Dividing, Forking, and Non-Forking Independence -/
namespace Formula
section Dividing
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- `b : ℕ → β → M` is `k`-inconsistent for `φ` in `M` if no `k`-subset of `ℕ` is realized. -/
def IsKInconsistentIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ)
    (b : ℕ → β → M) : Prop :=
  ∀ J : Finset ℕ, J.card = k → ¬ ∃ a : α → M, ∀ i ∈ J, φ.Realize (Sum.elim a (b i))

/-- Definitional equality for `Formula.IsKInconsistentIn`. -/
theorem isKInconsistentIn_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (k : ℕ)
    (b : ℕ → β → M) : φ.IsKInconsistentIn M k b =
      (∀ J : Finset ℕ, J.card = k → ¬ ∃ a : α → M, ∀ i ∈ J, φ.Realize (Sum.elim a (b i))) := rfl

/-- Unfolding equivalence for `Formula.IsKInconsistentIn`. -/
@[simp, grind =] theorem isKInconsistentIn_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} {b : ℕ → β → M} : φ.IsKInconsistentIn M k b ↔
      ∀ J : Finset ℕ, J.card = k → ¬ ∃ a : α → M, ∀ i ∈ J, φ.Realize (Sum.elim a (b i)) := Iff.rfl

/-- `(φ, b)` `k`-divides over `A` if `2 ≤ k` and an `A`-conjugate sequence is `k`-inconsistent. -/
def KDividesOver (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M) (k : ℕ)
    (b : β → M) : Prop :=
  2 ≤ k ∧ ∃ seq : ℕ → β → M,
    (∀ i : ℕ, L.SameTupleTypeOver A (seq i) b) ∧ φ.IsKInconsistentIn M k seq

/-- Definitional equality for `Formula.KDividesOver`. -/
theorem kDividesOver_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M) (k : ℕ)
    (b : β → M) : φ.KDividesOver M A k b = (2 ≤ k ∧ ∃ seq : ℕ → β → M,
      (∀ i : ℕ, L.SameTupleTypeOver A (seq i) b) ∧ φ.IsKInconsistentIn M k seq) := rfl

/-- Unfolding equivalence for `Formula.KDividesOver`. -/
@[simp, grind =] theorem kDividesOver_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A : Set M} {k : ℕ} {b : β → M} : φ.KDividesOver M A k b ↔ 2 ≤ k ∧ ∃ seq : ℕ → β → M,
      (∀ i : ℕ, L.SameTupleTypeOver A (seq i) b) ∧ φ.IsKInconsistentIn M k seq := Iff.rfl

/-- `(φ, b)` divides over `A` in `M` when it `k`-divides over `A` in `M` for some `k : ℕ`. -/
def DividesOver (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M) (b : β → M) :
    Prop := ∃ k : ℕ, φ.KDividesOver M A k b

/-- Definitional equality for `Formula.DividesOver`. -/
theorem dividesOver_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (A : Set M)
    (b : β → M) : φ.DividesOver M A b = (∃ k : ℕ, φ.KDividesOver M A k b) := rfl

/-- Unfolding equivalence for `Formula.DividesOver`. -/
@[simp, grind =] theorem dividesOver_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A : Set M} {b : β → M} : φ.DividesOver M A b ↔ ∃ k : ℕ, φ.KDividesOver M A k b := Iff.rfl

/-- Every `k`-dividing instance divides over the same base set. -/
theorem KDividesOver.dividesOver {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A : Set M} {k : ℕ} {b : β → M} (h : φ.KDividesOver M A k b) : φ.DividesOver M A b := ⟨k, h⟩

/-- `k`-inconsistency is preserved and reflected under `L`-automorphisms of `M`. -/
theorem IsKInconsistentIn.congr_equiv {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {k : ℕ} {b : ℕ → β → M} (σ : M ≃[L] M) :
    φ.IsKInconsistentIn M k (fun i ↦ σ ∘ b i) ↔ φ.IsKInconsistentIn M k b := by
  refine ⟨fun h J hJ ⟨a, ha⟩ ↦ h J hJ ⟨σ ∘ a, fun i hi ↦ ?_⟩,
    fun h J hJ ⟨a, ha⟩ ↦ h J hJ ⟨σ.symm ∘ a, fun i hi ↦ ?_⟩⟩
  · have hsum : Sum.elim (σ ∘ a) (σ ∘ b i) = σ ∘ Sum.elim a (b i) := by ext (_ | _) <;> rfl
    rw [hsum, StrongHomClass.realize_formula]; exact ha i hi
  · have hsum : σ ∘ Sum.elim (σ.symm ∘ a) (b i) = Sum.elim a (σ ∘ b i) := by ext (_ | _) <;> simp
    rw [← StrongHomClass.realize_formula σ, hsum]; exact ha i hi

/-- `k`-dividing is anti-monotone in the base parameter set. -/
theorem KDividesOver.anti_base {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A B : Set M} {k : ℕ} {b : β → M} (hAB : A ⊆ B) (h : φ.KDividesOver M B k b) :
    φ.KDividesOver M A k b :=
  ⟨h.1, let ⟨seq, htp, hinc⟩ := h.2; ⟨seq, fun i ↦ (htp i).mono hAB, hinc⟩⟩

/-- Dividing is anti-monotone in the base parameter set. -/
theorem DividesOver.anti_base {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A B : Set M} {b : β → M} (hAB : A ⊆ B) (h : φ.DividesOver M B b) : φ.DividesOver M A b :=
  let ⟨k, hk⟩ := h; ⟨k, hk.anti_base hAB⟩

/-- `k`-dividing is invariant under `L`-automorphisms of `M`. -/
theorem KDividesOver.congr_equiv {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A : Set M} {k : ℕ} {b : β → M} (σ : M ≃[L] M) :
    φ.KDividesOver M (σ '' A) k (σ ∘ b) ↔ φ.KDividesOver M A k b := by
  have imp_dir : ∀ {M₀ : Type w} [L.Structure M₀] (τ : M₀ ≃[L] M₀) {A₀ : Set M₀} {b₀ : β → M₀},
      φ.KDividesOver M₀ A₀ k b₀ → φ.KDividesOver M₀ (τ '' A₀) k (τ ∘ b₀) := by
    rintro M₀ _ τ A₀ b₀ ⟨hk, seq, htp, hinc⟩
    exact ⟨hk, fun i ↦ τ ∘ seq i, fun i ↦ sameTypeOver_congr_equiv_imp τ (htp i),
      (IsKInconsistentIn.congr_equiv τ).mpr hinc⟩
  refine ⟨fun h ↦ ?_, imp_dir σ⟩
  simpa [show σ.symm '' (σ '' A) = A by ext; simp, show σ.symm ∘ (σ ∘ b) = b by ext; simp] using
    imp_dir σ.symm h

/-- Dividing is invariant under `L`-automorphisms of `M`. -/
theorem DividesOver.congr_equiv {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {A : Set M} {b : β → M} (σ : M ≃[L] M) :
    φ.DividesOver M (σ '' A) (σ ∘ b) ↔ φ.DividesOver M A b :=
  exists_congr fun _ ↦ KDividesOver.congr_equiv σ
end Dividing

section Forking
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
/-- `ψ : L[[M]].Formula α` forks over `A` if finitely many `A`-dividing instances cover `ψ(M)`. -/
def ForksOver (ψ : L[[M]].Formula α) (A : Set M) : Prop :=
  ∃ D : List (Σ d : ℕ, L.Formula (α ⊕ Fin d) × (Fin d → M)),
    (∀ item ∈ D, item.2.1.DividesOver M A item.2.2) ∧
      ∀ a : α → M, ψ.Realize a → ∃ item ∈ D, item.2.1.Realize (Sum.elim a item.2.2)

/-- Definitional equality for `Formula.ForksOver`. -/
theorem forksOver_def (ψ : L[[M]].Formula α) (A : Set M) : ψ.ForksOver A =
    (∃ D : List (Σ d : ℕ, L.Formula (α ⊕ Fin d) × (Fin d → M)),
      (∀ item ∈ D, item.2.1.DividesOver M A item.2.2) ∧
        ∀ a : α → M, ψ.Realize a → ∃ item ∈ D, item.2.1.Realize (Sum.elim a item.2.2)) := rfl

/-- Unfolding equivalence for `Formula.ForksOver`. -/
@[simp, grind =] theorem forksOver_iff {ψ : L[[M]].Formula α} {A : Set M} : ψ.ForksOver A ↔
    ∃ D : List (Σ d : ℕ, L.Formula (α ⊕ Fin d) × (Fin d → M)),
      (∀ item ∈ D, item.2.1.DividesOver M A item.2.2) ∧
        ∀ a : α → M, ψ.Realize a → ∃ item ∈ D, item.2.1.Realize (Sum.elim a item.2.2) := Iff.rfl

/-- Every dividing finite-parameter instance `(φ, b)` gives a forking `L[[M]]`-formula. -/
theorem DividesOver.forksOver_instParam {d : ℕ} {φ : L.Formula (α ⊕ Fin d)} {A : Set M}
    {b : Fin d → M} (h : φ.DividesOver M A b) : (φ.instParam b).ForksOver A :=
  ⟨[⟨d, φ, b⟩], fun _ hmem ↦ by rcases List.mem_singleton.mp hmem with rfl; exact h,
    fun a ha ↦ ⟨⟨d, φ, b⟩, List.mem_singleton_self _, (realize_instParam φ b).mp ha⟩⟩

/-- The contradiction formula `⊥` forks over every parameter set `A`. -/
theorem forksOver_bot (A : Set M) : (⊥ : L[[M]].Formula α).ForksOver A :=
  ⟨[], by simp, by simp⟩

/-- Forking is closed downward under semantic implication in `M`. -/
theorem ForksOver.of_imp {ψ₁ ψ₂ : L[[M]].Formula α} {A : Set M}
    (himp : ∀ a : α → M, ψ₁.Realize a → ψ₂.Realize a) (h₂ : ψ₂.ForksOver A) : ψ₁.ForksOver A :=
  let ⟨D, hD, hcov⟩ := h₂; ⟨D, hD, fun a ha ↦ hcov a (himp a ha)⟩

/-- A disjunction `ψ₁ ⊔ ψ₂` forks over `A` if and only if both `ψ₁` and `ψ₂` fork over `A`. -/
theorem forksOver_sup_iff {ψ₁ ψ₂ : L[[M]].Formula α} {A : Set M} :
    (ψ₁ ⊔ ψ₂).ForksOver A ↔ ψ₁.ForksOver A ∧ ψ₂.ForksOver A := by
  refine ⟨fun h ↦ ⟨h.of_imp fun _ ha ↦ Formula.realize_sup.mpr (Or.inl ha),
      h.of_imp fun _ ha ↦ Formula.realize_sup.mpr (Or.inr ha)⟩, ?_⟩
  rintro ⟨⟨D₁, hD₁, hcov₁⟩, ⟨D₂, hD₂, hcov₂⟩⟩
  refine ⟨D₁ ++ D₂, fun item hmem ↦ (List.mem_append.mp hmem).elim (hD₁ item) (hD₂ item),
    fun a ha ↦ ?_⟩
  rcases Formula.realize_sup.mp ha with ha₁ | ha₂
  · rcases hcov₁ a ha₁ with ⟨item, hmem, hreal⟩; exact ⟨item, List.mem_append_left D₂ hmem, hreal⟩
  · rcases hcov₂ a ha₂ with ⟨item, hmem, hreal⟩; exact ⟨item, List.mem_append_right D₁ hmem, hreal⟩

/-- Finite indexed disjunctions fork over `A` if and only if every disjunct forks over `A`. -/
theorem forksOver_iSup_iff {ι : Type*} [Finite ι] {f : ι → L[[M]].Formula α} {A : Set M} :
    (Formula.iSup f).ForksOver A ↔ ∀ i, (f i).ForksOver A := by
  refine ⟨fun h i ↦ h.of_imp fun _ ha ↦ Formula.realize_iSup.mpr ⟨i, ha⟩, fun hf ↦ ?_⟩
  let _ := Fintype.ofFinite ι
  have hlist : ∀ l : List ι, ((l.map f).foldr (· ⊔ ·) ⊥).ForksOver A := fun l ↦ by
    induction l with
    | nil => exact forksOver_bot A
    | cons i _ ih => exact forksOver_sup_iff.mpr ⟨hf i, ih⟩
  exact (hlist Finset.univ.toList).of_imp fun a ha ↦ by
    rcases Formula.realize_iSup.mp ha with ⟨i, hi⟩
    change BoundedFormula.Realize (((Finset.univ : Finset ι).toList.map f).foldr (· ⊔ ·) ⊥) a
      default
    rw [BoundedFormula.realize_foldr_sup]
    exact ⟨f i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩, hi⟩

/-- Forking is invariant under `L`-automorphisms of `M`. -/
theorem forksOver_mapAmbientFormula_iff (σ : M ≃[L] M) (ψ : L[[M]].Formula α) (A : Set M) :
    (σ.mapAmbientFormula ψ).ForksOver (σ '' A) ↔ ψ.ForksOver A := by
  have imp_dir : ∀ (τ : M ≃[L] M) (θ : L[[M]].Formula α) (B : Set M),
      θ.ForksOver B → (τ.mapAmbientFormula θ).ForksOver (τ '' B) := by
    rintro τ θ B ⟨D, hD, hcov⟩
    refine ⟨D.map fun item ↦ ⟨item.1, item.2.1, τ ∘ item.2.2⟩, fun item hmem ↦ ?_, fun a ha ↦ ?_⟩
    · rcases List.mem_map.mp hmem with ⟨orig, horig, rfl⟩
      exact (DividesOver.congr_equiv τ).mpr (hD orig horig)
    · rcases hcov (τ.symm ∘ a) ((τ.realize_mapAmbientFormula θ).mp ha) with ⟨orig, horig, hreal⟩
      refine ⟨⟨orig.1, orig.2.1, τ ∘ orig.2.2⟩, List.mem_map_of_mem horig, ?_⟩
      have hsum : Sum.elim a (τ ∘ orig.2.2) = τ ∘ Sum.elim (τ.symm ∘ a) orig.2.2 := by
        ext (_ | _) <;> simp
      rw [hsum, StrongHomClass.realize_formula]; exact hreal
  refine ⟨fun h ↦ ?_, imp_dir σ ψ A⟩
  simpa [show σ.symm '' (σ '' A) = A by ext; simp] using
    imp_dir σ.symm (σ.mapAmbientFormula ψ) (σ '' A) h

/-- Forking is anti-monotone in the base parameter set. -/
theorem ForksOver.anti_base {ψ : L[[M]].Formula α} {A B : Set M} (hAB : A ⊆ B)
    (h : ψ.ForksOver B) : ψ.ForksOver A :=
  let ⟨D, hD, hcov⟩ := h; ⟨D, fun item hmem ↦ (hD item hmem).anti_base hAB, hcov⟩
end Forking
end Formula

/-- `π : Set (L[[B]].Formula α)` forks over `A` if some finite conjunction in `π` forks over `A`. -/
def PartialTypeForksOver (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {B : Set M} {α : Type u₁} (π : Set (L[[B]].Formula α)) : Prop :=
  ∃ Δ : Finset (L[[B]].Formula α),
    (Δ : Set (L[[B]].Formula α)) ⊆ π ∧ ((Formula.iInf fun ψ : Δ ↦ ψ.1).toAmbient).ForksOver A

/-- Definitional equality for `PartialTypeForksOver`. -/
theorem partialTypeForksOver_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {B : Set M} {α : Type u₁} (π : Set (L[[B]].Formula α)) : L.PartialTypeForksOver A π =
      (∃ Δ : Finset (L[[B]].Formula α), (Δ : Set (L[[B]].Formula α)) ⊆ π ∧
        ((Formula.iInf fun ψ : Δ ↦ ψ.1).toAmbient).ForksOver A) := rfl

/-- Non-forking independence `a ⊥^f_A B`: no `L[[A ∪ B]]`-formula realized by `a` forks over `A`. -/
def NonForking (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) {α : Type u₁}
    (a : α → M) (B : Set M) : Prop :=
  ∀ ψ : L[[(A ∪ B : Set M)]].Formula α, ψ.Realize a → ¬ (ψ.toAmbient).ForksOver A

/-- Definitional equality for `NonForking`. -/
theorem nonForking_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {α : Type u₁} (a : α → M) (B : Set M) : L.NonForking A a B =
      (∀ ψ : L[[(A ∪ B : Set M)]].Formula α, ψ.Realize a → ¬ (ψ.toAmbient).ForksOver A) := rfl

section CompleteTypeFiniteClosure
variable {M : Type w} {L' : Language.{u', v'}} [L'.Structure M] {α : Type u₁}
private theorem completeType_iInf_mem {ι : Type*} [Finite ι]
    (p : (L'.completeTheory M).CompleteType α) {f : ι → L'.Formula α}
    (hf : ∀ i, Formula.equivSentence (f i) ∈ p) : Formula.equivSentence (Formula.iInf f) ∈ p := by
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_iInf]
  intro i; rw [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]; exact hf i

private theorem completeType_exists_of_iSup_mem {ι : Type*} [Finite ι]
    (p : (L'.completeTheory M).CompleteType α) {f : ι → L'.Formula α}
    (hf : Formula.equivSentence (Formula.iSup f) ∈ p) : ∃ i, Formula.equivSentence (f i) ∈ p := by
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_iSup] at hf
  exact let ⟨i, hi⟩ := hf; ⟨i, by rwa [← haN, Theory.CompleteType.formula_mem_typeOf]⟩
end CompleteTypeFiniteClosure

section CompactnessHelpers
variable {M : Type w} [Nonempty M] {L' : Language.{u', v'}} [L'.Structure M] {α : Type u₁}
private theorem completeType_exists_realize_of_mem
    (p : (L'.completeTheory M).CompleteType α) {χ : L'.Formula α}
    (hχ : Formula.equivSentence χ ∈ p) : ∃ a : α → M, χ.Realize a := by classical
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  have hN : χ.Realize aN := by
    rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN]
  have hexN : χ.exClosure.Realize N := (Formula.realize_exClosure χ).mpr
    ⟨fun x ↦ aN x.1, (BoundedFormula.realize_restrictFreeVar (f := id) aN fun _ ↦ rfl).mpr hN⟩
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure χ).mp
    ((realize_iff_of_model_completeTheory M N χ.exClosure).mp hexN)
  let a : α → M := fun u ↦ if hu : u ∈ χ.freeVarFinset then v ⟨u, hu⟩ else Classical.arbitrary M
  exact ⟨a, (BoundedFormula.realize_restrictFreeVar (f := id) a
    fun ⟨u, hu⟩ ↦ by simp [a, hu]).mp hv⟩

private theorem completeType_mem_of_imp_realize
    (p : (L'.completeTheory M).CompleteType α) {ψ₁ ψ₂ : L'.Formula α}
    (himp : ∀ a : α → M, ψ₁.Realize a → ψ₂.Realize a) (h₁ : Formula.equivSentence ψ₁ ∈ p) :
    Formula.equivSentence ψ₂ ∈ p := by
  by_contra h₂
  obtain ⟨N, aN, haN⟩ := (L'.completeTheory M).exists_modelType_is_realized_in p
  have hmem : Formula.equivSentence (ψ₁ ⊓ ∼ψ₂) ∈ p := by
    rw [← haN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_inf]
    exact ⟨by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L'.completeTheory M), haN],
      by rw [Formula.realize_not, ← Theory.CompleteType.formula_mem_typeOf
        (T := L'.completeTheory M), haN]; exact h₂⟩
  obtain ⟨a, ha⟩ := completeType_exists_realize_of_mem p hmem
  exact (Formula.realize_inf.mp ha).2 (himp a (Formula.realize_inf.mp ha).1)

private theorem exists_completeType_of_finitely_realizable {ι₁ ι₂ : Type*}
    (g₁ : ι₁ → L'.Formula α) (g₂ : ι₂ → L'.Formula α)
    (hfin : ∀ (s₁ : Finset ι₁) (s₂ : Finset ι₂),
      ∃ a : α → M, (∀ i ∈ s₁, (g₁ i).Realize a) ∧ (∀ j ∈ s₂, ¬ (g₂ j).Realize a)) :
    ∃ q : (L'.completeTheory M).CompleteType α,
      (∀ i : ι₁, Formula.equivSentence (g₁ i) ∈ q) ∧
      (∀ j : ι₂, Formula.equivSentence (g₂ j) ∉ q) := by classical
  let T : L'.Theory := L'.completeTheory M
  let S : L'[[α]].Theory := Set.range (fun i ↦ Formula.equivSentence (g₁ i)) ∪
    Set.range (fun j ↦ (Formula.equivSentence (g₂ j)).not)
  have hsat : ((L'.lhomWithConstants α).onTheory T ∪ S).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro T₀ hT₀
    let s₁ : Finset ι₁ := T₀.biUnion fun σ ↦
      if h : ∃ i, Formula.equivSentence (g₁ i) = σ then {Classical.choose h} else ∅
    let s₂ : Finset ι₂ := T₀.biUnion fun σ ↦
      if h : ∃ j, (Formula.equivSentence (g₂ j)).not = σ then {Classical.choose h} else ∅
    obtain ⟨a, ha₁, ha₂⟩ := hfin s₁ s₂
    let instC : (constantsOn α).Structure M := constantsOn.structure a
    let instM : L'[[α]].Structure M := @Language.withConstantsStructure L' M _ α instC
    have instExp : @LHom.IsExpansionOn L' L'[[α]] (L'.lhomWithConstants α) M _ instM :=
      @Language.withConstants_expansion L' M _ α instC
    have hmod : @Theory.Model L'[[α]] M instM (T₀ : L'[[α]].Theory) := ⟨fun σ hσ ↦ by
      rcases hT₀ hσ with ⟨τ, hτ, rfl⟩ | (hpos | hneg)
      · exact (@LHom.realize_onSentence L' L'[[α]] M _ instM (L'.lhomWithConstants α) instExp τ).mpr
          hτ
      · have hpos' : ∃ i, Formula.equivSentence (g₁ i) = σ := hpos
        have hmem : Classical.choose hpos' ∈ s₁ :=
          Finset.mem_biUnion.mpr ⟨σ, hσ, by simp only [dite_eq_left hpos', Finset.mem_singleton]⟩
        rw [← Classical.choose_spec hpos', ← Formula.realize_equivSentence_symm M _ a,
          _root_.Equiv.symm_apply_apply]; exact ha₁ _ hmem
      · have hneg' : ∃ j, (Formula.equivSentence (g₂ j)).not = σ := hneg
        have hmem : Classical.choose hneg' ∈ s₂ :=
          Finset.mem_biUnion.mpr ⟨σ, hσ, by simp only [dite_eq_left hneg', Finset.mem_singleton]⟩
        rw [← Classical.choose_spec hneg', @Sentence.realize_not L'[[α]] M instM,
          ← Formula.realize_equivSentence_symm M _ a, _root_.Equiv.symm_apply_apply]
        exact ha₂ _ hmem⟩
    exact @Theory.Model.isSatisfiable L'[[α]] (T₀ : L'[[α]].Theory) M inferInstance instM hmod
  obtain ⟨q, hq⟩ : {q : T.CompleteType α | S ⊆ ↑q}.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (mt (Theory.CompleteType.setOfPred_subset_eq_empty_iff S).mp (not_not.mpr hsat))
  exact ⟨q, fun i ↦ hq (Set.mem_union_left _ ⟨i, rfl⟩),
    fun j hmem ↦ (q.not_mem_iff _).mp (hq (Set.mem_union_right _ ⟨j, rfl⟩)) hmem⟩
end CompactnessHelpers

section ExtensionAndIndependence
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
/-- Unfolding equivalence for `PartialTypeForksOver`. -/
@[simp, grind =] theorem partialTypeForksOver_iff {A B : Set M} {π : Set (L[[B]].Formula α)} :
    L.PartialTypeForksOver A π ↔
      ∃ Δ : Finset (L[[B]].Formula α), (Δ : Set (L[[B]].Formula α)) ⊆ π ∧
        ((Formula.iInf fun ψ : Δ ↦ ψ.1).toAmbient).ForksOver A := Iff.rfl

/-- Unfolding equivalence for `NonForking`. -/
@[simp, grind =] theorem nonForking_iff {A B : Set M} {a : α → M} :
    L.NonForking A a B ↔
      ∀ ψ : L[[(A ∪ B : Set M)]].Formula α, ψ.Realize a → ¬ (ψ.toAmbient).ForksOver A := Iff.rfl

/-- Partial-type forking is monotone with respect to inclusion of formula sets. -/
theorem PartialTypeForksOver.mono {A B : Set M} {π₁ π₂ : Set (L[[B]].Formula α)}
    (hπ : π₁ ⊆ π₂) (h : L.PartialTypeForksOver A π₁) : L.PartialTypeForksOver A π₂ :=
  let ⟨Δ, hΔ, hfork⟩ := h; ⟨Δ, hΔ.trans hπ, hfork⟩

/-- Partial-type forking is anti-monotone in the base parameter set. -/
theorem PartialTypeForksOver.anti_base {A₁ A₂ B : Set M} {π : Set (L[[B]].Formula α)}
    (hA : A₁ ⊆ A₂) (h : L.PartialTypeForksOver A₂ π) : L.PartialTypeForksOver A₁ π :=
  let ⟨Δ, hΔ, hfork⟩ := h; ⟨Δ, hΔ, hfork.anti_base hA⟩

/-- **Non-Forking Type Extension Theorem**: for `M` nonempty and `B ⊆ C`, `π` does not fork over `A`
iff it extends to a complete type over `C` omitting all `L[[C]]`-formulas forking over `A`. -/
theorem not_partialTypeForksOver_iff_exists_completeType [Nonempty M] {A B C : Set M}
    (hBC : B ⊆ C) {π : Set (L[[B]].Formula α)} :
    ¬ L.PartialTypeForksOver A π ↔
      ∃ q : (L[[C]].completeTheory M).CompleteType α,
        (∀ χ ∈ π,
          Formula.equivSentence ((L.lhomWithConstantsMap (Set.inclusion hBC)).onFormula χ) ∈ q) ∧
        (∀ ψ : L[[C]].Formula α, Formula.equivSentence ψ ∈ q → ¬ (ψ.toAmbient).ForksOver A) := by
  let liftBC : L[[B]].Formula α → L[[C]].Formula α :=
    (L.lhomWithConstantsMap (Set.inclusion hBC)).onFormula
  refine ⟨fun hnofork ↦ ?_, ?_⟩
  · classical
    obtain ⟨q, hq_pos, hq_neg⟩ := exists_completeType_of_finitely_realizable (L' := L[[C]])
      (fun χ : ↥π ↦ liftBC χ.1) (fun ψ : {ψ : L[[C]].Formula α // ψ.toAmbient.ForksOver A} ↦ ψ.1)
      fun s₁ s₂ ↦ by
        by_contra hno
        let Δ₀ : Finset (L[[B]].Formula α) := s₁.image Subtype.val
        have hΔ₀ : (Δ₀ : Set (L[[B]].Formula α)) ⊆ π := fun φ hφ ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨χ, -, rfl⟩; exact χ.2
        refine hnofork ⟨Δ₀, hΔ₀,
          (Formula.forksOver_iSup_iff.mpr fun ψ : s₂ ↦ ψ.1.2).of_imp fun a ha ↦ ?_⟩
        by_contra hnot_δ
        refine hno ⟨a, fun χ hχ ↦ ?_, fun ψ hψ hreal ↦
          hnot_δ (Formula.realize_iSup.mpr ⟨⟨ψ, hψ⟩, (Formula.realize_toAmbient ψ.1).mpr hreal⟩)⟩
        have hreal := (Formula.realize_iInf (f := fun φ : Δ₀ ↦ φ.1)).mp
          ((Formula.realize_toAmbient _).mp ha) ⟨χ.1, Finset.mem_image_of_mem Subtype.val hχ⟩
        simpa [liftBC] using hreal
    exact ⟨q, fun χ hχ ↦ hq_pos ⟨χ, hχ⟩, fun ψ hψ hfork ↦ hq_neg ⟨ψ, hfork⟩ hψ⟩
  · rintro ⟨q, hq_pos, hq_nofork⟩ ⟨Δ, hΔ, hfork⟩
    let χ_C : L[[C]].Formula α := Formula.iInf fun ψ : Δ ↦ liftBC ψ.1
    refine hq_nofork χ_C (completeType_iInf_mem q fun ψ ↦ hq_pos ψ.1 (hΔ ψ.2))
      (hfork.of_imp fun a ha ↦ ?_)
    rw [Formula.realize_toAmbient, Formula.realize_iInf] at ha ⊢
    intro ψ; simpa [liftBC] using ha ψ

/-- Automorphism invariance of non-forking independence `L.NonForking`. -/
theorem NonForking.congr_equiv (σ : M ≃[L] M) {A B : Set M} {a : α → M} :
    L.NonForking (σ '' A) (σ ∘ a) (σ '' B) ↔ L.NonForking A a B := by
  have imp_dir : ∀ (τ : M ≃[L] M) {A₀ B₀ : Set M} {a₀ : α → M},
      L.NonForking A₀ a₀ B₀ → L.NonForking (τ '' A₀) (τ ∘ a₀) (τ '' B₀) := by
    intro τ A₀ B₀ a₀ h ψ hψ hfork
    let e : ↥(τ '' A₀ ∪ τ '' B₀) → ↥(A₀ ∪ B₀) := fun x ↦ ⟨τ.symm x.1, by
      rcases x.2 with (⟨m, hm, hEq⟩ | ⟨m, hm, hEq⟩)
      · exact Or.inl (by simpa [← hEq] using hm)
      · exact Or.inr (by simpa [← hEq] using hm)⟩
    let ψ₀ : L[[(A₀ ∪ B₀ : Set M)]].Formula α := (L.lhomWithConstantsMap e).onFormula ψ
    have hψ₀ : ψ₀.Realize a₀ := by
      simpa [ψ₀, show τ.symm ∘ (τ ∘ a₀) = a₀ by ext; simp] using
        (realize_onFormula_lhomWithConstantsMap_equiv τ.symm (f := e) (fun _ ↦ rfl) ψ _).mpr hψ
    have hamb : τ.mapAmbientFormula ψ₀.toAmbient = ψ.toAmbient := by
      have hfn : (τ ∘ (Subtype.val : ↥(A₀ ∪ B₀) → M)) ∘ e = Subtype.val := by ext x; simp [e]
      exact (onFormula_lhomWithConstantsMap_comp τ Subtype.val _).trans
        ((onFormula_lhomWithConstantsMap_comp _ e ψ).trans (by rw [hfn]; rfl))
    rw [← hamb, Formula.forksOver_mapAmbientFormula_iff] at hfork; exact h ψ₀ hψ₀ hfork
  refine ⟨fun h ↦ ?_, imp_dir σ⟩
  simpa [show σ.symm '' (σ '' A) = A by ext; simp, show σ.symm '' (σ '' B) = B by ext; simp,
    show σ.symm ∘ (σ ∘ a) = a by ext; simp] using imp_dir σ.symm h

/-- Right-hand parameter monotonicity of non-forking independence. -/
theorem NonForking.mono_right {A B₀ B : Set M} {a : α → M} (hB : B₀ ⊆ B)
    (h : L.NonForking A a B) : L.NonForking A a B₀ := fun ψ hψ ↦ by
  let ψ' := (L.lhomWithConstantsMap (Set.inclusion (Set.union_subset_union_right A hB))).onFormula ψ
  simpa [ψ'] using h ψ' (by simpa [ψ'] using hψ)

/-- Base monotonicity of non-forking independence. -/
theorem NonForking.mono_base {A B C : Set M} {a : α → M} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (h : L.NonForking A a C) : L.NonForking B a C := fun ψ hψ hfork ↦ by
  have hsub : B ∪ C ⊆ A ∪ C :=
    Set.union_subset (hBC.trans Set.subset_union_right) Set.subset_union_right
  let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
  exact h ψ' (by simpa [ψ'] using hψ)
    ((Formula.toAmbient_onFormula_inclusion hsub ψ) ▸ hfork.anti_base hAB)
end ExtensionAndIndependence

/-! ### 3. Global Invariant Types, Global Coheirs, and Morley Sequences -/
namespace Theory.CompleteType
section Definitions
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁}
/-- `p` is `A`-invariant if `φ.instParam b ∈ p` depends only on `SameTupleTypeOver A` of `b`. -/
def IsInvariantOver (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) : Prop :=
  ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b b' : Fin d → M), L.SameTupleTypeOver A b b' →
    (Formula.equivSentence (φ.instParam b) ∈ p ↔ Formula.equivSentence (φ.instParam b') ∈ p)

/-- Definitional equality for `Theory.CompleteType.IsInvariantOver`. -/
theorem isInvariantOver_def (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) :
    p.IsInvariantOver A = (∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b b' : Fin d → M),
      L.SameTupleTypeOver A b b' → (Formula.equivSentence (φ.instParam b) ∈ p ↔
        Formula.equivSentence (φ.instParam b') ∈ p)) := rfl

/-- Unfolding equivalence for `Theory.CompleteType.IsInvariantOver`. -/
@[simp, grind =] theorem isInvariantOver_iff {p : (L[[M]].completeTheory M).CompleteType α}
    {A : Set M} : p.IsInvariantOver A ↔ ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b b' : Fin d → M),
      L.SameTupleTypeOver A b b' → (Formula.equivSentence (φ.instParam b) ∈ p ↔
        Formula.equivSentence (φ.instParam b') ∈ p) := Iff.rfl

/-- `A`-invariance is monotone in the base set `A`. -/
theorem IsInvariantOver.mono {p : (L[[M]].completeTheory M).CompleteType α} {A B : Set M}
    (hAB : A ⊆ B) (hp : p.IsInvariantOver A) : p.IsInvariantOver B :=
  fun d φ b b' htp ↦ hp d φ b b' (htp.mono hAB)

/-- `p` is a global coheir over `A` if every formula in `p` has a realization in `A`. -/
def IsCoheirOver (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) : Prop :=
  ∀ ψ : L[[M]].Formula α, Formula.equivSentence ψ ∈ p → ∃ a : α → M, (∀ v, a v ∈ A) ∧ ψ.Realize a

/-- Definitional equality for `Theory.CompleteType.IsCoheirOver`. -/
theorem isCoheirOver_def (p : (L[[M]].completeTheory M).CompleteType α) (A : Set M) :
    p.IsCoheirOver A = (∀ ψ : L[[M]].Formula α,
      Formula.equivSentence ψ ∈ p → ∃ a : α → M, (∀ v, a v ∈ A) ∧ ψ.Realize a) := rfl

/-- Unfolding equivalence for `Theory.CompleteType.IsCoheirOver`. -/
@[simp, grind =] theorem isCoheirOver_iff {p : (L[[M]].completeTheory M).CompleteType α}
    {A : Set M} : p.IsCoheirOver A ↔ ∀ ψ : L[[M]].Formula α,
      Formula.equivSentence ψ ∈ p → ∃ a : α → M, (∀ v, a v ∈ A) ∧ ψ.Realize a := Iff.rfl

/-- Being a global coheir over `A` is monotone in `A`. -/
theorem IsCoheirOver.mono {p : (L[[M]].completeTheory M).CompleteType α} {A B : Set M}
    (hAB : A ⊆ B) (hp : p.IsCoheirOver A) : p.IsCoheirOver B :=
  fun ψ hψ ↦ let ⟨a, haA, ha⟩ := hp ψ hψ; ⟨a, fun v ↦ hAB (haA v), ha⟩

/-- The principal global type realized by a tuple `a : α → M` in `A` is a global coheir over `A`. -/
theorem isCoheirOver_typeOf [Nonempty M] {A : Set M} {a : α → M} (ha : ∀ v, a v ∈ A) :
    ((L[[M]].completeTheory M).typeOf a).IsCoheirOver A :=
  fun _ hψ ↦ ⟨a, ha, (formula_mem_typeOf (T := L[[M]].completeTheory M)).mp hψ⟩

/-- `a` is a Morley sequence of `p` over `B` if each `a i` realizes `p` over `B` and `a_{< i}`. -/
def IsMorleySeq (p : (L[[M]].completeTheory M).CompleteType α) (B : Set M)
    {I : Type u₃} [LinearOrder I] (a : I → α → M) : Prop :=
  ∀ (i : I) (ψ : L[[(B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m} : Set M)]].Formula α),
    Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize (a i)

/-- Definitional equality for `Theory.CompleteType.IsMorleySeq`. -/
theorem isMorleySeq_def (p : (L[[M]].completeTheory M).CompleteType α) (B : Set M)
    {I : Type u₃} [LinearOrder I] (a : I → α → M) : p.IsMorleySeq B a =
      (∀ (i : I) (ψ : L[[(B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m} : Set M)]].Formula α),
        Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize (a i)) := rfl

/-- Unfolding equivalence for `Theory.CompleteType.IsMorleySeq`. -/
@[simp, grind =] theorem isMorleySeq_iff {p : (L[[M]].completeTheory M).CompleteType α} {B : Set M}
    {I : Type u₃} [LinearOrder I] {a : I → α → M} : p.IsMorleySeq B a ↔
      ∀ (i : I) (ψ : L[[(B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m} : Set M)]].Formula α),
        Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize (a i) := Iff.rfl

/-- Every global coheir over an arbitrary parameter set `A ⊆ M` is `A`-invariant. -/
theorem IsCoheirOver.isInvariantOver {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M}
    (hp : p.IsCoheirOver A) : p.IsInvariantOver A := by
  have imp_dir : ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b b' : Fin d → M),
      L.SameTupleTypeOver A b b' → Formula.equivSentence (φ.instParam b) ∈ p →
        Formula.equivSentence (φ.instParam b') ∈ p := by
    intro d φ b b' htp hb; by_contra hb'
    have hconj : Formula.equivSentence (φ.instParam b ⊓ ∼(φ.instParam b')) ∈ p := by
      obtain ⟨N, aN, haN⟩ := (L[[M]].completeTheory M).exists_modelType_is_realized_in p
      rw [← haN, formula_mem_typeOf, Formula.realize_inf]
      exact ⟨by rwa [← formula_mem_typeOf (T := L[[M]].completeTheory M), haN],
        by rw [Formula.realize_not, ← formula_mem_typeOf (T := L[[M]].completeTheory M), haN];
           exact hb'⟩
    obtain ⟨a₀, ha₀A, ha₀⟩ := hp _ hconj
    rcases Formula.realize_inf.mp ha₀ with ⟨hreal_b, hreal_nb'⟩
    let θ : L[[A]].Formula (Fin d) := ((L.lhomWithConstants A).onFormula φ).subst
      (Sum.elim (fun v ↦ (L.con ⟨a₀ v, ha₀A v⟩).term) Term.var)
    have hθ : ∀ c : Fin d → M, θ.Realize c ↔ φ.Realize (Sum.elim a₀ c) := fun c ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg φ.Realize ?_); ext (_ | _) <;> simp
    exact (Formula.realize_not.mp hreal_nb') ((Formula.realize_instParam φ b').mpr ((hθ b').mp
      ((sameTupleTypeOver_iff.mp htp θ).mp
        ((hθ b).mpr ((Formula.realize_instParam φ b).mp hreal_b)))))
  exact fun d φ b b' htp ↦ ⟨imp_dir d φ b b' htp, imp_dir d φ b' b htp.symm⟩
end Definitions

section MainTheorems
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {α : Type u₁}
private theorem isMorleySeq_realize_instParam_iff {p : (L[[M]].completeTheory M).CompleteType α}
    {B : Set M} {I : Type u₃} [LinearOrder I] {a : I → α → M} (hM : p.IsMorleySeq B a)
    (i : I) {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) {e : Fin d → M}
    (he : ∀ j, e j ∈ (B ∪ {m : M | ∃ k < i, ∃ v : α, a k v = m} : Set M)) :
    φ.Realize (Sum.elim (a i) e) ↔ Formula.equivSentence (φ.instParam e) ∈ p := by
  let C : Set M := B ∪ {m : M | ∃ k < i, ∃ v : α, a k v = m}
  let ξ : L[[C]].Formula α := ((L.lhomWithConstants C).onFormula φ).subst
    (Sum.elim Term.var fun j ↦ (L.con (⟨e j, he j⟩ : C)).term)
  have hξ_real : ∀ x : α → M, ξ.Realize x ↔ φ.Realize (Sum.elim x e) := fun x ↦ by
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
    refine Eq.to_iff (congrArg φ.Realize ?_); ext (_ | _) <;> simp
  have hξ_mem : Formula.equivSentence ξ.toAmbient ∈ p ↔
      Formula.equivSentence (φ.instParam e) ∈ p :=
    ⟨completeType_mem_of_imp_realize p fun x hx ↦
        (Formula.realize_instParam φ e).mpr ((hξ_real x).mp ((Formula.realize_toAmbient ξ).mp hx)),
      completeType_mem_of_imp_realize p fun x hx ↦
        (Formula.realize_toAmbient ξ).mpr ((hξ_real x).mpr ((Formula.realize_instParam φ e).mp hx))⟩
  refine ⟨fun hreal ↦ ?_, fun hmem ↦ (hξ_real (a i)).mp (hM i ξ (hξ_mem.mpr hmem))⟩
  by_contra hnot
  exact (Formula.realize_not.mp (hM i ξ.not ((p.not_mem_iff _).mpr (mt hξ_mem.mp hnot))))
    ((hξ_real (a i)).mpr hreal)

/-- Every Morley sequence of an `A`-invariant global type `p` over `B ⊇ A` is `B`-indiscernible. -/
theorem IsMorleySeq.isIndiscernibleSeq {p : (L[[M]].completeTheory M).CompleteType α}
    {A B : Set M} (hp : p.IsInvariantOver A) (hAB : A ⊆ B)
    {I : Type u₃} [LinearOrder I] {a : I → α → M} (hM : p.IsMorleySeq B a) :
    L.IsIndiscernibleSeq B a := by
  rw [isIndiscernibleSeq_iff]; intro n
  induction n with
  | zero => intro f g _ _ ψ; exact Eq.to_iff (congrArg ψ.Realize (funext fun q ↦ q.1.elim0))
  | succ n ih => classical
    intro f g hf hg ψ
    have hf' : StrictMono (f ∘ Fin.castSucc) := hf.comp Fin.strictMono_castSucc
    have hg' : StrictMono (g ∘ Fin.castSucc) := hg.comp Fin.strictMono_castSucc
    let splitVar : ↥B ⊕ (Fin (n + 1) × α) → α ⊕ (↥B ⊕ (Fin n × α)) :=
      Sum.elim (.inr ∘ .inl) fun q ↦ Fin.lastCases (.inl q.2) (fun r ↦ .inr (.inr (r, q.2))) q.1
    let ψ₁ := Formula.relabel splitVar (BoundedFormula.constantsVarsEquiv ψ)
    let P : Finset (↥B ⊕ (Fin n × α)) := ψ₁.freeVarFinset.biUnion (Sum.elim (fun _ ↦ ∅) fun y ↦ {y})
    let d : ℕ := Fintype.card ↥P; let eP : ↥P ≃ Fin d := Fintype.equivFin ↥P
    let idx : ↥ψ₁.freeVarFinset → α ⊕ Fin d := fun z ↦ match z with
      | ⟨Sum.inl u, _⟩ => Sum.inl u
      | ⟨Sum.inr y, hy⟩ =>
          Sum.inr (eP ⟨y, Finset.mem_biUnion.mpr ⟨Sum.inr y, hy, Finset.mem_singleton_self y⟩⟩)
    let φ : L.Formula (α ⊕ Fin d) := ψ₁.restrictFreeVar idx
    let paramOf : (Fin n × α → M) → Fin d → M := fun w j ↦ Sum.elim Subtype.val w (eP.symm j).1
    have hφ_iff : ∀ h : Fin (n + 1) → I, ψ.Realize (fun q ↦ a (h q.1) q.2) ↔
        φ.Realize (Sum.elim (a (h (Fin.last n)))
          (paramOf fun q ↦ a (h (Fin.castSucc q.1)) q.2)) := fun h ↦ by
      let w' : Fin n × α → M := fun q ↦ a (h (Fin.castSucc q.1)) q.2
      have hrest : φ.Realize (Sum.elim (a (h (Fin.last n))) (paramOf w')) ↔
          ψ₁.Realize (Sum.elim (a (h (Fin.last n))) (Sum.elim Subtype.val w')) :=
        BoundedFormula.realize_restrictFreeVar (f := idx)
          (Sum.elim (a (h (Fin.last n))) (Sum.elim Subtype.val w')) fun z ↦ by
            rcases z with ⟨_ | _, _⟩ <;> simp [idx, paramOf]
      rw [hrest, Formula.realize_relabel, Formula.Realize,
        ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
      refine Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)) ?_)
      ext (_ | ⟨k, _⟩); · rfl
      exact Fin.lastCases (by simp [splitVar]) (fun _ ↦ by simp [splitVar, w']) k
    have htpB : L.SameTupleTypeOver B (paramOf fun q ↦ a (f q.1.castSucc) q.2)
        (paramOf fun q ↦ a (g q.1.castSucc) q.2) := by
      rw [sameTupleTypeOver_iff]; intro θ
      let t : Fin d → L[[B]].Term (Fin n × α) := fun j ↦
        match (eP.symm j).1 with | Sum.inl b => (L.con b).term | Sum.inr q => Term.var q
      have hsub (w : Fin n × α → M) : Formula.Realize (θ.subst t) w ↔ θ.Realize (paramOf w) := by
        rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize]
        refine Eq.to_iff (congrArg θ.Realize ?_)
        ext j; dsimp only [t, paramOf]; cases (eP.symm j).1 <;> simp
      exact (hsub _).symm.trans ((ih _ _ hf' hg' (θ.subst t)).trans (hsub _))
    have hmem_pred : ∀ (h : Fin (n + 1) → I), StrictMono h → ∀ j : Fin d,
        paramOf (fun q ↦ a (h (Fin.castSucc q.1)) q.2) j ∈
          (B ∪ {m : M | ∃ k < h (Fin.last n), ∃ v : α, a k v = m} : Set M) := by
      intro h hh j; dsimp only [paramOf]; rcases (eP.symm j).1 with b | ⟨r, u⟩
      · exact Or.inl b.2
      · exact Or.inr ⟨h (Fin.castSucc r), hh (Fin.castSucc_lt_last r), u, rfl⟩
    rw [hφ_iff f, hφ_iff g,
      isMorleySeq_realize_instParam_iff hM (f (Fin.last n)) φ (hmem_pred f hf),
      isMorleySeq_realize_instParam_iff hM (g (Fin.last n)) φ (hmem_pred g hg)]
    exact hp d φ _ _ (htpB.mono hAB)

/-- In a `κ`-saturated `M` (`ℵ₀ < κ`, `#B < κ`, `[Finite α]`), `p` has an `ℕ`-Morley sequence. -/
theorem exists_morleySeq_nat [Finite α] (p : (L[[M]].completeTheory M).CompleteType α)
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) {B : Set M} (hB : #B < κ) (hM : L.IsTypeSaturated M κ) :
    ∃ a : ℕ → α → M, p.IsMorleySeq B a := by classical
  let baseAt : ∀ n : ℕ, (Fin n → α → M) → Set M :=
    fun n prev ↦ B ∪ Set.range fun q : Fin n × α ↦ prev q.1 q.2
  have hcard : ∀ (n : ℕ) (prev : Fin n → α → M), #(baseAt n prev) < κ := fun n prev ↦ by
    let R : Set M := Set.range fun q : Fin n × α ↦ prev q.1 q.2
    have : Finite R := Finite.of_surjective
      (fun q : Fin n × α ↦ (⟨prev q.1 q.2, q, rfl⟩ : R)) fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩
    exact (Cardinal.mk_union_le B R).trans_lt
      (Cardinal.add_lt_of_lt hκ.le hB ((Cardinal.lt_aleph0_of_finite R).trans hκ))
  have hex_step : ∀ (n : ℕ) (prev : Fin n → α → M), ∃ x : α → M,
      ∀ ψ : L[[baseAt n prev]].Formula α, Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize x :=
    fun n prev ↦ hM.realize_finite hκ.le (hcard n prev)
      (Φ := {ψ | Formula.equivSentence ψ.toAmbient ∈ p}) fun Δ hΔ ↦ by
        obtain ⟨x, hx⟩ := completeType_exists_realize_of_mem p
          (completeType_iInf_mem p fun ψ : Δ ↦ hΔ ψ.2)
        exact ⟨x, fun ψ hψ ↦
          (Formula.realize_toAmbient ψ).mp ((Formula.realize_iInf.mp hx) ⟨ψ, hψ⟩)⟩
  let nextTuple (n : ℕ) (prev : Fin n → α → M) : α → M := Classical.choose (hex_step n prev)
  let seqPrefix : ∀ n : ℕ, Fin n → α → M :=
    Nat.rec (fun i ↦ i.elim0) fun n prev ↦ Fin.snoc prev (nextTuple n prev)
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      seqPrefix n (Fin.castLE hmn j) = seqPrefix m j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      exact fun j ↦ (@Fin.snoc_castSucc k (fun _ ↦ α → M) _ _ (Fin.castLE hmk j)).trans (ih j)
  let a (i : ℕ) : α → M := seqPrefix (i + 1) (Fin.last i)
  refine ⟨a, fun i ψ hψ ↦ ?_⟩
  have hset : (B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m} : Set M) = baseAt i (seqPrefix i) := by
    ext m; simp only [baseAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact or_congr_right
      ⟨fun ⟨j, hj, v, h⟩ ↦ ⟨⟨j, hj⟩, v, (congrFun (hcoh hj (Fin.last j)) v).trans h⟩,
       fun ⟨⟨j, hj⟩, v, h⟩ ↦ ⟨j, hj, v, (congrFun (hcoh hj (Fin.last j)).symm v).trans h⟩⟩
  let ψ' := (L.lhomWithConstantsMap (Set.inclusion hset.subset)).onFormula ψ
  rw [show a i = nextTuple i (seqPrefix i) from Fin.snoc_last _ _]
  simpa [ψ'] using Classical.choose_spec (hex_step i (seqPrefix i)) ψ'
    ((Formula.toAmbient_onFormula_inclusion hset.subset ψ).symm ▸ hψ)

/-- In a `κ`-saturated `M` (`ℵ₀ < κ`, `#B < κ`, `A ⊆ B`, `[Finite α]`), an `A`-invariant `p` has a
`B`-indiscernible `ℕ`-Morley sequence over `B`. -/
theorem IsInvariantOver.exists_morleySeq_nat [Finite α]
    {p : (L[[M]].completeTheory M).CompleteType α} {A B : Set M}
    (hp : p.IsInvariantOver A) (hAB : A ⊆ B) {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hB : #B < κ)
    (hM : L.IsTypeSaturated M κ) :
    ∃ a : ℕ → α → M, p.IsMorleySeq B a ∧ L.IsIndiscernibleSeq B a :=
  let ⟨a, ha⟩ := p.exists_morleySeq_nat hκ hB hM; ⟨a, ha, ha.isIndiscernibleSeq hp hAB⟩

/-- No `L[[M]]`-formula belonging to a global `A`-invariant complete type `p` forks over `A`. -/
theorem IsInvariantOver.not_forksOver {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M}
    (hp : p.IsInvariantOver A) {ψ : L[[M]].Formula α} (hψ : Formula.equivSentence ψ ∈ p) :
    ¬ ψ.ForksOver A := by
  rintro ⟨D, hD_div, hD_cov⟩
  let δ : L[[M]].Formula α := Formula.iSup fun r : Fin D.length ↦ D[r].2.1.instParam D[r].2.2
  have hδ_mem : Formula.equivSentence δ ∈ p :=
    completeType_mem_of_imp_realize p (fun a ha ↦ by
      rcases hD_cov a ha with ⟨item, hmem, hreal⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
      exact Formula.realize_iSup.mpr ⟨⟨idx, hidx⟩, (Formula.realize_instParam _ _).mpr hreal⟩) hψ
  obtain ⟨r, hr_mem⟩ := completeType_exists_of_iSup_mem p hδ_mem
  rcases hD_div D[r] (List.getElem_mem _) with ⟨k, _, seq, hseq_tp, hseq_inc⟩
  obtain ⟨a, ha⟩ := completeType_exists_realize_of_mem p (completeType_iInf_mem p
    fun i : Fin k ↦ (hp D[r].1 D[r].2.1 (seq i) D[r].2.2 (hseq_tp i)).mpr hr_mem)
  exact hseq_inc (Finset.range k) (Finset.card_range k) ⟨a, fun i hi ↦
    (Formula.realize_instParam _ _).mp ((Formula.realize_iInf.mp ha) ⟨i, Finset.mem_range.mp hi⟩)⟩

/-- Along a Morley sequence of an `A`-invariant `p` over `B ⊇ A`, `a i ⊥^f_A (B ∪ a_{< i})`. -/
theorem IsMorleySeq.nonForking {p : (L[[M]].completeTheory M).CompleteType α} {A B : Set M}
    (hp : p.IsInvariantOver A) (hAB : A ⊆ B) {I : Type u₃} [LinearOrder I] {a : I → α → M}
    (hM : p.IsMorleySeq B a) (i : I) :
    L.NonForking A (a i) (B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m}) := by
  have hsub : A ∪ (B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m}) ⊆
      B ∪ {m : M | ∃ j < i, ∃ v : α, a j v = m} :=
    Set.union_subset (hAB.trans Set.subset_union_left) Set.Subset.rfl
  intro ψ hψ; let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
  refine hp.not_forksOver (Formula.toAmbient_onFormula_inclusion hsub ψ ▸ ?_)
  by_contra hnot
  exact (Formula.realize_not.mp (hM i ψ'.not ((p.not_mem_iff _).mpr hnot))) (by simpa [ψ'] using hψ)
end MainTheorems
end Theory.CompleteType

namespace ElementarySubstructure
section Coheirs
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {α : Type u₁}
private theorem exists_realize_mem_of_realize (N : L.ElementarySubstructure M)
    {χ : L[[(N : Set M)]].Formula α} {a : α → M} (ha : χ.Realize a) :
    ∃ a₀ : α → M, (∀ v, a₀ v ∈ N) ∧ χ.Realize a₀ := by classical
  let φ₀ : L.Formula (↥(N : Set M) ⊕ α) := BoundedFormula.constantsVarsEquiv χ
  have hφ₀ : φ₀.Realize (Sum.elim Subtype.val a) := BoundedFormula.realize_constantsVarsEquiv.mpr ha
  let S : Finset α := φ₀.freeVarFinset.biUnion (Sum.elim (fun _ ↦ ∅) fun u ↦ {u})
  let toSort : ↥(N : Set M) → N := fun x ↦ ⟨x.1, x.2⟩
  let idx : ↥φ₀.freeVarFinset → N ⊕ ↥S := fun z ↦ match z with
    | ⟨Sum.inl x, _⟩ => Sum.inl (toSort x)
    | ⟨Sum.inr u, hu⟩ =>
        Sum.inr ⟨u, Finset.mem_biUnion.mpr ⟨Sum.inr u, hu, Finset.mem_singleton_self u⟩⟩
  let φ₁ : L.Formula (N ⊕ ↥S) := φ₀.restrictFreeVar idx
  have hφ₁M : φ₁.Realize (Sum.elim (Subtype.val : N → M) (a ∘ Subtype.val)) :=
    (BoundedFormula.realize_restrictFreeVar (f := idx) (Sum.elim Subtype.val a) fun z ↦ by
      rcases z with ⟨_ | _, _⟩ <;> rfl).mpr hφ₀
  obtain ⟨w₀, hw₀⟩ := Formula.realize_iExs.mp
    ((N.subtype.map_formula (φ₁.iExs ↥S) id).mp (Formula.realize_iExs.mpr ⟨a ∘ Subtype.val, hφ₁M⟩))
  let aN : α → N := fun u ↦ if hu : u ∈ S then w₀ ⟨u, hu⟩ else Classical.arbitrary N
  have hφ₀N : φ₀.Realize (Sum.elim toSort aN) :=
    (BoundedFormula.realize_restrictFreeVar (f := idx) (Sum.elim toSort aN) fun z ↦ by
      rcases z with ⟨x | u, h⟩; · rfl
      have huS : u ∈ S := Finset.mem_biUnion.mpr ⟨Sum.inr u, h, Finset.mem_singleton_self u⟩
      simp [idx, aN, huS]).mp hw₀
  have hmap := (N.subtype.map_formula φ₀ (Sum.elim toSort aN)).mpr hφ₀N
  rw [show (⇑N.subtype ∘ Sum.elim toSort aN) = Sum.elim Subtype.val (Subtype.val ∘ aN) by
    ext (_ | _) <;> rfl] at hmap
  exact ⟨Subtype.val ∘ aN, fun v ↦ (aN v).2, BoundedFormula.realize_constantsVarsEquiv.mp hmap⟩

/-- Every complete type over an elementary substructure `N` extends to a global coheir over `N`. -/
theorem exists_coheir_extension (N : L.ElementarySubstructure M)
    (p₀ : (L[[(N : Set M)]].completeTheory M).CompleteType α) :
    ∃ p : (L[[M]].completeTheory M).CompleteType α,
      (∀ χ : L[[(N : Set M)]].Formula α,
        Formula.equivSentence χ ∈ p₀ → Formula.equivSentence χ.toAmbient ∈ p) ∧
      p.IsCoheirOver (N : Set M) := by classical
  obtain ⟨p, hp_pos, hp_neg⟩ := exists_completeType_of_finitely_realizable (L' := L[[M]])
    (fun χ : {χ : L[[(N : Set M)]].Formula α // Formula.equivSentence χ ∈ p₀} ↦ χ.1.toAmbient)
    (fun η : {η : L[[M]].Formula α // ¬ ∃ a : α → M, (∀ v, a v ∈ N) ∧ η.Realize a} ↦ η.1)
    fun s₁ s₂ ↦ by
      obtain ⟨a, ha⟩ := completeType_exists_realize_of_mem p₀
        (completeType_iInf_mem p₀ fun χ : s₁ ↦ χ.1.2)
      obtain ⟨a₀, ha₀N, ha₀⟩ := N.exists_realize_mem_of_realize ha
      refine ⟨a₀, fun χ hχ ↦ ?_, fun η _ hreal ↦ η.2 ⟨a₀, ha₀N, hreal⟩⟩
      rw [Formula.realize_toAmbient]; exact (Formula.realize_iInf.mp ha₀) ⟨χ, hχ⟩
  refine ⟨p, fun χ hχ ↦ hp_pos ⟨χ, hχ⟩, fun η hη ↦ ?_⟩
  by_contra hno; exact hp_neg ⟨η, hno⟩ hη

/-- No formula in a complete type over `N : L.ElementarySubstructure M` forks over `N` in `M`. -/
theorem not_forksOver_of_mem_completeType (N : L.ElementarySubstructure M)
    (p₀ : (L[[(N : Set M)]].completeTheory M).CompleteType α)
    {χ : L[[(N : Set M)]].Formula α} (hχ : Formula.equivSentence χ ∈ p₀) :
    ¬ (χ.toAmbient).ForksOver (N : Set M) :=
  let ⟨_, hp_ext, hp_coheir⟩ := N.exists_coheir_extension p₀
  hp_coheir.isInvariantOver.not_forksOver (hp_ext χ hχ)
end Coheirs
end ElementarySubstructure

/-! ### 4. Separation and Non-Vacuity Witnesses on `ℤ` (`Language.empty`) -/
section SeparationWitnesses
attribute [local instance] Language.emptyStructure
/-- The partitioned equality formula `x = y` in `Language.empty.Formula (Unit ⊕ Fin 1)`. -/
def eqParamFormula : Language.empty.Formula (Unit ⊕ Fin 1) :=
  (Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0))

/-- Definitional equality for `eqParamFormula`. -/
theorem eqParamFormula_def :
    eqParamFormula = (Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0)) := rfl

/-- Realization of `eqParamFormula` tests equality of `a ()` and `b 0`. -/
@[simp, grind =] theorem realize_eqParamFormula {M : Type w} [Language.empty.Structure M]
    {a : Unit → M} {b : Fin 1 → M} : eqParamFormula.Realize (Sum.elim a b) ↔ a () = b 0 := by
  simp [eqParamFormula]

/-- The `Language.empty[[ℤ]]`-formula `x = c` in one free variable (`Unit`) for `c : ℤ`. -/
def eqConstFormula (c : ℤ) : Language.empty[[ℤ]].Formula Unit := eqParamFormula.instParam ![c]

/-- Definitional equality for `eqConstFormula`. -/
theorem eqConstFormula_def (c : ℤ) : eqConstFormula c = eqParamFormula.instParam ![c] := rfl

/-- Realization of `eqConstFormula c` in `ℤ` tests `a () = c`. -/
@[simp, grind =] theorem realize_eqConstFormula (c : ℤ) {a : Unit → ℤ} :
    (eqConstFormula c).Realize a ↔ a () = c := by simp [eqConstFormula]

/-- In `(ℤ, Language.empty)`, for every `c : ℤ`, `(x = y, c)` `2`-divides over `∅`. -/
theorem kDividesOver_empty_int_eq (c : ℤ) :
    eqParamFormula.KDividesOver ℤ (∅ : Set ℤ) 2 ![c] := by
  refine ⟨le_rfl, fun n ↦ ![(n : ℤ)], fun n ↦ ?_, fun J hJ ⟨a, ha⟩ ↦ ?_⟩
  · let σ : ℤ ≃[Language.empty] ℤ :=
      { toEquiv := _root_.Equiv.swap c (n : ℤ), map_fun' := fun f ↦ Empty.elim f,
        map_rel' := fun r ↦ Empty.elim r }
    have hcomp : σ ∘ ![c] = ![(n : ℤ)] := by
      ext j; rw [Subsingleton.elim j 0]; change _root_.Equiv.swap c (n : ℤ) c = (n : ℤ); simp
    dsimp only; rw [← hcomp]; exact ((Equiv.fixesPointwise_empty σ).sameTupleTypeOver ![c]).symm
  · rcases Finset.card_eq_two.mp hJ with ⟨i, j, hij, rfl⟩
    exact hij (Nat.cast_injective ((by simpa using ha i (by simp) : a () = (i : ℤ)).symm.trans
      (by simpa using ha j (by simp))))

/-- In `(ℤ, Language.empty)`, for every `c : ℤ`, `(x = y, c)` divides over `∅`. -/
theorem dividesOver_empty_int_eq (c : ℤ) : eqParamFormula.DividesOver ℤ (∅ : Set ℤ) ![c] :=
  (kDividesOver_empty_int_eq c).dividesOver

/-- In `(ℤ, Language.empty)`, for every `c : ℤ`, the formula `x = c` forks over `∅`. -/
theorem forksOver_empty_int_eq (c : ℤ) : (eqConstFormula c).ForksOver (∅ : Set ℤ) :=
  (dividesOver_empty_int_eq c).forksOver_instParam

/-- In `(ℤ, Language.empty)`, for every `c : ℤ`, the formula `x = c` does not fork over `{c}`. -/
theorem not_forksOver_singleton_int_eq (c : ℤ) :
    ¬ (eqConstFormula c).ForksOver ({c} : Set ℤ) :=
  (Theory.CompleteType.isCoheirOver_typeOf (L := Language.empty) (a := fun _ : Unit ↦ c)
    fun _ ↦ Set.mem_singleton c).isInvariantOver.not_forksOver (by simp)

private theorem exists_empty_equiv_of_eq_iff : ∀ {m : ℕ} (u v : Fin m → ℤ),
    (∀ i j : Fin m, u i = u j ↔ v i = v j) → ∃ σ : ℤ ≃[Language.empty] ℤ, σ ∘ u = v
  | 0, _, _, _ => ⟨Equiv.refl _ ℤ, funext finZeroElim⟩
  | m + 1, u, v, huv => by classical
    obtain ⟨σ₀, hσ₀⟩ := exists_empty_equiv_of_eq_iff (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
      fun i j ↦ huv i.castSucc j.castSucc
    have hprev : ∀ j : Fin m, σ₀ (u j.castSucc) = v j.castSucc := congrFun hσ₀
    by_cases hex : ∃ j : Fin m, u (Fin.last m) = u j.castSucc
    · rcases hex with ⟨j, hj⟩; refine ⟨σ₀, funext (Fin.lastCases ?_ hprev)⟩
      simp only [Function.comp_apply, hj, hprev j, (huv (Fin.last m) j.castSucc).mp hj]
    · push Not at hex
      let τ : ℤ ≃ ℤ := σ₀.toEquiv.trans (_root_.Equiv.swap (σ₀ (u (Fin.last m))) (v (Fin.last m)))
      refine ⟨{ toEquiv := τ, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r },
        funext (Fin.lastCases (_root_.Equiv.swap_apply_left _ _) fun j ↦ ?_)⟩
      have hne₁ : v j.castSucc ≠ σ₀ (u (Fin.last m)) :=
        hprev j ▸ fun h ↦ hex j (σ₀.injective h).symm
      have hne₂ : v j.castSucc ≠ v (Fin.last m) :=
        fun h ↦ hex j ((huv (Fin.last m) j.castSucc).mpr h.symm)
      exact (congrArg (_root_.Equiv.swap _ _) (hprev j)).trans
        (_root_.Equiv.swap_apply_of_ne_of_ne hne₁ hne₂)

/-- In `(ℤ, Language.empty)`, the top formula `⊤` does not fork over `∅`. -/
theorem not_forksOver_empty_int_top :
    ¬ (⊤ : Language.empty[[ℤ]].Formula Unit).ForksOver (∅ : Set ℤ) := by classical
  rintro ⟨D, hD_div, hD_cov⟩
  obtain ⟨a_star, ha_star⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (Fin D.length)).biUnion fun r ↦ Finset.univ.image D[r].2.2)
  obtain ⟨item, hmem, hreal⟩ := hD_cov (fun _ ↦ a_star) (Formula.realize_top.mpr trivial)
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
  let b : Fin D[idx].1 → ℤ := D[idx].2.2
  have ha_not_b : ∀ j, a_star ≠ b j := fun j hEq ↦ ha_star (Finset.mem_biUnion.mpr
    ⟨⟨idx, hidx⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩⟩)
  rcases hD_div D[idx] (List.getElem_mem _) with ⟨k, _, seq, hseq_tp, hseq_inc⟩
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
    ((Finset.range k).biUnion fun i ↦ Finset.univ.image (seq i))
  refine hseq_inc (Finset.range k) (Finset.card_range k) ⟨fun _ ↦ z, fun i hi ↦ ?_⟩
  have hz_not_seq : ∀ j, z ≠ seq i j := fun j hEq ↦
    hz (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩⟩)
  let u : Fin (D[idx].1 + 1) → ℤ := Fin.cons a_star b
  let v : Fin (D[idx].1 + 1) → ℤ := Fin.cons z (seq i)
  have heq_iff : ∀ p q : Fin (D[idx].1 + 1), u p = u q ↔ v p = v q := fun p q ↦ by
    refine Fin.cases ?_ (fun p' ↦ ?_) p
    · exact Fin.cases (by simp [u, v]) (fun q' ↦ by simp [u, v, ha_not_b q', hz_not_seq q']) q
    · refine Fin.cases (by simp [u, v, (ha_not_b p').symm, (hz_not_seq p').symm]) (fun q' ↦ ?_) q
      simpa [u, v] using (hseq_tp i).symm.eq_iff p' q'
  obtain ⟨σ, hσ⟩ := exists_empty_equiv_of_eq_iff u v heq_iff
  have hsum : Sum.elim (fun _ : Unit ↦ z) (seq i) = σ ∘ Sum.elim (fun _ : Unit ↦ a_star) b := by
    ext (_ | j); · exact (congrFun hσ 0).symm
    exact (congrFun hσ j.succ).symm
  rw [hsum, StrongHomClass.realize_formula]; exact hreal

/-- In `(ℤ, Language.empty)`, the reflexive equality formula `x = x` does not fork over `∅`. -/
theorem not_forksOver_empty_int_refl :
    ¬ ((Term.var ()).equal (Term.var ()) : Language.empty[[ℤ]].Formula Unit).ForksOver ∅ :=
  fun h ↦ not_forksOver_empty_int_top (h.of_imp fun _ _ ↦ by simp)

/-- `[Nontrivial]` non-vacuity witness for `Formula.ForksOver` on `ℤ` (`x = 0` over `∅`). -/
theorem exists_nontrivial_forksOver : ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ)
    (ψ : L[[ℤ]].Formula Unit), Nontrivial ℤ ∧ (∃ a : Unit → ℤ, ψ.Realize a) ∧ ψ.ForksOver ∅ :=
  ⟨_, inferInstance, eqConstFormula 0, inferInstance, ⟨fun _ ↦ 0, by simp⟩,
    forksOver_empty_int_eq 0⟩

/-- `[Nontrivial]` non-tautology witness for `Formula.ForksOver` on `ℤ` (`x = x` over `∅`). -/
theorem exists_nontrivial_not_forksOver : ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ)
    (ψ : L[[ℤ]].Formula Unit), Nontrivial ℤ ∧ ¬ ψ.ForksOver ∅ :=
  ⟨_, inferInstance, (Term.var ()).equal (Term.var ()), inferInstance, not_forksOver_empty_int_refl⟩
end SeparationWitnesses

end FirstOrder.Language
