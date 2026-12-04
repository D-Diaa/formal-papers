module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Single-Sorted Equivalence: Languages, Structures, Morphisms, and Syntax

This module establishes the canonical equivalence over the singleton sort type `Unit` between
multi-sorted languages (`MSLanguage Unit`), structures (`MSStructure`), morphisms (`Hom`,
`Embedding`, `Equiv`, `ElementaryEmbedding`), substructures, de Bruijn variables, terms, bounded
formulas, formulas, sentences, theories, and Tarski satisfaction, and the corresponding
single-sorted `FirstOrder.Language` objects.

## Main declarations

- `FirstOrder.MSLanguage.ofSingleSorted`, `FirstOrder.MSLanguage.toSingleSorted`,
  `FirstOrder.MSLanguage.equivSingleSorted`, `FirstOrder.MSLanguage.lequivOfSingleSorted`:
  canonical equivalences between `MSLanguage Unit` and `FirstOrder.Language`.
- `FirstOrder.MSLanguage.MSStructure.ofSingleSorted`,
  `FirstOrder.MSLanguage.MSStructure.toSingleSorted`,
  `FirstOrder.MSLanguage.MSStructure.equivSingleSorted`,
  `FirstOrder.MSLanguage.instMSStructureOfSingleSorted`: structure correspondence over `Unit`.
- `FirstOrder.MSLanguage.Hom.equivSingleSorted`,
  `FirstOrder.MSLanguage.Embedding.equivSingleSorted`,
  `FirstOrder.MSLanguage.Equiv.equivSingleSorted`,
  `FirstOrder.MSLanguage.Substructure.equivSingleSorted`,
  `FirstOrder.MSLanguage.ElementaryEmbedding.equivSingleSorted`: morphism and substructure
  equivalences.
- `FirstOrder.MSLanguage.BVar.replicateEquivFin`,
  `FirstOrder.MSLanguage.MSTerm.equivSingleSortedVar`,
  `FirstOrder.MSLanguage.MSTerm.equivSingleSorted`,
  `FirstOrder.MSLanguage.MSTerm.realize_equivSingleSorted`,
  `FirstOrder.MSLanguage.MSBoundedFormula.equivSingleSorted`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_equivSingleSorted`,
  `FirstOrder.MSLanguage.MSFormula.equivSingleSorted`,
  `FirstOrder.MSLanguage.MSFormula.realize_equivSingleSorted`,
  `FirstOrder.MSLanguage.MSSentence.equivSingleSorted`,
  `FirstOrder.MSLanguage.MSSentence.realize_equivSingleSorted`,
  `FirstOrder.MSLanguage.MSTheory.equivSingleSorted`,
  `FirstOrder.MSLanguage.MSTheory.models_equivSingleSorted`: syntax and Tarski satisfaction
  equivalences.
-/

@[expose] public section

section LanguageAndStructureEquiv

/- Explicit universe variables parameterize symbol, carrier, and variable universes. -/
universe u v w₁ w₂ z₁ z₂

namespace FirstOrder

namespace MSLanguage

/-- Embeds a single-sorted `FirstOrder.Language` as a multi-sorted language over `Unit`. -/
@[simps] def ofSingleSorted (L₀ : FirstOrder.Language.{u, v}) : MSLanguage.{u, v, 0} Unit where
  Functions n _ _ := L₀.Functions n
  Relations n _ := L₀.Relations n

/-- Extracts a single-sorted `FirstOrder.Language` from a multi-sorted language over `Unit`. -/
@[simps] def toSingleSorted (L : MSLanguage.{u, v, 0} Unit) : FirstOrder.Language.{u, v} where
  Functions n := L.Functions n (fun _ ↦ ()) ()
  Relations n := L.Relations n (fun _ ↦ ())

/-- Canonical equivalence `MSLanguage.{u, v, 0} Unit ≃ FirstOrder.Language.{u, v}`. -/
@[simps] def equivSingleSorted : MSLanguage.{u, v, 0} Unit ≃ FirstOrder.Language.{u, v} where
  toFun := toSingleSorted
  invFun := ofSingleSorted
  left_inv L := by cases L; rfl
  right_inv L₀ := by cases L₀; rfl

/-- Canonical `LEquiv` between `ofSingleSorted (toSingleSorted L)` and `L` over `Unit`. -/
def lequivOfSingleSorted (L : MSLanguage.{u, v, 0} Unit) :
    LEquiv (ofSingleSorted (toSingleSorted L)) L where
  toLHom :=
    { onFunction := fun {n σ s} f ↦ by
        change L.Functions n (fun _ ↦ ()) () at f
        rwa [Subsingleton.elim (fun _ : Fin n ↦ ()) σ, Subsingleton.elim () s] at f
      onRelation := fun {n σ} r ↦ by
        change L.Relations n (fun _ ↦ ()) at r
        rwa [Subsingleton.elim (fun _ : Fin n ↦ ()) σ] at r }
  invLHom :=
    { onFunction := fun {n σ s} f ↦ by
        change L.Functions n (fun _ ↦ ()) ()
        rwa [Subsingleton.elim σ (fun _ : Fin n ↦ ()), Subsingleton.elim s ()] at f
      onRelation := fun {n σ} r ↦ by
        change L.Relations n (fun _ ↦ ())
        rwa [Subsingleton.elim σ (fun _ : Fin n ↦ ())] at r }
  left_inv := by
    refine LHom.ext ?_ ?_
    · funext n σ s f; cases Subsingleton.elim σ (fun _ ↦ ()); cases s; rfl
    · funext n σ r; cases Subsingleton.elim σ (fun _ ↦ ()); rfl
  right_inv := by
    refine LHom.ext ?_ ?_
    · funext n σ s f; cases Subsingleton.elim σ (fun _ ↦ ()); cases s; rfl
    · funext n σ r; cases Subsingleton.elim σ (fun _ ↦ ()); rfl

variable {L₀ : FirstOrder.Language.{u, v}} {M : Type w₁} {N : Type w₂}

/-- Multi-sorted structure on `fun _ : Unit ↦ M` induced by `L₀.Structure M`. -/
@[instance_reducible] def MSStructure.ofSingleSorted (S₀ : L₀.Structure M) :
    (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M) where
  funMap f x := S₀.funMap f x
  relMap r := { x | S₀.RelMap r x }

/-- Single-sorted `L₀.Structure M` extracted from `(ofSingleSorted L₀).MSStructure (fun _ ↦ M)`. -/
@[instance_reducible] def MSStructure.toSingleSorted
    (S : (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M)) : L₀.Structure M where
  funMap f x := S.funMap (σ := fun _ ↦ ()) (s := ()) f x
  RelMap r x := x ∈ S.relMap (σ := fun _ ↦ ()) r

/-- Canonical equivalence `(ofSingleSorted L₀).MSStructure (fun _ ↦ M) ≃ L₀.Structure M`. -/
@[simps] def MSStructure.equivSingleSorted :
    (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M) ≃ L₀.Structure M where
  toFun := MSStructure.toSingleSorted
  invFun := MSStructure.ofSingleSorted
  left_inv S := by cases S; rfl
  right_inv S₀ := by cases S₀; rfl

end MSLanguage

end FirstOrder

end LanguageAndStructureEquiv

section MorphismAndSyntaxEquiv

/- Explicit universe variables parameterize symbol, carrier, and variable universes. -/
universe u v w₁ w₂ z₁ z₂

namespace FirstOrder.MSLanguage

variable {L₀ : FirstOrder.Language.{u, v}} {M : Type w₁} {N : Type w₂}
variable [L₀.Structure M] [L₀.Structure N]

/- Global canonical `MSStructure` on `ofSingleSorted L₀` from `[L₀.Structure M]`. -/
/-- Canonical `MSStructure` on `fun _ : Unit ↦ M` for `MSLanguage.ofSingleSorted L₀`. -/
instance instMSStructureOfSingleSorted :
    (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M) :=
  MSStructure.ofSingleSorted inferInstance

open scoped FirstOrder.MSLanguage

/-- Equivalence between multi-sorted `Hom` over `Unit` and `FirstOrder.Language.Hom`. -/
@[simps] def Hom.equivSingleSorted :
    Hom (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N) ≃
      FirstOrder.Language.Hom L₀ M N where
  toFun f :=
    { toFun := f ()
      map_fun' := fun sym x ↦ f.map_fun (σ := fun _ ↦ ()) (s := ()) sym x
      map_rel' := fun r x hx ↦ f.map_rel (σ := fun _ ↦ ()) r x hx }
  invFun g :=
    { toFun := fun _ ↦ g
      map_fun' := fun sym x ↦ g.map_fun sym x
      map_rel' := fun r x hx ↦ g.map_rel r x hx }
  left_inv f := by ext s x; cases s; rfl
  right_inv g := by ext x; rfl

/-- Equivalence between multi-sorted `Embedding` over `Unit` and `FirstOrder.Language.Embedding`. -/
def Embedding.equivSingleSorted :
    Embedding (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N) ≃
      FirstOrder.Language.Embedding L₀ M N where
  toFun f :=
    { toEmbedding := f.toEmbedding ()
      map_fun' := fun sym x ↦ f.map_fun (σ := fun _ ↦ ()) (s := ()) sym x
      map_rel' := fun r x ↦ f.map_rel (σ := fun _ ↦ ()) r x }
  invFun g :=
    { toEmbedding := fun _ ↦ g.toEmbedding
      map_fun' := fun sym x ↦ g.map_fun sym x
      map_rel' := fun r x ↦ g.map_rel r x }
  left_inv f := by ext s x; cases s; rfl
  right_inv g := by ext x; rfl

/-- Evaluation of `Embedding.equivSingleSorted f` agrees with `f ()`. -/
@[simp] lemma Embedding.equivSingleSorted_apply
    (f : Embedding (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N)) (x : M) :
    Embedding.equivSingleSorted f x = f () x := rfl

/-- Evaluation of `Embedding.equivSingleSorted.symm g` agrees with `g`. -/
@[simp] lemma Embedding.equivSingleSorted_symm_apply
    (g : FirstOrder.Language.Embedding L₀ M N) (s : Unit) (x : M) :
    Embedding.equivSingleSorted.symm g s x = g x := rfl

/-- Equivalence between multi-sorted `Equiv` over `Unit` and `FirstOrder.Language.Equiv`. -/
def Equiv.equivSingleSorted :
    Equiv (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N) ≃
      FirstOrder.Language.Equiv L₀ M N where
  toFun f :=
    { toEquiv := f.toEquiv ()
      map_fun' := fun sym x ↦ f.map_fun (σ := fun _ ↦ ()) (s := ()) sym x
      map_rel' := fun r x ↦ f.map_rel (σ := fun _ ↦ ()) r x }
  invFun g :=
    { toEquiv := fun _ ↦ g.toEquiv
      map_fun' := fun sym x ↦ g.map_fun sym x
      map_rel' := fun r x ↦ g.map_rel r x }
  left_inv f := by ext s x; cases s; rfl
  right_inv g := by ext x; rfl

/-- Evaluation of `Equiv.equivSingleSorted f` agrees with `f ()`. -/
@[simp] lemma Equiv.equivSingleSorted_apply
    (f : Equiv (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N)) (x : M) :
    Equiv.equivSingleSorted f x = f () x := rfl

/-- Evaluation of `Equiv.equivSingleSorted.symm g` agrees with `g`. -/
@[simp] lemma Equiv.equivSingleSorted_symm_apply
    (g : FirstOrder.Language.Equiv L₀ M N) (s : Unit) (x : M) :
    Equiv.equivSingleSorted.symm g s x = g x := rfl

/-- Equivalence between multi-sorted `Substructure` over `Unit` and `L₀.Substructure M`. -/
@[simps] def Substructure.equivSingleSorted :
    (MSLanguage.ofSingleSorted L₀).Substructure (fun _ : Unit ↦ M) ≃ L₀.Substructure M where
  toFun A :=
    { carrier := A.carrier ()
      fun_mem := fun sym x hx ↦ A.fun_mem (σ := fun _ ↦ ()) (s := ()) sym x hx }
  invFun B :=
    { carrier := fun _ ↦ B.carrier
      fun_mem := fun {n _ s} sym x hx ↦ by cases s; exact B.fun_mem sym x hx }
  left_inv A := by ext s x; cases s; rfl
  right_inv B := by ext x; rfl

/-- Maps `BVar (List.replicate n ()) s` to `Fin n`, sending `BVar.zero` to `Fin.last`. -/
@[simp] def BVar.toReplicateFin : ∀ {n : ℕ} {s : Unit}, BVar (List.replicate n ()) s → Fin n
  | _ + 1, _, .zero => Fin.last _
  | _ + 1, _, .succ w => (toReplicateFin w).castSucc

/-- Maps `Fin n` to `BVar (List.replicate n ()) s`, sending `Fin.last` to `BVar.zero`. -/
@[simp] def BVar.ofReplicateFin : ∀ (n : ℕ) (s : Unit), Fin n → BVar (List.replicate n ()) s
  | 0, _, i => i.elim0
  | n + 1, (), i => Fin.lastCases BVar.zero (fun j ↦ BVar.succ (ofReplicateFin n () j)) i

/-- Order-reversing bijection `BVar (List.replicate n ()) s ≃ Fin n` matching de Bruijn indices
(`BVar.zero` = innermost) with single-sorted de Bruijn levels (`Fin.last` = innermost in
`Fin.snoc`). -/
@[simps] def BVar.replicateEquivFin (n : ℕ) (s : Unit) :
    BVar (List.replicate n ()) s ≃ Fin n where
  toFun := BVar.toReplicateFin
  invFun := BVar.ofReplicateFin n s
  left_inv := by
    cases s
    induction n with
    | zero => intro u; cases u
    | succ _ ih => intro u; cases u with
      | zero => simp
      | succ w => simp [ih w]
  right_inv := by
    cases s
    induction n with
    | zero => intro i; exact i.elim0
    | succ _ ih => exact Fin.lastCases (by simp) fun j ↦ by simp [ih j]

/-- `Fin.snoc xs a` composed with `BVar.replicateEquivFin (n + 1)` matches `BVar.cons a` composed
with `BVar.replicateEquivFin n`. -/
lemma BVar.snoc_comp_replicateEquivFin (n : ℕ) (a : M) (xs : Fin n → M) :
    (fun ⦃s : Unit⦄ (u : BVar (List.replicate (n + 1) ()) s) ↦
      Fin.snoc (α := fun _ ↦ M) xs a (BVar.replicateEquivFin (n + 1) s u)) =
      BVar.cons (M := fun _ : Unit ↦ M) (s₀ := ()) (Γ := List.replicate n ()) a
        (fun ⦃s⦄ u ↦ xs (BVar.replicateEquivFin n s u)) := by
  funext s u
  cases s
  cases u <;> simp [BVar.replicateEquivFin]

/-- Maps `(ofSingleSorted L₀).MSTerm β s` to `L₀.Term γ` along `e : ∀ s : Unit, β s ≃ γ`. -/
@[simp] def MSTerm.toSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) :
    ∀ {s : Unit}, (MSLanguage.ofSingleSorted L₀).MSTerm β s → L₀.Term γ
  | s₀, .var b => .var (e s₀ b)
  | _, .func sym ts => .func sym (fun i ↦ toSingleSortedVar e (ts i))

/-- Maps `L₀.Term γ` to `(ofSingleSorted L₀).MSTerm β ()` along `e : ∀ s : Unit, β s ≃ γ`. -/
@[simp] def MSTerm.ofSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) :
    L₀.Term γ → (MSLanguage.ofSingleSorted L₀).MSTerm β ()
  | .var c => .var ((e ()).symm c)
  | .func sym ts => .func (σ := fun _ ↦ ()) (s := ()) sym (fun i ↦ ofSingleSortedVar e (ts i))

/-- Equivalence between multi-sorted terms `(ofSingleSorted L₀).MSTerm β s` and `L₀.Term γ`
along a variable equivalence `e : ∀ s : Unit, β s ≃ γ`. -/
def MSTerm.equivSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂} (e : ∀ s : Unit, β s ≃ γ)
    {s : Unit} : (MSLanguage.ofSingleSorted L₀).MSTerm β s ≃ L₀.Term γ where
  toFun := MSTerm.toSingleSortedVar e
  invFun t := by cases s; exact MSTerm.ofSingleSortedVar e t
  left_inv t := by
    induction t with
    | @var s₀ b => cases s₀; simp
    | @func n σ s₀ sym ts ih =>
      cases Subsingleton.elim σ (fun _ ↦ ()); cases s₀
      exact congrArg (MSTerm.func sym) (funext ih)
  right_inv t := by
    cases s
    induction t with
    | var c => simp
    | func sym _ ih => exact congrArg (FirstOrder.Language.Term.func sym) (funext ih)

/-- Evaluation of `MSTerm.equivSingleSortedVar e` agrees with `MSTerm.toSingleSortedVar e`. -/
@[simp] lemma MSTerm.equivSingleSortedVar_apply {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) {s : Unit}
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm β s) :
    MSTerm.equivSingleSortedVar e t = MSTerm.toSingleSortedVar e t := rfl

/-- Inverse evaluation of `MSTerm.equivSingleSortedVar e` agrees with
`MSTerm.ofSingleSortedVar e`. -/
@[simp] lemma MSTerm.equivSingleSortedVar_symm_apply {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) (t : L₀.Term γ) :
    (MSTerm.equivSingleSortedVar (L₀ := L₀) (s := ()) e).symm t =
      MSTerm.ofSingleSortedVar e t := rfl

/-- `MSTerm.ofSingleSortedVar e` is left inverse to `MSTerm.toSingleSortedVar e`. -/
@[simp] lemma MSTerm.ofSingleSortedVar_toSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ)
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm β ()) :
    MSTerm.ofSingleSortedVar e (MSTerm.toSingleSortedVar e t) = t :=
  (MSTerm.equivSingleSortedVar (s := ()) e).symm_apply_apply t

/-- `MSTerm.toSingleSortedVar e` is left inverse to `MSTerm.ofSingleSortedVar e`. -/
@[simp] lemma MSTerm.toSingleSortedVar_ofSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) (t : L₀.Term γ) :
    MSTerm.toSingleSortedVar e (MSTerm.ofSingleSortedVar e t) = t :=
  (MSTerm.equivSingleSortedVar (s := ()) e).apply_symm_apply t

/-- Realization of `MSTerm.toSingleSortedVar e t` under `v` equals `t.realize` under `v ∘ e`. -/
@[simp] lemma MSTerm.realize_toSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) (v : γ → M) {s : Unit}
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm β s) :
    (MSTerm.toSingleSortedVar e t).realize v = t.realize (fun r b ↦ v (e r b)) := by
  induction t with
  | var => rfl
  | func sym _ ih =>
    change FirstOrder.Language.Structure.funMap sym (fun i ↦ _) =
      FirstOrder.Language.Structure.funMap sym (fun i ↦ _)
    exact congrArg (FirstOrder.Language.Structure.funMap sym) (funext ih)

/-- Term evaluation commutes with the variable-level single-sorted equivalence. -/
theorem MSTerm.realize_equivSingleSortedVar {β : Unit → Type z₁} {γ : Type z₂}
    (e : ∀ s : Unit, β s ≃ γ) (v : γ → M) {s : Unit}
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm β s) :
    (MSTerm.equivSingleSortedVar e t).realize v = t.realize (fun r b ↦ v (e r b)) :=
  MSTerm.realize_toSingleSortedVar e v t

/-- Canonical equivalence `(ofSingleSorted L₀).MSTerm (fun _ ↦ α) () ≃ L₀.Term α`. -/
@[simps!] def MSTerm.equivSingleSorted {α : Type z₁} :
    (MSLanguage.ofSingleSorted L₀).MSTerm (fun _ : Unit ↦ α) () ≃ L₀.Term α :=
  MSTerm.equivSingleSortedVar (fun _ ↦ _root_.Equiv.refl α)

/-- Term evaluation over `MSLanguage.ofSingleSorted L₀` agrees with `Language.Term.realize`. -/
theorem MSTerm.realize_equivSingleSorted {α : Type z₁} (v : α → M)
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm (fun _ : Unit ↦ α) ()) :
    (MSTerm.equivSingleSorted t).realize v = t.realize (fun _ ↦ v) :=
  MSTerm.realize_equivSingleSortedVar (fun _ ↦ _root_.Equiv.refl α) v t

/-- Translates a multi-sorted bounded formula over `List.replicate n ()` to
`L₀.BoundedFormula α n`. -/
def MSBoundedFormula.toSingleSorted {α : Type z₁} :
    ∀ {n : ℕ},
      (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) (List.replicate n ()) →
        L₀.BoundedFormula α n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
    .equal (MSTerm.equivSingleSortedVar e t₁) (MSTerm.equivSingleSortedVar e t₂)
  | n, .rel R ts =>
    let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
    .rel R (fun i ↦ MSTerm.equivSingleSortedVar e (ts i))
  | _, .imp φ₁ φ₂ => .imp (toSingleSorted φ₁) (toSingleSorted φ₂)
  | _, .all () θ => .all (toSingleSorted θ)

/-- `MSBoundedFormula.toSingleSorted` maps `.falsum` to `.falsum`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_falsum {α : Type z₁} {n : ℕ} :
    MSBoundedFormula.toSingleSorted (L₀ := L₀) (α := α) (n := n) .falsum = .falsum := by
  rw [MSBoundedFormula.toSingleSorted]

/-- `MSBoundedFormula.toSingleSorted` maps `.equal t₁ t₂` to single-sorted term equality. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_equal {α : Type z₁} {n : ℕ} {s : Unit}
    (t₁ t₂ : (MSLanguage.ofSingleSorted L₀).MSTerm
      (fun r ↦ α ⊕ BVar (List.replicate n ()) r) s) :
    MSBoundedFormula.toSingleSorted (MSBoundedFormula.equal t₁ t₂) =
      let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
      .equal (MSTerm.equivSingleSortedVar e t₁) (MSTerm.equivSingleSortedVar e t₂) := by
  rw [MSBoundedFormula.toSingleSorted]

/-- `MSBoundedFormula.toSingleSorted` maps `.rel R ts` to single-sorted relation application. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_rel {α : Type z₁} {n ar : ℕ} {σ : Fin ar → Unit}
    (R : (MSLanguage.ofSingleSorted L₀).Relations ar σ)
    (ts : ∀ i : Fin ar, (MSLanguage.ofSingleSorted L₀).MSTerm
      (fun r ↦ α ⊕ BVar (List.replicate n ()) r) (σ i)) :
    MSBoundedFormula.toSingleSorted (MSBoundedFormula.rel R ts) =
      let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
      .rel R (fun i ↦ MSTerm.equivSingleSortedVar e (ts i)) := by
  rw [MSBoundedFormula.toSingleSorted.eq_def]

/-- `MSBoundedFormula.toSingleSorted` distributes over implication `.imp`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_imp {α : Type z₁} {n : ℕ}
    (φ₁ φ₂ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula
      (fun _ : Unit ↦ α) (List.replicate n ())) :
    MSBoundedFormula.toSingleSorted (φ₁.imp φ₂) =
      .imp φ₁.toSingleSorted φ₂.toSingleSorted := by
  rw [MSBoundedFormula.toSingleSorted]

/-- `MSBoundedFormula.toSingleSorted` distributes over universal quantification `.all ()`. -/
@[simp] lemma MSBoundedFormula.toSingleSorted_all {α : Type z₁} {n : ℕ}
    (θ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula
      (fun _ : Unit ↦ α) (List.replicate (n + 1) ())) :
    MSBoundedFormula.toSingleSorted (θ.all ()) = .all θ.toSingleSorted := by
  rw [MSBoundedFormula.toSingleSorted]

/-- Translates `L₀.BoundedFormula α n` to a multi-sorted bounded formula over
`List.replicate n ()`. -/
@[simp] def MSBoundedFormula.ofSingleSorted {α : Type z₁} :
    ∀ {n : ℕ},
      L₀.BoundedFormula α n →
        (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) (List.replicate n ())
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
    .equal ((MSTerm.equivSingleSortedVar (s := ()) e).symm t₁)
      ((MSTerm.equivSingleSortedVar (s := ()) e).symm t₂)
  | n, .rel R ts =>
    let e := fun r : Unit ↦ (_root_.Equiv.refl α).sumCongr (BVar.replicateEquivFin n r)
    .rel (σ := fun _ ↦ ()) R (fun i ↦ (MSTerm.equivSingleSortedVar (s := ()) e).symm (ts i))
  | _, .imp φ₁ φ₂ => .imp (ofSingleSorted φ₁) (ofSingleSorted φ₂)
  | _, .all θ => .all () (ofSingleSorted θ)

/-- Canonical equivalence between multi-sorted bounded formulas in context `List.replicate n ()`
and `L₀.BoundedFormula α n`. -/
@[simps] def MSBoundedFormula.equivSingleSorted {α : Type z₁} (n : ℕ) :
    (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) (List.replicate n ()) ≃
      L₀.BoundedFormula α n where
  toFun := MSBoundedFormula.toSingleSorted
  invFun := MSBoundedFormula.ofSingleSorted
  left_inv := by
    suffices ∀ (k : ℕ)
        (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula
          (fun _ : Unit ↦ α) (List.replicate k ())),
        MSBoundedFormula.ofSingleSorted (MSBoundedFormula.toSingleSorted φ) = φ from this n
    intro k φ
    have hrec : ∀ {Γ : List Unit}
        (ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ)
        (m : ℕ) (hΓ : Γ = List.replicate m ()),
        MSBoundedFormula.ofSingleSorted (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)) = hΓ ▸ ψ := by
      intro Γ ψ
      induction ψ with
      | falsum => intro m hΓ; subst hΓ; simp
      | @equal _ s₀ t₁ t₂ =>
        intro m hΓ; subst hΓ; cases s₀; simp
      | @rel _ ar σ R ts =>
        intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); simp
      | imp _ _ ih₁ ih₂ =>
        intro m hΓ; subst hΓ
        simpa using congrArg₂ MSBoundedFormula.imp (ih₁ m rfl) (ih₂ m rfl)
      | all s₀ _ ih =>
        intro m hΓ; subst hΓ; cases s₀
        simpa using congrArg (MSBoundedFormula.all ()) (ih (m + 1) rfl)
    exact hrec φ k rfl
  right_inv := by
    suffices ∀ {k : ℕ} (ψ : L₀.BoundedFormula α k),
        MSBoundedFormula.toSingleSorted (MSBoundedFormula.ofSingleSorted ψ) = ψ from this
    intro k ψ
    induction ψ with
    | falsum => simp
    | equal _ _ => simp
    | rel _ _ =>
      rw [MSBoundedFormula.ofSingleSorted, MSBoundedFormula.toSingleSorted.eq_def]
      simp
    | imp _ _ ih₁ ih₂ => simpa using congrArg₂ FirstOrder.Language.BoundedFormula.imp ih₁ ih₂
    | all _ ih => simpa using congrArg FirstOrder.Language.BoundedFormula.all ih

/-- Realization of `φ.toSingleSorted` under `(v, xs)` agrees with `φ.Realize` under
`fun _ ↦ v` and `xs ∘ BVar.toReplicateFin`. -/
@[simp] lemma MSBoundedFormula.realize_toSingleSorted {α : Type z₁} {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) (List.replicate n ()))
    (v : α → M) (xs : Fin n → M) :
    φ.toSingleSorted.Realize v xs ↔
      φ.Realize (fun _ ↦ v) (fun ⦃_⦄ u ↦ xs (BVar.toReplicateFin u)) := by
  have hrec : ∀ {Γ : List Unit}
      (ψ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ)
      (m : ℕ) (hΓ : Γ = List.replicate m ()) (ys : Fin m → M),
      (MSBoundedFormula.toSingleSorted (hΓ ▸ ψ)).Realize v ys ↔
        (hΓ ▸ ψ).Realize (fun _ ↦ v) (fun ⦃_⦄ u ↦ ys (BVar.toReplicateFin u)) := by
    intro Γ ψ
    induction ψ with
    | falsum =>
      intro m hΓ _; subst hΓ
      simp only [MSBoundedFormula.toSingleSorted_falsum, FirstOrder.Language.BoundedFormula.Realize]
      exact ⟨False.elim, MSBoundedFormula.realize_bot.mp⟩
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ ys; subst hΓ; cases s₀
      simp only [MSBoundedFormula.toSingleSorted_equal, FirstOrder.Language.BoundedFormula.Realize,
        MSTerm.equivSingleSortedVar_apply,
        MSTerm.realize_toSingleSortedVar, MSBoundedFormula.realize_equal]
      congr! 2 <;> (funext r x; cases x <;> rfl)
    | @rel _ ar σ R ts =>
      intro m hΓ ys; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ())
      simp only [MSBoundedFormula.toSingleSorted_rel, FirstOrder.Language.BoundedFormula.Realize,
        MSTerm.equivSingleSortedVar_apply,
        MSTerm.realize_toSingleSortedVar, MSBoundedFormula.realize_rel]
      change FirstOrder.Language.Structure.RelMap R _ ↔
        FirstOrder.Language.Structure.RelMap R _
      congr! 1; funext i; congr 1; funext r x; cases x <;> rfl
    | imp _ _ ih₁ ih₂ =>
      intro m hΓ ys; subst hΓ
      simpa using imp_congr (ih₁ m rfl ys) (ih₂ m rfl ys)
    | all s₀ θ ih =>
      intro m hΓ ys; subst hΓ; cases s₀
      simp only [MSBoundedFormula.toSingleSorted_all, FirstOrder.Language.BoundedFormula.Realize,
        MSBoundedFormula.realize_all]
      refine forall_congr' fun a ↦ (ih (m + 1) rfl (Fin.snoc ys a)).trans ?_
      exact Eq.to_iff (congrArg (MSBoundedFormula.Realize θ (fun _ ↦ v))
        (by simpa [BVar.replicateEquivFin_apply] using BVar.snoc_comp_replicateEquivFin m a ys))
  exact hrec φ n rfl xs

/-- Bounded formula satisfaction over `MSLanguage.ofSingleSorted L₀` agrees with single-sorted
`Language.BoundedFormula.Realize`. -/
theorem MSBoundedFormula.realize_equivSingleSorted {α : Type z₁} {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) (List.replicate n ()))
    (v : α → M) (xs : Fin n → M) :
    (MSBoundedFormula.equivSingleSorted n φ).Realize v xs ↔
      φ.Realize (fun _ ↦ v) (fun ⦃s⦄ u ↦ xs (BVar.replicateEquivFin n s u)) :=
  MSBoundedFormula.realize_toSingleSorted φ v xs

/-- Canonical equivalence `(ofSingleSorted L₀).MSFormula (fun _ ↦ α) ≃ L₀.Formula α`. -/
@[simps!] def MSFormula.equivSingleSorted {α : Type z₁} :
    (MSLanguage.ofSingleSorted L₀).MSFormula (fun _ : Unit ↦ α) ≃ L₀.Formula α :=
  MSBoundedFormula.equivSingleSorted 0

/-- Realization of `MSBoundedFormula.toSingleSorted (n := 0) φ` under `v` agrees with
`φ.Realize (fun _ ↦ v)`. -/
@[simp] lemma MSFormula.realize_toSingleSorted {α : Type z₁}
    (φ : (MSLanguage.ofSingleSorted L₀).MSFormula (fun _ : Unit ↦ α)) (v : α → M) :
    FirstOrder.Language.Formula.Realize (MSBoundedFormula.toSingleSorted (n := 0) φ) v ↔
      φ.Realize (fun _ ↦ v) := by
  refine (MSBoundedFormula.realize_toSingleSorted (n := 0) φ v default).trans ?_
  rw [MSFormula.realize_iff]
  exact Eq.to_iff (congrArg (MSBoundedFormula.Realize φ (fun _ ↦ v))
    (funext fun _ ↦ funext fun u ↦ nomatch u))

/-- Formula satisfaction over `MSLanguage.ofSingleSorted L₀` agrees with
`Language.Formula.Realize`. -/
theorem MSFormula.realize_equivSingleSorted {α : Type z₁}
    (φ : (MSLanguage.ofSingleSorted L₀).MSFormula (fun _ : Unit ↦ α)) (v : α → M) :
    (MSFormula.equivSingleSorted φ).Realize v ↔ φ.Realize (fun _ ↦ v) :=
  MSFormula.realize_toSingleSorted φ v

/-- Canonical equivalence `(ofSingleSorted L₀).MSSentence ≃ L₀.Sentence`. -/
@[simps!] def MSSentence.equivSingleSorted :
    (MSLanguage.ofSingleSorted L₀).MSSentence ≃ L₀.Sentence :=
  MSFormula.equivSingleSorted

/-- Sentence satisfaction over `MSLanguage.ofSingleSorted L₀` agrees with
`Language.Sentence.Realize`. -/
theorem MSSentence.realize_equivSingleSorted
    (φ : (MSLanguage.ofSingleSorted L₀).MSSentence) :
    FirstOrder.Language.Sentence.Realize M (MSSentence.equivSingleSorted φ) ↔
      MSSentence.Realize (fun _ : Unit ↦ M) φ := by
  rw [FirstOrder.Language.Sentence.Realize, MSSentence.equivSingleSorted_apply,
    MSFormula.realize_toSingleSorted (L₀ := L₀) (M := M) φ, MSFormula.realize_iff,
    MSSentence.realize_iff]
  have hv : (fun _ : Unit ↦ (default : Empty → M)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  rw [hv]

/-- Canonical equivalence `(ofSingleSorted L₀).MSTheory ≃ L₀.Theory`. -/
@[simps] def MSTheory.equivSingleSorted :
    (MSLanguage.ofSingleSorted L₀).MSTheory ≃ L₀.Theory where
  toFun T := MSSentence.equivSingleSorted '' T
  invFun T₀ := MSSentence.equivSingleSorted ⁻¹' T₀
  left_inv T := Set.preimage_image_eq T MSSentence.equivSingleSorted.injective
  right_inv T₀ := Set.image_preimage_eq T₀ MSSentence.equivSingleSorted.surjective

/-- Theory satisfaction over `MSLanguage.ofSingleSorted L₀` agrees with
`FirstOrder.Language.Theory.Model`. -/
theorem MSTheory.models_equivSingleSorted (T : (MSLanguage.ofSingleSorted L₀).MSTheory) :
    FirstOrder.Language.Theory.Model M (MSTheory.equivSingleSorted T) ↔
      MSTheory.Models (fun _ : Unit ↦ M) T := by
  rw [FirstOrder.Language.Theory.model_iff]
  refine ⟨fun h φ hφ ↦ (MSSentence.realize_equivSingleSorted φ).mp (h _ ⟨φ, hφ, rfl⟩), ?_⟩
  rintro h _ ⟨φ, hφ, rfl⟩
  exact (MSSentence.realize_equivSingleSorted φ).mpr (h φ hφ)

/-- Equivalence between multi-sorted `ElementaryEmbedding` over `Unit` and
`FirstOrder.Language.ElementaryEmbedding`. -/
def ElementaryEmbedding.equivSingleSorted :
    ElementaryEmbedding (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N) ≃
      FirstOrder.Language.ElementaryEmbedding L₀ M N where
  toFun f :=
    { toFun := f ()
      map_formula' := fun {n} ψ x ↦ by
        let φ := (MSFormula.equivSingleSorted (L₀ := L₀) (α := Fin n)).symm ψ
        have h := f.map_formula φ (fun _ ↦ x)
        have h1 := MSFormula.realize_equivSingleSorted (M := M) φ x
        have h2 := MSFormula.realize_equivSingleSorted (M := N) φ (f () ∘ x)
        simp only [φ, _root_.Equiv.apply_symm_apply] at h1 h2
        exact h2.trans (h.trans h1.symm) }
  invFun g :=
    { toFun := fun _ ↦ g
      map_formula' := fun {Δ} φ v ↦ by
        let φ' : (MSLanguage.ofSingleSorted L₀).MSFormula (fun _ : Unit ↦ BVar Δ ()) :=
          φ.relabelFree (fun ⦃s⦄ u ↦ by cases s; exact u)
        have hvM : φ'.Realize (fun _ ↦ v ()) ↔ φ.Realize v := by
          simp [φ', MSFormula.realize_iff]
        have hvN : φ'.Realize (fun _ u ↦ g (v () u)) ↔
            φ.Realize (fun s u ↦ g (v s u)) := by
          simp [φ', MSFormula.realize_iff]
        rw [← hvM, ← hvN, ← MSFormula.realize_equivSingleSorted,
          ← MSFormula.realize_equivSingleSorted]
        exact g.map_formula (MSFormula.equivSingleSorted φ') (v ()) }
  left_inv f := by ext s x; cases s; rfl
  right_inv g := by ext x; rfl

/-- Evaluation of `ElementaryEmbedding.equivSingleSorted f` agrees with `f ()`. -/
@[simp] lemma ElementaryEmbedding.equivSingleSorted_apply
    (f : ElementaryEmbedding (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ M) (fun _ : Unit ↦ N))
    (x : M) : ElementaryEmbedding.equivSingleSorted f x = f () x := rfl

/-- Evaluation of `ElementaryEmbedding.equivSingleSorted.symm g` agrees with `g`. -/
@[simp] lemma ElementaryEmbedding.equivSingleSorted_symm_apply
    (g : FirstOrder.Language.ElementaryEmbedding L₀ M N) (s : Unit) (x : M) :
    ElementaryEmbedding.equivSingleSorted.symm g s x = g x := rfl

end FirstOrder.MSLanguage

end MorphismAndSyntaxEquiv
