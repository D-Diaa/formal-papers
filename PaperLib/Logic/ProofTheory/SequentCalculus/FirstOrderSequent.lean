module

public import PaperLib.ModelTheory.Semantics.Locality
public import Mathlib.ModelTheory.Complexity

import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Complexity
import TauCeti.ModelTheory.Term.Substitution

/-!
# Classical First-Order Sequent Calculus with Equality $\mathbf{G1c}^{=}$

Named-variable boundary operations connecting `L.BoundedFormula ℕ 1` with `L.Formula ℕ`, Tarskian
multi-succedent sequent validity, Gentzen's classical first-order sequent calculus with equality
$\mathbf{G1c}^{=}$ (`FirstOrder.Language.G1cEqDeriv`), strong quantifier inference counting (`sqi`),
capture-avoiding term substitution, language-homomorphism functoriality, soundness, and completeness
of essential-cut-free atomic-initial derivations over an arbitrary `L : Language.{u, v}`.

## Main declarations

- `FirstOrder.Language.substBound0`, `FirstOrder.Language.openBound0`,
  `FirstOrder.Language.closeBound0`, `FirstOrder.Language.substSingleVar`: named-variable boundary
  operations with realization, complexity, support, and round-trip identities.
- `FirstOrder.Language.sequentFreeVars`, `FirstOrder.Language.SequentValid`,
  `FirstOrder.Language.G1cEqDeriv`: sequent supports, validity, and $\mathbf{G1c}^{=}$ derivations.
- `FirstOrder.Language.G1cEqDeriv.subst`, `FirstOrder.Language.G1cEqDeriv.substTerm`,
  `FirstOrder.Language.G1cEqDeriv.onLHom`: capture-avoiding substitution and language-map transfer.
- `FirstOrder.Language.G1cEqDeriv.sound`,
  `FirstOrder.Language.exists_essentialCutFree_atomicInitial_of_sequentValid`,
  `FirstOrder.Language.sequentValid_iff_exists_essentialCutFree_atomicInitial`: soundness and
  essential-cut-free atomic-initial completeness of $\mathbf{G1c}^{=}$.

## References

- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge University
  Press, 2000, Chapters 3–4.
-/

public section

universe u v u' v' w

namespace FirstOrder.Language

open FirstOrder

section NamedVarOps

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

private lemma snoc_zero {α : Type*} (f : Fin 0 → α) (a : α) : Fin.snoc f a = ![a] := by
  funext ⟨i, hi⟩; obtain rfl : i = 0 := (by omega); simp [Fin.snoc]

private lemma subst_imp {α β : Type*} {n : ℕ} (φ ψ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ ⟹ ψ).subst σ = φ.subst σ ⟹ ψ.subst σ := rfl

private lemma term_subst_congr_varSet {α β : Type*} {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : Set.EqOn σ₁ σ₂ t.varSet) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var a => exact h (Set.mem_singleton a)
  | func f ts ih =>
    exact congrArg (Term.func f)
      (funext fun i ↦ ih i (h.mono (Set.subset_iUnion (fun j ↦ (ts j).varSet) i)))

private lemma mapTermRel_congr_varSetLeft {α β : Type*} {g : ℕ → ℕ} {n : ℕ}
    {ft₁ ft₂ : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k))}
    {h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1)}
    {φ : L.BoundedFormula α n}
    (ht : ∀ {k} (t : L.Term (α ⊕ Fin k)), t.varSetLeft ⊆ φ.freeVarSet → ft₁ k t = ft₂ k t) :
    φ.mapTermRel ft₁ (fun _ ↦ id) h = φ.mapTermRel ft₂ (fun _ ↦ id) h := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.mapTermRel]
    rw [ht t₁ (BoundedFormula.freeVarSet_equal _ _ ▸ Set.subset_union_left),
      ht t₂ (BoundedFormula.freeVarSet_equal _ _ ▸ Set.subset_union_right)]
  | rel R ts =>
    simp only [BoundedFormula.mapTermRel]
    exact congrArg (BoundedFormula.rel R) (funext fun i ↦ ht (ts i)
      (BoundedFormula.freeVarSet_rel R ts ▸ Set.subset_iUnion (fun j ↦ (ts j).varSetLeft) i))
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.mapTermRel]
    rw [ih₁ fun t h' ↦ ht t (h'.trans (BoundedFormula.freeVarSet_imp _ _ ▸ Set.subset_union_left)),
      ih₂ fun t h' ↦ ht t (h'.trans (BoundedFormula.freeVarSet_imp _ _ ▸ Set.subset_union_right))]
  | all _ ih =>
    rw [BoundedFormula.mapTermRel.eq_5, BoundedFormula.mapTermRel.eq_5]
    exact congrArg (BoundedFormula.all ∘ h _) (ih fun {k} t h' ↦ ht t h')

private lemma subst_congr_freeVarSet {α β : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    {σ₁ σ₂ : α → L.Term β} (h : Set.EqOn σ₁ σ₂ φ.freeVarSet) : φ.subst σ₁ = φ.subst σ₂ :=
  mapTermRel_congr_varSetLeft fun _ ht ↦ term_subst_congr_varSet fun x hx ↦ by
    rcases x with a | _ <;> [simp [h (ht (Term.mem_varSetLeft_iff.mpr hx))]; rfl]

private lemma relabel_congr_freeVarSet {α β : Type*} {m n : ℕ} {φ : L.BoundedFormula α n}
    {g₁ g₂ : α → β ⊕ Fin m} (h : Set.EqOn g₁ g₂ φ.freeVarSet) :
    BoundedFormula.relabel g₁ φ = BoundedFormula.relabel g₂ φ :=
  mapTermRel_congr_varSetLeft fun t ht ↦ by
    rw [Term.relabel_eq_subst, Term.relabel_eq_subst]; refine term_subst_congr_varSet fun x hx ↦ ?_
    rcases x with a | _ <;>
      [simp [BoundedFormula.relabelAux, h (ht (Term.mem_varSetLeft_iff.mpr hx))]; rfl]

private lemma subst_subst {α β γ : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (σ₁ : α → L.Term β)
    (σ₂ : β → L.Term γ) : (φ.subst σ₁).subst σ₂ = φ.subst (fun a ↦ (σ₁ a).subst σ₂) := by
  simp only [BoundedFormula.subst, BoundedFormula.mapTermRel_mapTermRel]; congr 1; funext k t
  rw [Function.comp_apply, Term.subst_subst]; congr 1; funext x
  rcases x with _ | _ <;> [simp [Term.subst_relabel, Term.relabel_subst, Function.comp_def]; rfl]

private lemma formula_relabel_eq_subst {α β : Type*} (f : α → β) (ψ : L.Formula α) :
    Formula.relabel f ψ = ψ.subst (Term.var ∘ f) := by
  have ht (k : ℕ) (t : L.Term (α ⊕ Fin k)) :
      t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ f : α → β ⊕ Fin 0) k) =
        (t.subst (Sum.elim (Term.relabel Sum.inl ∘ Term.var ∘ f) (Term.var ∘ Sum.inr))).relabel
          (Sum.map id (Fin.castLE (Nat.zero_add k).symm.le)) := by
    rw [Term.relabel_eq_subst, Term.relabel_subst]; congr 1; funext x
    rcases x with _ | j <;> [rfl; exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (Nat.zero_add j.1))]
  suffices ∀ {k} (θ : L.BoundedFormula α k), θ.relabel (Sum.inl ∘ f : α → β ⊕ Fin 0) =
      (θ.subst (Term.var ∘ f)).castLE (Nat.zero_add k).symm.le by
    simpa [Formula.relabel] using this ψ
  intro k θ; induction θ with
  | falsum => rfl
  | equal _ _ => simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.castLE,
      BoundedFormula.mapTermRel]; rw [ht, ht]
  | rel _ _ => simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.castLE,
      BoundedFormula.mapTermRel]; congr 1; funext i; exact ht _ _
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel_imp, subst_imp, BoundedFormula.castLE, ih₁, ih₂]
  | all _ ih => rw [BoundedFormula.relabel_all, ih]; rfl

private lemma relabel_relabel_formula {α β γ : Type*} {m₁ m₂ : ℕ} (h : α → β ⊕ Fin m₁)
    (g : β → γ ⊕ Fin m₂) (ψ : L.Formula α) :
    (BoundedFormula.relabel g (BoundedFormula.relabel h ψ)).castLE (Nat.add_assoc m₂ m₁ 0).le =
      BoundedFormula.relabel (BoundedFormula.relabelAux g m₁ ∘ h) ψ := by
  have haux (k : ℕ) (x : α ⊕ Fin k) :
      Sum.map id (Fin.castLE (by omega : m₂ + (m₁ + k) ≤ (m₂ + m₁) + k))
        (BoundedFormula.relabelAux g (m₁ + k) (BoundedFormula.relabelAux h k x)) =
      BoundedFormula.relabelAux (BoundedFormula.relabelAux g m₁ ∘ h) k x := by
    rcases x with a | _
    · dsimp only [Function.comp_apply, BoundedFormula.relabelAux, Sum.map_inl, id_eq]
      rcases ha : h a with b | _
      · rcases hb : g b with _ | _ <;> [simp [hb];
          (dsimp [Fin.castLE]; simp only [hb, Equiv.sumAssoc_apply_inl_inr, Sum.map_inr,
            finSumFinEquiv_apply_left]; exact congrArg Sum.inr (Fin.ext rfl))]
      · exact congrArg Sum.inr (Fin.ext (by simp))
    · dsimp [BoundedFormula.relabelAux]; exact congrArg Sum.inr (Fin.ext (by simp; omega))
  suffices ∀ {k : ℕ} (θ : L.BoundedFormula α k), (BoundedFormula.relabel g
      (BoundedFormula.relabel h θ)).castLE (by omega : m₂ + (m₁ + k) ≤ (m₂ + m₁) + k) =
      BoundedFormula.relabel (BoundedFormula.relabelAux g m₁ ∘ h) θ from this ψ
  intro k θ; induction θ with
  | falsum => rfl
  | equal _ _ | rel _ _ => simp [BoundedFormula.relabel, BoundedFormula.castLE,
      BoundedFormula.mapTermRel, Function.comp_def, Term.relabel_relabel, haux]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.relabel_imp, BoundedFormula.castLE] at *
                       rw [ih₁, ih₂]
  | all _ ih => rw [BoundedFormula.relabel_all, BoundedFormula.relabel_all, BoundedFormula.castLE,
      ih, BoundedFormula.relabel_all]

private lemma relabel_id_toFormula {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) :
    BoundedFormula.relabel (id : α ⊕ Fin n → α ⊕ Fin n) φ.toFormula = φ := by
  have hid0 (m : ℕ) (x : α ⊕ Fin m) :
      BoundedFormula.relabelAux (id : α ⊕ Fin m → α ⊕ Fin m) 0 (Sum.inl x) = x := by
    rcases x with _ | _ <;> [rfl; exact congrArg Sum.inr (Fin.ext rfl)]
  induction φ with
  | falsum => rfl
  | equal _ _ | rel _ _ =>
    simp only [BoundedFormula.toFormula, Term.equal, Term.bdEqual, Relations.formula,
      Relations.boundedFormula, BoundedFormula.relabel, BoundedFormula.mapTermRel,
      Term.relabel_relabel]
    simp [Function.comp_def, hid0, ← Function.id_def]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.toFormula, ih₁, ih₂]
  | @all m θ ih =>
    let h₁ : α ⊕ Fin (m + 1) → (α ⊕ Fin m) ⊕ Fin 1 :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm)
    simp only [BoundedFormula.toFormula]
    rw [BoundedFormula.relabel_all, ← BoundedFormula.castLE_rfl (n := m + 1) le_rfl
      (BoundedFormula.relabel id (BoundedFormula.relabel h₁ θ.toFormula)),
      relabel_relabel_formula (m₁ := 1) (m₂ := m) h₁ id θ.toFormula]
    have hc : BoundedFormula.relabelAux (id : α ⊕ Fin m → α ⊕ Fin m) 1 ∘ h₁ = id := by
      funext x; rcases x with _ | j <;> [rfl; skip]
      dsimp only [h₁, Function.comp_apply, Sum.elim_inr]
      rcases hj : finSumFinEquiv.symm j with i | i
      · exact congrArg Sum.inr
          ((congrArg finSumFinEquiv hj).symm.trans (finSumFinEquiv.apply_symm_apply j))
      · exact congrArg Sum.inr
          ((congrArg finSumFinEquiv hj).symm.trans (finSumFinEquiv.apply_symm_apply j))
    rw [hc, ih]

private lemma relabel_subst_comm {γ₁ γ₂ δ₁ δ₂ : Type*} {m k : ℕ} (h : γ₁ → δ₁ ⊕ Fin m)
    (h' : γ₂ → δ₂ ⊕ Fin m) (τ₁ : γ₁ → L.Term γ₂) (τ₂ : δ₁ → L.Term δ₂)
    (hc : ∀ a, (τ₁ a).relabel h' = Sum.elim (Term.relabel Sum.inl ∘ τ₂) (Term.var ∘ Sum.inr) (h a))
    (ψ : L.BoundedFormula γ₁ k) :
    BoundedFormula.relabel h' (ψ.subst τ₁) = (BoundedFormula.relabel h ψ).subst τ₂ := by
  have ht {r : ℕ} (t : L.Term (γ₁ ⊕ Fin r)) :
      (t.subst (Sum.elim (Term.relabel Sum.inl ∘ τ₁) (Term.var ∘ Sum.inr))).relabel
        (BoundedFormula.relabelAux h' r) =
      (t.relabel (BoundedFormula.relabelAux h r)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ τ₂) (Term.var ∘ Sum.inr)) := by
    rw [Term.relabel_subst, Term.subst_relabel]; congr 1; funext x
    rcases x with a | _ <;> [skip; rfl]
    have ha := congrArg (Term.relabel (Sum.map id (finSumFinEquiv : Fin m ⊕ Fin r ≃ Fin (m + r)) ∘
      Equiv.sumAssoc δ₂ (Fin m) (Fin r) ∘ Sum.inl)) (hc a)
    rw [Term.relabel_relabel] at ha
    refine (by simp [BoundedFormula.relabelAux, Term.relabel_relabel, Function.comp_def] :
      _ = _).trans (ha.trans ?_)
    rcases hEq : h a with _ | _ <;>
      simp [hEq, BoundedFormula.relabelAux, Term.relabel_relabel, Function.comp_def]
  induction ψ with
  | falsum => rfl
  | equal _ _ | rel _ _ => simp [BoundedFormula.subst, BoundedFormula.relabel,
      BoundedFormula.mapTermRel, ht]
  | imp _ _ ih₁ ih₂ => simp only [subst_imp, BoundedFormula.relabel_imp] at *; rw [ih₁, ih₂]
  | all θ ih =>
    rw [BoundedFormula.relabel_all]
    change BoundedFormula.relabel h' (θ.subst τ₁).all = ((BoundedFormula.relabel h θ).subst τ₂).all
    rw [BoundedFormula.relabel_all, ih]

private lemma toFormula_subst {α β : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ.subst σ).toFormula =
      φ.toFormula.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) := by
  induction φ with
  | falsum => rfl
  | equal _ _ | rel _ _ => simp [BoundedFormula.subst, BoundedFormula.mapTermRel, Term.equal,
      Term.bdEqual, Relations.formula, Relations.boundedFormula, Term.subst_relabel,
      Term.relabel_subst, Function.comp_def]
  | imp _ _ ih₁ ih₂ => simp only [subst_imp, BoundedFormula.toFormula] at *; rw [ih₁, ih₂]
  | all θ ih =>
    change (BoundedFormula.relabel _ (θ.subst σ).toFormula).all =
      ((BoundedFormula.relabel _ θ.toFormula).subst _).all
    rw [ih]; congr 1; refine relabel_subst_comm _ _ _ _ (fun x ↦ ?_) θ.toFormula
    rcases x with _ | j <;> [simp [Term.relabel_relabel, Function.comp_def];
      (dsimp only [Sum.elim_inr, Function.comp_apply]
       rcases hj : finSumFinEquiv.symm j with _ | _ <;> simp [hj])]

private lemma onBoundedFormula_relabel {α β : Type*} {m k : ℕ} (g : L →ᴸ L') (f : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α k) :
    g.onBoundedFormula (BoundedFormula.relabel f φ) =
      BoundedFormula.relabel f (g.onBoundedFormula φ) := by
  induction φ <;> simp_all [BoundedFormula.relabel, BoundedFormula.mapTermRel, Term.bdEqual,
    Relations.boundedFormula, Function.comp_def, LHom.onTerm_relabel]

private lemma onBoundedFormula_subst {α β : Type*} {k : ℕ} (g : L →ᴸ L') (φ : L.BoundedFormula α k)
    (σ : α → L.Term β) :
    g.onBoundedFormula (φ.subst σ) = (g.onBoundedFormula φ).subst (g.onTerm ∘ σ) := by
  have hsum (r : ℕ) : (fun a : α ⊕ Fin r ↦ g.onTerm
      (Sum.elim (fun x ↦ Term.relabel Sum.inl (σ x)) (fun x ↦ Term.var (Sum.inr x)) a)) =
    Sum.elim (fun x ↦ Term.relabel Sum.inl (g.onTerm (σ x))) (fun x ↦ Term.var (Sum.inr x)) := by
    funext x; rcases x with _ | _ <;> [exact g.onTerm_relabel _ _; rfl]
  induction φ with
  | falsum => rfl
  | equal _ _ | rel _ _ => simp [BoundedFormula.subst, BoundedFormula.mapTermRel, Term.bdEqual,
      Relations.boundedFormula, Function.comp_def, hsum]
  | imp _ _ ih₁ ih₂ => simp only [subst_imp, LHom.onBoundedFormula, ih₁, ih₂]
  | all _ ih => exact congrArg BoundedFormula.all ih

private lemma toFormula_onBoundedFormula {α : Type*} {n : ℕ} (g : L →ᴸ L')
    (φ : L.BoundedFormula α n) : (g.onBoundedFormula φ).toFormula = g.onFormula φ.toFormula := by
  induction φ <;> simp_all [LHom.onFormula, Term.equal, Term.bdEqual, Relations.formula,
    Relations.boundedFormula, Function.comp_def, ← LHom.onTerm_relabel, onBoundedFormula_relabel]

private lemma isAtomic_subst {α β : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic)
    (σ : α → L.Term β) : (φ.subst σ).IsAtomic := by
  rcases h with ⟨_, _⟩ | ⟨R, _⟩ <;> [exact .equal _ _; exact .rel R _]

private lemma isQF_subst {α β : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF)
    (σ : α → L.Term β) : (φ.subst σ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h => exact (isAtomic_subst h σ).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isAtomic_toFormula {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.toFormula.IsAtomic := by rcases h with ⟨_, _⟩ | ⟨R, _⟩ <;> [exact .equal _ _; exact .rel R _]

private lemma isQF_toFormula {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    φ.toFormula.IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h => exact (isAtomic_toFormula h).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Instantiates the bound variable `&0` of `φ : L.BoundedFormula ℕ 1` by `u : L.Term ℕ`. -/
@[expose] def substBound0 (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) : L.Formula ℕ :=
  φ.toFormula.subst (Sum.elim Term.var ![u])

theorem substBound0_def (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) :
    substBound0 φ u = φ.toFormula.subst (Sum.elim Term.var ![u]) := rfl

/-- Opens the bound variable `&0` of `φ : L.BoundedFormula ℕ 1` as the free variable `w : ℕ`. -/
@[expose] def openBound0 (w : ℕ) (φ : L.BoundedFormula ℕ 1) : L.Formula ℕ :=
  φ.toFormula.relabel (Sum.elim id ![w])

theorem openBound0_def (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    openBound0 w φ = φ.toFormula.relabel (Sum.elim id ![w]) := rfl

/-- Closes the free variable `w : ℕ` in `ψ : L.Formula ℕ` into bound slot `&0`. -/
@[expose] def closeBound0 (w : ℕ) (ψ : L.Formula ℕ) : L.BoundedFormula ℕ 1 :=
  BoundedFormula.relabel (fun x ↦ if x = w then Sum.inr 0 else Sum.inl x) ψ

theorem closeBound0_def (w : ℕ) (ψ : L.Formula ℕ) :
    closeBound0 w ψ = BoundedFormula.relabel (fun x ↦ if x = w then Sum.inr 0 else Sum.inl x) ψ :=
  rfl

/-- Substitutes `u : L.Term ℕ` for the single free variable `x : ℕ` in `ψ : L.Formula ℕ`. -/
@[expose] def substSingleVar (x : ℕ) (u : L.Term ℕ) (ψ : L.Formula ℕ) : L.Formula ℕ :=
  ψ.subst (Function.update Term.var x u)

theorem substSingleVar_def (x : ℕ) (u : L.Term ℕ) (ψ : L.Formula ℕ) :
    substSingleVar x u ψ = ψ.subst (Function.update Term.var x u) := rfl

theorem openBound0_eq_substBound0_var (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    openBound0 w φ = substBound0 φ (Term.var w) := by
  rw [openBound0, formula_relabel_eq_subst, substBound0]
  congr 1; funext z; rcases z with _ | i <;> [rfl; (rw [Subsingleton.elim i 0]; rfl)]

@[simp, grind =] theorem realize_substBound0 {M : Type w} [L.Structure M]
    (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) (v : ℕ → M) :
    (substBound0 φ u).Realize v ↔ φ.Realize v ![u.realize v] := by
  rw [Formula.Realize, substBound0, BoundedFormula.realize_subst, ← Formula.Realize,
    BoundedFormula.realize_toFormula]
  rw [show ((fun a ↦ (Sum.elim Term.var ![u] a).realize v) ∘ Sum.inr) = ![u.realize v] from
    funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl]; rfl

@[simp, grind =] theorem realize_openBound0 {M : Type w} [L.Structure M] (w : ℕ)
    (φ : L.BoundedFormula ℕ 1) (v : ℕ → M) :
    (openBound0 w φ).Realize v ↔ φ.Realize v ![v w] := by
  rw [openBound0_eq_substBound0_var, realize_substBound0, Term.realize_var]

@[simp, grind =] theorem realize_closeBound0 {M : Type w} [L.Structure M] (w : ℕ)
    (ψ : L.Formula ℕ) (v : ℕ → M) (xs : Fin 1 → M) :
    (closeBound0 w ψ).Realize v xs ↔ ψ.Realize (Function.update v w (xs 0)) := by
  rw [closeBound0, BoundedFormula.realize_relabel, Formula.Realize]
  have hfn : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ fun x ↦ if x = w then Sum.inr 0 else Sum.inl x) =
      Function.update v w (xs 0) :=
    funext fun x ↦ by by_cases hx : x = w <;> simp [hx]
  rw [hfn]
  exact iff_of_eq (congrArg (BoundedFormula.Realize ψ _) (Subsingleton.elim _ _))

@[simp, grind =] theorem realize_substSingleVar {M : Type w} [L.Structure M] (x : ℕ)
    (u : L.Term ℕ) (ψ : L.Formula ℕ) (v : ℕ → M) :
    (substSingleVar x u ψ).Realize v ↔ ψ.Realize (Function.update v x (u.realize v)) := by
  rw [Formula.Realize, Formula.Realize, substSingleVar, BoundedFormula.realize_subst]
  have hfn : (fun a ↦ (Function.update Term.var x u a).realize v) =
      Function.update v x (u.realize v) :=
    funext fun y ↦ by by_cases hy : y = x <;> simp [hy]
  rw [hfn]

@[simp, grind =] theorem substSingleVar_equal (x : ℕ) (u t₁ t₂ : L.Term ℕ) :
    substSingleVar x u (t₁.equal t₂) = (t₁.subst (Function.update Term.var x u)).equal
      (t₂.subst (Function.update Term.var x u)) := by
  simp [substSingleVar, Term.equal, Term.bdEqual, BoundedFormula.subst, BoundedFormula.mapTermRel,
    Term.subst_relabel, Term.relabel_subst, Function.comp_def]

theorem BoundedFormula.IsAtomic.substBound0 {φ : L.BoundedFormula ℕ 1} (h : φ.IsAtomic)
    (u : L.Term ℕ) : (FirstOrder.Language.substBound0 φ u).IsAtomic :=
  isAtomic_subst (isAtomic_toFormula h) _

theorem BoundedFormula.IsQF.substBound0 {φ : L.BoundedFormula ℕ 1} (h : φ.IsQF) (u : L.Term ℕ) :
    (FirstOrder.Language.substBound0 φ u).IsQF := isQF_subst (isQF_toFormula h) _

theorem BoundedFormula.IsAtomic.openBound0 {φ : L.BoundedFormula ℕ 1} (h : φ.IsAtomic) (w : ℕ) :
    (FirstOrder.Language.openBound0 w φ).IsAtomic := (isAtomic_toFormula h).relabel _

theorem BoundedFormula.IsQF.openBound0 {φ : L.BoundedFormula ℕ 1} (h : φ.IsQF) (w : ℕ) :
    (FirstOrder.Language.openBound0 w φ).IsQF := (isQF_toFormula h).relabel _

theorem BoundedFormula.IsAtomic.closeBound0 {ψ : L.Formula ℕ} (h : ψ.IsAtomic) (w : ℕ) :
    (FirstOrder.Language.closeBound0 w ψ).IsAtomic := h.relabel _

theorem BoundedFormula.IsQF.closeBound0 {ψ : L.Formula ℕ} (h : ψ.IsQF) (w : ℕ) :
    (FirstOrder.Language.closeBound0 w ψ).IsQF := h.relabel _

theorem BoundedFormula.IsAtomic.substSingleVar {ψ : L.Formula ℕ} (h : ψ.IsAtomic) (x : ℕ)
    (u : L.Term ℕ) : (FirstOrder.Language.substSingleVar x u ψ).IsAtomic := isAtomic_subst h _

theorem BoundedFormula.IsQF.substSingleVar {ψ : L.Formula ℕ} (h : ψ.IsQF) (x : ℕ) (u : L.Term ℕ) :
    (FirstOrder.Language.substSingleVar x u ψ).IsQF := isQF_subst h _

theorem freeVarSet_substBound0_subset (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) :
    (substBound0 φ u).freeVarSet ⊆ φ.freeVarSet ∪ u.varSet := by
  intro y hy; simp only [substBound0, BoundedFormula.freeVarSet_subst, Set.mem_iUnion,
    exists_prop] at hy; rcases hy with ⟨z | i, hz, hy⟩
  · have hz' : z ∈ φ.freeVarSet := by rw [← φ.preimage_inl_freeVarSet_toFormula]; exact hz
    simp only [Sum.elim_inl, Term.varSet_var, Set.mem_singleton_iff] at hy
    exact Set.mem_union_left _ (hy ▸ hz')
  · rw [Subsingleton.elim i 0] at hy; exact Set.mem_union_right _ hy

theorem freeVarSet_openBound0_subset (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    (openBound0 w φ).freeVarSet ⊆ insert w φ.freeVarSet := by
  rw [openBound0_eq_substBound0_var]; intro y hy
  rcases freeVarSet_substBound0_subset φ (Term.var w) hy with hy | hy
  · exact Set.mem_insert_of_mem w hy
  · simp only [Term.varSet_var, Set.mem_singleton_iff] at hy; exact hy ▸ Set.mem_insert _ _

@[simp, grind =] theorem freeVarSet_closeBound0 (w : ℕ) (ψ : L.Formula ℕ) :
    (closeBound0 w ψ).freeVarSet = ψ.freeVarSet \ {w} := by
  ext y; simp only [closeBound0, BoundedFormula.freeVarSet_relabel, Set.mem_preimage,
    Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, _, _⟩ ↦ by by_cases hxw : x = w <;> simp_all,
    fun ⟨hy, hne⟩ ↦ ⟨y, hy, by simp [hne]⟩⟩

theorem freeVarSet_substSingleVar_subset (x : ℕ) (u : L.Term ℕ) (ψ : L.Formula ℕ) :
    (substSingleVar x u ψ).freeVarSet ⊆ (ψ.freeVarSet \ {x}) ∪ u.varSet := by
  intro y hy; simp only [substSingleVar, BoundedFormula.freeVarSet_subst, Set.mem_iUnion,
    exists_prop] at hy; rcases hy with ⟨z, hz, hy⟩; by_cases hzx : z = x
  · subst hzx; simp only [Function.update_self] at hy; exact Set.mem_union_right _ hy
  · simp only [Function.update_of_ne hzx, Term.varSet_var, Set.mem_singleton_iff] at hy
    exact Set.mem_union_left _ ⟨hy ▸ hz, hy ▸ hzx⟩

theorem functionsIn_substBound0_subset (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) :
    (substBound0 φ u).functionsIn ⊆ φ.functionsIn ∪ u.functionsIn := by
  intro s hs; simp only [substBound0, BoundedFormula.functionsIn_subst,
    BoundedFormula.functionsIn_toFormula, Set.mem_union, Set.mem_iUnion, exists_prop] at hs
  rcases hs with hs | ⟨_ | i, _, hs⟩ <;> [exact Set.mem_union_left _ hs; simp at hs;
    (rw [Subsingleton.elim i 0] at hs; exact Set.mem_union_right _ hs)]

@[simp, grind =] theorem functionsIn_openBound0 (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    (openBound0 w φ).functionsIn = φ.functionsIn := by simp [openBound0, Formula.relabel]

@[simp, grind =] theorem functionsIn_closeBound0 (w : ℕ) (ψ : L.Formula ℕ) :
    (closeBound0 w ψ).functionsIn = ψ.functionsIn := by simp [closeBound0]

theorem functionsIn_substSingleVar_subset (x : ℕ) (u : L.Term ℕ) (ψ : L.Formula ℕ) :
    (substSingleVar x u ψ).functionsIn ⊆ ψ.functionsIn ∪ u.functionsIn := by
  intro s hs; simp only [substSingleVar, BoundedFormula.functionsIn_subst, Set.mem_union,
    Set.mem_iUnion, exists_prop] at hs; rcases hs with hs | ⟨z, _, hs⟩
  · exact Set.mem_union_left _ hs
  · by_cases hzx : z = x <;> [exact Set.mem_union_right _ (by simpa [hzx] using hs);
      simp [Function.update_of_ne hzx] at hs]

@[simp, grind =] theorem relationsIn_substBound0 (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) :
    (substBound0 φ u).relationsIn = φ.relationsIn := by simp [substBound0]

@[simp, grind =] theorem relationsIn_openBound0 (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    (openBound0 w φ).relationsIn = φ.relationsIn := by simp [openBound0, Formula.relabel]

@[simp, grind =] theorem relationsIn_closeBound0 (w : ℕ) (ψ : L.Formula ℕ) :
    (closeBound0 w ψ).relationsIn = ψ.relationsIn := by simp [closeBound0]

@[simp, grind =] theorem relationsIn_substSingleVar (x : ℕ) (u : L.Term ℕ) (ψ : L.Formula ℕ) :
    (substSingleVar x u ψ).relationsIn = ψ.relationsIn := by simp [substSingleVar]

/-- Closing `openBound0 w φ` at `w` recovers `φ` whenever `w ∉ φ.freeVarSet`. -/
theorem closeBound0_openBound0 {w : ℕ} {φ : L.BoundedFormula ℕ 1} (hw : w ∉ φ.freeVarSet) :
    closeBound0 w (openBound0 w φ) = φ := by
  let g : ℕ → ℕ ⊕ Fin 1 := fun x ↦ if x = w then Sum.inr 0 else Sum.inl x
  let h : ℕ ⊕ Fin 1 → ℕ ⊕ Fin 0 := Sum.inl ∘ Sum.elim id ![w]
  rw [closeBound0, openBound0, Formula.relabel]
  change BoundedFormula.relabel g (BoundedFormula.relabel h φ.toFormula) = φ
  rw [← BoundedFormula.castLE_rfl (n := 1) le_rfl
    (BoundedFormula.relabel g (BoundedFormula.relabel h φ.toFormula)),
    relabel_relabel_formula (m₁ := 0) (m₂ := 1) h g φ.toFormula]
  refine (relabel_congr_freeVarSet fun z hz ↦ ?_).trans (relabel_id_toFormula φ)
  rcases z with x | i
  · simp [g, h, BoundedFormula.relabelAux, show x ≠ w from fun hx ↦ hw
      (by rw [← φ.preimage_inl_freeVarSet_toFormula]; exact hx ▸ hz)]
  · rw [Subsingleton.elim i 0]
    simp [g, h, BoundedFormula.relabelAux, Equiv.sumAssoc]; rfl

/-- Substituting `u` for a fresh `w ∉ φ.freeVarSet` in `openBound0 w φ` yields `substBound0 φ u`. -/
theorem subst_update_openBound0 {w : ℕ} {φ : L.BoundedFormula ℕ 1} (hw : w ∉ φ.freeVarSet)
    (u : L.Term ℕ) : (openBound0 w φ).subst (Function.update Term.var w u) = substBound0 φ u := by
  rw [openBound0_eq_substBound0_var, substBound0, substBound0, subst_subst]
  refine subst_congr_freeVarSet fun z hz ↦ ?_
  rcases z with x | i <;> [simp [show x ≠ w from fun h ↦ hw
    (by rw [← φ.preimage_inl_freeVarSet_toFormula]; exact h ▸ hz)];
    (rw [Subsingleton.elim i 0]; simp)]

theorem substSingleVar_openBound0 {w : ℕ} {φ : L.BoundedFormula ℕ 1} (hw : w ∉ φ.freeVarSet)
    (u : L.Term ℕ) : substSingleVar w u (openBound0 w φ) = substBound0 φ u :=
  subst_update_openBound0 hw u

theorem subst_substBound0 (φ : L.BoundedFormula ℕ 1) (u : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (substBound0 φ u).subst σ = substBound0 (φ.subst σ) (u.subst σ) := by
  rw [substBound0, substBound0, toFormula_subst, subst_subst, subst_subst]
  congr 1; funext z; rcases z with _ | i <;>
    [simp [Term.subst_relabel, Function.comp_def, Term.subst_var];
      (rw [Subsingleton.elim i 0]; rfl)]

private lemma subst_openBound0_fresh {β : ℕ} {φ : L.BoundedFormula ℕ 1} (hβ : β ∉ φ.freeVarSet)
    (σ : ℕ → L.Term ℕ) (γ : ℕ) :
    (openBound0 β φ).subst (Function.update σ β (Term.var γ)) = openBound0 γ (φ.subst σ) := by
  rw [openBound0_eq_substBound0_var, openBound0_eq_substBound0_var, subst_substBound0,
    subst_congr_freeVarSet fun x hx ↦ Function.update_of_ne (fun h : x = β ↦ hβ (h ▸ hx)) _ _]; simp

@[simp] theorem LHom.onFormula_substBound0 (g : L →ᴸ L') (φ : L.BoundedFormula ℕ 1)
    (u : L.Term ℕ) :
    g.onFormula (substBound0 φ u) = substBound0 (g.onBoundedFormula φ) (g.onTerm u) := by
  rw [substBound0, substBound0, toFormula_onBoundedFormula, LHom.onFormula, onBoundedFormula_subst]
  congr 1; funext z; rcases z with _ | i <;> [rfl; (rw [Subsingleton.elim i 0]; rfl)]

@[simp] theorem LHom.onFormula_openBound0 (g : L →ᴸ L') (w : ℕ) (φ : L.BoundedFormula ℕ 1) :
    g.onFormula (openBound0 w φ) = openBound0 w (g.onBoundedFormula φ) := by
  rw [openBound0_eq_substBound0_var, openBound0_eq_substBound0_var, g.onFormula_substBound0]; rfl

@[simp] theorem LHom.onBoundedFormula_closeBound0 (g : L →ᴸ L') (w : ℕ) (ψ : L.Formula ℕ) :
    g.onBoundedFormula (closeBound0 w ψ) = closeBound0 w (g.onFormula ψ) :=
  onBoundedFormula_relabel (m := 1) g (fun x ↦ if x = w then Sum.inr 0 else Sum.inl x) ψ

@[simp] theorem LHom.onFormula_substSingleVar (g : L →ᴸ L') (x : ℕ) (u : L.Term ℕ)
    (ψ : L.Formula ℕ) :
    g.onFormula (substSingleVar x u ψ) = substSingleVar x (g.onTerm u) (g.onFormula ψ) := by
  rw [substSingleVar, substSingleVar, LHom.onFormula, onBoundedFormula_subst]
  congr 1; funext y; by_cases hy : y = x <;> simp [hy, Function.update]

end NamedVarOps

section Calculus

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- The set of free variables occurring in a sequent $\Gamma \Rightarrow \Delta$. -/
@[expose] def sequentFreeVars (Γ Δ : List (L.Formula ℕ)) : Set ℕ :=
  (⋃ φ ∈ Γ, φ.freeVarSet) ∪ (⋃ ψ ∈ Δ, ψ.freeVarSet)

theorem sequentFreeVars_def (Γ Δ : List (L.Formula ℕ)) :
    sequentFreeVars Γ Δ = (⋃ φ ∈ Γ, φ.freeVarSet) ∪ (⋃ ψ ∈ Δ, ψ.freeVarSet) := rfl

@[simp, grind =] theorem mem_sequentFreeVars_iff {Γ Δ : List (L.Formula ℕ)} {x : ℕ} :
    x ∈ sequentFreeVars Γ Δ ↔
      (∃ φ ∈ Γ, x ∈ φ.freeVarSet) ∨ (∃ ψ ∈ Δ, x ∈ ψ.freeVarSet) := by simp [sequentFreeVars]

@[simp, grind =] theorem sequentFreeVars_cons_left (φ : L.Formula ℕ) (Γ Δ : List (L.Formula ℕ)) :
    sequentFreeVars (φ :: Γ) Δ = φ.freeVarSet ∪ sequentFreeVars Γ Δ := by ext x; simp [or_assoc]

@[simp, grind =] theorem sequentFreeVars_cons_right (Γ : List (L.Formula ℕ)) (ψ : L.Formula ℕ)
    (Δ : List (L.Formula ℕ)) : sequentFreeVars Γ (ψ :: Δ) = ψ.freeVarSet ∪ sequentFreeVars Γ Δ := by
  ext x; simp [sequentFreeVars, or_left_comm]

theorem finite_sequentFreeVars (Γ Δ : List (L.Formula ℕ)) : (sequentFreeVars Γ Δ).Finite :=
  (Γ.finite_toSet.biUnion fun φ _ ↦ φ.finite_freeVarSet).union
    (Δ.finite_toSet.biUnion fun ψ _ ↦ ψ.finite_freeVarSet)

private noncomputable def freshVarFor (s : Set ℕ) (hs : s.Finite) : ℕ := hs.toFinset.sup id + 1

private lemma freshVarFor_notMem (s : Set ℕ) (hs : s.Finite) : freshVarFor s hs ∉ s := fun hm ↦ by
  have hle : id (freshVarFor s hs) ≤ hs.toFinset.sup id := Finset.le_sup (hs.mem_toFinset.mpr hm)
  dsimp [freshVarFor] at hle; omega

/-- Semantic validity of a classical sequent $\Gamma \Rightarrow \Delta$ over all nonempty
$\mathcal{L}$-structures $M$ and valuations $v : \mathbb{N} \to M$. -/
@[expose] def SequentValid (Γ Δ : List (L.Formula ℕ)) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] (v : ℕ → M),
    (∀ φ ∈ Γ, φ.Realize v) → ∃ ψ ∈ Δ, ψ.Realize v

theorem sequentValid_def (Γ Δ : List (L.Formula ℕ)) :
    SequentValid Γ Δ = ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] (v : ℕ → M),
      (∀ φ ∈ Γ, φ.Realize v) → ∃ ψ ∈ Δ, ψ.Realize v := rfl

private lemma realize_sequentFormula {M : Type*} [L.Structure M] (Γ Δ : List (L.Formula ℕ))
    (v : ℕ → M) : Formula.Realize (Γ.foldr BoundedFormula.imp (Δ.foldr (· ⊔ ·) ⊥)) v ↔
      ((∀ φ ∈ Γ, φ.Realize v) → ∃ ψ ∈ Δ, ψ.Realize v) := by
  induction Γ with
  | nil => induction Δ with
    | nil => simp [Formula.Realize]
    | cons ψ Δ ihΔ =>
      change (ψ ⊔ Δ.foldr (· ⊔ ·) ⊥).Realize v ↔ _
      rw [Formula.Realize, BoundedFormula.realize_sup]
      simp only [Formula.Realize, List.mem_cons, exists_eq_or_imp, List.not_mem_nil,
        false_imp_iff, forall_const] at ihΔ ⊢
      exact or_congr_right ihΔ
  | cons _ _ ih =>
    simp only [List.foldr_cons, Formula.Realize, BoundedFormula.realize_imp, List.forall_mem_cons,
      and_imp] at ih ⊢; exact imp_congr_right fun _ ↦ ih

/-- Universe-polymorphic semantic elimination for `SequentValid` into `M : Type w`. -/
theorem SequentValid.realize {Γ Δ : List (L.Formula ℕ)} (h : SequentValid Γ Δ) {M : Type w}
    [Nonempty M] [L.Structure M] (v : ℕ → M) (hΓ : ∀ φ ∈ Γ, φ.Realize v) :
    ∃ ψ ∈ Δ, ψ.Realize v := by
  have hmod : (∅ : L.Theory) ⊨ᵇ (Γ.foldr BoundedFormula.imp (Δ.foldr (· ⊔ ·) ⊥)) :=
    Theory.models_formula_iff.mpr fun N u ↦
      have _ : Nonempty N := N.nonempty'; (realize_sequentFormula Γ Δ u).mpr (h N.Carrier u)
  exact (realize_sequentFormula Γ Δ v).mp (hmod.realize_formula M) hΓ

/-- Derivation trees in Gentzen's classical first-order sequent calculus with equality
$\mathbf{G1c}^{=}$ over `L.Formula ℕ`. -/
inductive G1cEqDeriv {L : Language.{u, v}} :
    List (L.Formula ℕ) → List (L.Formula ℕ) → Type (max u v)
  | ax (φ : L.Formula ℕ) : G1cEqDeriv [φ] [φ]
  | botL : G1cEqDeriv [⊥] []
  | eqRefl (t : L.Term ℕ) : G1cEqDeriv [] [t.equal t]
  | eqSubstL (x : ℕ) (t s : L.Term ℕ) (A : L.Formula ℕ) (hA : A.IsAtomic) {Γ Δ} :
      G1cEqDeriv (substSingleVar x s A :: Γ) Δ →
        G1cEqDeriv (t.equal s :: substSingleVar x t A :: Γ) Δ
  | weakL (φ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv Γ Δ → G1cEqDeriv (φ :: Γ) Δ
  | weakR (φ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv Γ Δ → G1cEqDeriv Γ (φ :: Δ)
  | contrL (φ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv (φ :: φ :: Γ) Δ → G1cEqDeriv (φ :: Γ) Δ
  | contrR (φ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv Γ (φ :: φ :: Δ) → G1cEqDeriv Γ (φ :: Δ)
  | exchL (Γ₁ : List (L.Formula ℕ)) (φ ψ : L.Formula ℕ) (Γ₂ Δ : List (L.Formula ℕ)) :
      G1cEqDeriv (Γ₁ ++ φ :: ψ :: Γ₂) Δ → G1cEqDeriv (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR (Γ Δ₁ : List (L.Formula ℕ)) (φ ψ : L.Formula ℕ) (Δ₂ : List (L.Formula ℕ)) :
      G1cEqDeriv Γ (Δ₁ ++ φ :: ψ :: Δ₂) → G1cEqDeriv Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | impL (φ ψ : L.Formula ℕ) {Γ Δ} :
      G1cEqDeriv Γ (φ :: Δ) → G1cEqDeriv (ψ :: Γ) Δ → G1cEqDeriv ((φ ⟹ ψ) :: Γ) Δ
  | impR (φ ψ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv (φ :: Γ) (ψ :: Δ) → G1cEqDeriv Γ ((φ ⟹ ψ) :: Δ)
  | allL (A : L.BoundedFormula ℕ 1) (t : L.Term ℕ) {Γ Δ} :
      G1cEqDeriv (substBound0 A t :: Γ) Δ → G1cEqDeriv (A.all :: Γ) Δ
  | allR (A : L.BoundedFormula ℕ 1) (α : ℕ) {Γ Δ} (hα : α ∉ sequentFreeVars Γ (A.all :: Δ)) :
      G1cEqDeriv Γ (openBound0 α A :: Δ) → G1cEqDeriv Γ (A.all :: Δ)
  | cutEq (t s : L.Term ℕ) {Γ Δ} :
      G1cEqDeriv Γ (t.equal s :: Δ) → G1cEqDeriv (t.equal s :: Γ) Δ → G1cEqDeriv Γ Δ
  | cut (φ : L.Formula ℕ) {Γ Δ} : G1cEqDeriv Γ (φ :: Δ) → G1cEqDeriv (φ :: Γ) Δ → G1cEqDeriv Γ Δ

namespace G1cEqDeriv

/-- A $\mathbf{G1c}^{=}$-derivation is essential-cut-free when `cut` is absent (`cutEq` allowed). -/
@[expose, simp] def IsEssentialCutFree : ∀ {Γ Δ : List (L.Formula ℕ)}, G1cEqDeriv Γ Δ → Prop
  | _, _, .ax _ | _, _, .botL | _, _, .eqRefl _ => True
  | _, _, .eqSubstL _ _ _ _ _ d | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d
  | _, _, .contrR _ d | _, _, .exchL _ _ _ _ _ d | _, _, .exchR _ _ _ _ _ d | _, _, .impR _ _ d
  | _, _, .allL _ _ d | _, _, .allR _ _ _ d => d.IsEssentialCutFree
  | _, _, .impL _ _ d₁ d₂ | _, _, .cutEq _ _ d₁ d₂ => d₁.IsEssentialCutFree ∧ d₂.IsEssentialCutFree
  | _, _, .cut _ _ _ => False

/-- A $\mathbf{G1c}^{=}$-derivation has atomic initial sequents when every `ax φ` is atomic. -/
@[expose, simp] def IsAtomicInitial : ∀ {Γ Δ : List (L.Formula ℕ)}, G1cEqDeriv Γ Δ → Prop
  | _, _, .ax φ => φ.IsAtomic
  | _, _, .botL | _, _, .eqRefl _ => True
  | _, _, .eqSubstL _ _ _ _ _ d | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d
  | _, _, .contrR _ d | _, _, .exchL _ _ _ _ _ d | _, _, .exchR _ _ _ _ _ d | _, _, .impR _ _ d
  | _, _, .allL _ _ d | _, _, .allR _ _ _ d => d.IsAtomicInitial
  | _, _, .impL _ _ d₁ d₂ | _, _, .cutEq _ _ d₁ d₂ | _, _, .cut _ d₁ d₂ =>
      d₁.IsAtomicInitial ∧ d₂.IsAtomicInitial

/-- Number of strong quantifier inferences (`allR`, including derived `exL`) in a derivation. -/
@[expose, simp] def sqi : ∀ {Γ Δ : List (L.Formula ℕ)}, G1cEqDeriv Γ Δ → ℕ
  | _, _, .ax _ | _, _, .botL | _, _, .eqRefl _ => 0
  | _, _, .eqSubstL _ _ _ _ _ d | _, _, .weakL _ d | _, _, .weakR _ d | _, _, .contrL _ d
  | _, _, .contrR _ d | _, _, .exchL _ _ _ _ _ d | _, _, .exchR _ _ _ _ _ d | _, _, .impR _ _ d
  | _, _, .allL _ _ d => d.sqi
  | _, _, .allR _ _ _ d => d.sqi + 1
  | _, _, .impL _ _ d₁ d₂ | _, _, .cutEq _ _ d₁ d₂ | _, _, .cut _ d₁ d₂ => d₁.sqi + d₂.sqi

private def castL {L₀ : Language} {Γ₁ Γ₂ Δ : List (L₀.Formula ℕ)} (d : G1cEqDeriv Γ₁ Δ)
    (h : Γ₁ = Γ₂) : G1cEqDeriv Γ₂ Δ := h ▸ d

private def castR {L₀ : Language} {Γ Δ₁ Δ₂ : List (L₀.Formula ℕ)} (d : G1cEqDeriv Γ Δ₁)
    (h : Δ₁ = Δ₂) : G1cEqDeriv Γ Δ₂ := h ▸ d

@[simp] private lemma ecf_castL {L₀ : Language} {Γ₁ Γ₂ Δ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ₁ Δ) (h : Γ₁ = Γ₂) :
    (d.castL h).IsEssentialCutFree ↔ d.IsEssentialCutFree := by subst h; rfl

@[simp] private lemma ai_castL {L₀ : Language} {Γ₁ Γ₂ Δ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ₁ Δ) (h : Γ₁ = Γ₂) :
    (d.castL h).IsAtomicInitial ↔ d.IsAtomicInitial := by subst h; rfl

@[simp] private lemma sqi_castL {L₀ : Language} {Γ₁ Γ₂ Δ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ₁ Δ) (h : Γ₁ = Γ₂) : (d.castL h).sqi = d.sqi := by subst h; rfl

@[simp] private lemma ecf_castR {L₀ : Language} {Γ Δ₁ Δ₂ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ₁) (h : Δ₁ = Δ₂) :
    (d.castR h).IsEssentialCutFree ↔ d.IsEssentialCutFree := by subst h; rfl

@[simp] private lemma ai_castR {L₀ : Language} {Γ Δ₁ Δ₂ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ₁) (h : Δ₁ = Δ₂) :
    (d.castR h).IsAtomicInitial ↔ d.IsAtomicInitial := by subst h; rfl

@[simp] private lemma sqi_castR {L₀ : Language} {Γ Δ₁ Δ₂ : List (L₀.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ₁) (h : Δ₁ = Δ₂) : (d.castR h).sqi = d.sqi := by subst h; rfl

private def SameMeta {Γ₁ Δ₁ Γ₂ Δ₂ : List (L.Formula ℕ)} (d₁ : G1cEqDeriv Γ₁ Δ₁)
    (d₂ : G1cEqDeriv Γ₂ Δ₂) : Prop :=
  (d₁.IsEssentialCutFree ↔ d₂.IsEssentialCutFree) ∧
    (d₁.IsAtomicInitial ↔ d₂.IsAtomicInitial) ∧ d₁.sqi = d₂.sqi

private abbrev DerivWith (Γ' Δ' : List (L.Formula ℕ)) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ) := { d' : G1cEqDeriv Γ' Δ' // SameMeta d' d }

private def DerivWith.castL {Γ₁ Γ₂ Δ' Γ Δ : List (L.Formula ℕ)} {d : G1cEqDeriv Γ Δ}
    (w : DerivWith Γ₁ Δ' d) (h : Γ₁ = Γ₂) : DerivWith Γ₂ Δ' d :=
  ⟨w.1.castL h, by subst h; exact w.2⟩

private def DerivWith.castR {Γ' Δ₁ Δ₂ Γ Δ : List (L.Formula ℕ)} {d : G1cEqDeriv Γ Δ}
    (w : DerivWith Γ' Δ₁ d) (h : Δ₁ = Δ₂) : DerivWith Γ' Δ₂ d :=
  ⟨w.1.castR h, by subst h; exact w.2⟩

private def pushL (φ : L.Formula ℕ) : ∀ (Γ₀ Γ₁ Γ₂ : List (L.Formula ℕ)) {Δ Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith (Γ₀ ++ φ :: (Γ₁ ++ Γ₂)) Δ d₀ → DerivWith (Γ₀ ++ (Γ₁ ++ φ :: Γ₂)) Δ d₀
  | _, [], _, _, _, _, _, w => w
  | Γ₀, ψ :: Γ₁, Γ₂, Δ, _, _, _, w => (pushL φ (Γ₀ ++ [ψ]) Γ₁ Γ₂
      ⟨(w.1.exchL Γ₀ φ ψ (Γ₁ ++ Γ₂) Δ).castL (by simp), by simpa [SameMeta] using w.2⟩).castL
      (by simp)

private def pullL (φ : L.Formula ℕ) : ∀ (Γ₀ Γ₁ Γ₂ : List (L.Formula ℕ)) {Δ Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith (Γ₀ ++ (Γ₁ ++ φ :: Γ₂)) Δ d₀ → DerivWith (Γ₀ ++ φ :: (Γ₁ ++ Γ₂)) Δ d₀
  | _, [], _, _, _, _, _, w => w
  | Γ₀, ψ :: Γ₁, Γ₂, Δ, _, _, _, w =>
    let u : DerivWith (Γ₀ ++ ψ :: φ :: (Γ₁ ++ Γ₂)) Δ _ :=
      (pullL φ (Γ₀ ++ [ψ]) Γ₁ Γ₂ (w.castL (by simp))).castL (by simp)
    ⟨G1cEqDeriv.exchL Γ₀ ψ φ (Γ₁ ++ Γ₂) Δ u.1, by simpa [SameMeta] using u.2⟩

private def pushR (φ : L.Formula ℕ) : ∀ (Γ Δ₀ Δ₁ Δ₂ : List (L.Formula ℕ)) {Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith Γ (Δ₀ ++ φ :: (Δ₁ ++ Δ₂)) d₀ → DerivWith Γ (Δ₀ ++ (Δ₁ ++ φ :: Δ₂)) d₀
  | _, _, [], _, _, _, _, w => w
  | Γ, Δ₀, ψ :: Δ₁, Δ₂, _, _, _, w => (pushR φ Γ (Δ₀ ++ [ψ]) Δ₁ Δ₂
      ⟨(w.1.exchR Γ Δ₀ φ ψ (Δ₁ ++ Δ₂)).castR (by simp), by simpa [SameMeta] using w.2⟩).castR
      (by simp)

private def pullR (φ : L.Formula ℕ) : ∀ (Γ Δ₀ Δ₁ Δ₂ : List (L.Formula ℕ)) {Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith Γ (Δ₀ ++ (Δ₁ ++ φ :: Δ₂)) d₀ → DerivWith Γ (Δ₀ ++ φ :: (Δ₁ ++ Δ₂)) d₀
  | _, _, [], _, _, _, _, w => w
  | Γ, Δ₀, ψ :: Δ₁, Δ₂, _, _, _, w =>
    let u : DerivWith Γ (Δ₀ ++ ψ :: φ :: (Δ₁ ++ Δ₂)) _ :=
      (pullR φ Γ (Δ₀ ++ [ψ]) Δ₁ Δ₂ (w.castR (by simp))).castR (by simp)
    ⟨G1cEqDeriv.exchR Γ Δ₀ ψ φ (Δ₁ ++ Δ₂) u.1, by simpa [SameMeta] using u.2⟩

private noncomputable def splitAtMem {φ : L.Formula ℕ} : ∀ (Γ : List (L.Formula ℕ)), φ ∈ Γ →
    Σ' (Γ₁ Γ₂ : List (L.Formula ℕ)), Γ = Γ₁ ++ φ :: Γ₂
  | [], h => nomatch h
  | ψ :: Γ, h => by
    classical
    exact if hφ : φ = ψ then ⟨[], Γ, congrArg (· :: Γ) hφ.symm⟩
      else let ⟨Γ₁, Γ₂, hEq⟩ := splitAtMem Γ (List.mem_of_ne_of_mem hφ h)
        ⟨ψ :: Γ₁, Γ₂, congrArg (ψ :: ·) hEq⟩

private def wkAppL : ∀ (Γ₁ : List (L.Formula ℕ)) {Γ₀ Δ Γ₀' Δ₀'} {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith Γ₀ Δ d₀ → DerivWith (Γ₀ ++ Γ₁) Δ d₀
  | [], _, _, _, _, _, w => w.castL (List.append_nil _).symm
  | φ :: Γ₁, Γ₀, _, _, _, _, w =>
    pushL φ [] Γ₀ Γ₁ ⟨(wkAppL Γ₁ w).1.weakL φ, by simpa [SameMeta] using (wkAppL Γ₁ w).2⟩

private def wkAppR : ∀ (Δ₁ : List (L.Formula ℕ)) {Γ Δ₀ Γ₀' Δ₀'} {d₀ : G1cEqDeriv Γ₀' Δ₀'},
    DerivWith Γ Δ₀ d₀ → DerivWith Γ (Δ₀ ++ Δ₁) d₀
  | [], _, _, _, _, _, w => w.castR (List.append_nil _).symm
  | ψ :: Δ₁, Γ, Δ₀, _, _, _, w =>
    pushR ψ Γ [] Δ₀ Δ₁ ⟨(wkAppR Δ₁ w).1.weakR ψ, by simpa [SameMeta] using (wkAppR Δ₁ w).2⟩

private noncomputable def absL : ∀ (Γ₁ : List (L.Formula ℕ)) {Γ₂ Δ Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'}, (∀ φ ∈ Γ₁, φ ∈ Γ₂) →
    DerivWith (Γ₁ ++ Γ₂) Δ d₀ → DerivWith Γ₂ Δ d₀
  | [], _, _, _, _, _, _, w => w
  | φ :: Γ₁, Γ₂, _, _, _, _, hm, w =>
    let ⟨L₁, L₂, hEq⟩ := splitAtMem (Γ₁ ++ Γ₂) (List.mem_append_right Γ₁ (hm φ List.mem_cons_self))
    let u := pullL φ [φ] L₁ L₂ (w.castL (congrArg (φ :: ·) hEq))
    absL Γ₁ (fun χ hχ ↦ hm χ (List.mem_cons_of_mem φ hχ))
      ((pushL φ [] L₁ L₂ ⟨u.1.contrL φ, by simpa [SameMeta] using u.2⟩).castL hEq.symm)

private noncomputable def absR : ∀ (Δ₁ : List (L.Formula ℕ)) {Γ Δ₂ Γ₀' Δ₀'}
    {d₀ : G1cEqDeriv Γ₀' Δ₀'}, (∀ ψ ∈ Δ₁, ψ ∈ Δ₂) →
    DerivWith Γ (Δ₁ ++ Δ₂) d₀ → DerivWith Γ Δ₂ d₀
  | [], _, _, _, _, _, _, w => w
  | ψ :: Δ₁, Γ, Δ₂, _, _, _, hm, w =>
    let ⟨R₁, R₂, hEq⟩ := splitAtMem (Δ₁ ++ Δ₂) (List.mem_append_right Δ₁ (hm ψ List.mem_cons_self))
    let u := pullR ψ Γ [ψ] R₁ R₂ (w.castR (congrArg (ψ :: ·) hEq))
    absR Δ₁ (fun χ hχ ↦ hm χ (List.mem_cons_of_mem ψ hχ))
      ((pushR ψ Γ [] R₁ R₂ ⟨u.1.contrR ψ, by simpa [SameMeta] using u.2⟩).castR hEq.symm)

private noncomputable def subsequentW {Γ Γ' Δ Δ' : List (L.Formula ℕ)} (hΓ : ∀ φ ∈ Γ, φ ∈ Γ')
    (hΔ : ∀ ψ ∈ Δ, ψ ∈ Δ') (d : G1cEqDeriv Γ Δ) : DerivWith Γ' Δ' d :=
  absR Δ hΔ (wkAppR Δ' (absL Γ hΓ (wkAppL Γ' ⟨d, Iff.rfl, Iff.rfl, rfl⟩)))

/-- Structural weakening-contraction-exchange transfer to any super-sequent. -/
noncomputable def subsequent {Γ Γ' Δ Δ' : List (L.Formula ℕ)} (hΓ : ∀ φ ∈ Γ, φ ∈ Γ')
    (hΔ : ∀ ψ ∈ Δ, ψ ∈ Δ') (d : G1cEqDeriv Γ Δ) : G1cEqDeriv Γ' Δ' := (subsequentW hΓ hΔ d).1

@[simp] theorem isEssentialCutFree_subsequent {Γ Γ' Δ Δ' : List (L.Formula ℕ)} (hΓ) (hΔ)
    (d : G1cEqDeriv Γ Δ) : (subsequent (Γ' := Γ') (Δ' := Δ') hΓ hΔ d).IsEssentialCutFree ↔
      d.IsEssentialCutFree := (subsequentW hΓ hΔ d).2.1

@[simp] theorem isAtomicInitial_subsequent {Γ Γ' Δ Δ' : List (L.Formula ℕ)} (hΓ) (hΔ)
    (d : G1cEqDeriv Γ Δ) : (subsequent (Γ' := Γ') (Δ' := Δ') hΓ hΔ d).IsAtomicInitial ↔
      d.IsAtomicInitial := (subsequentW hΓ hΔ d).2.2.1

@[simp] theorem sqi_subsequent {Γ Γ' Δ Δ' : List (L.Formula ℕ)} (hΓ) (hΔ) (d : G1cEqDeriv Γ Δ) :
    (subsequent (Γ' := Γ') (Δ' := Δ') hΓ hΔ d).sqi = d.sqi := (subsequentW hΓ hΔ d).2.2.2

/-- Derived equality-substitution initial sequent $t = s, A[x := t] \Rightarrow A[x := s]$. -/
@[expose] def eqSubst (x : ℕ) (t s : L.Term ℕ) (A : L.Formula ℕ) (hA : A.IsAtomic) :
    G1cEqDeriv [t.equal s, substSingleVar x t A] [substSingleVar x s A] :=
  .eqSubstL x t s A hA (.ax (substSingleVar x s A))

@[simp] theorem isEssentialCutFree_eqSubst (x : ℕ) (t s : L.Term ℕ) (A : L.Formula ℕ) (hA) :
    (eqSubst x t s A hA).IsEssentialCutFree := trivial

@[simp] theorem isAtomicInitial_eqSubst (x : ℕ) (t s : L.Term ℕ) (A : L.Formula ℕ) (hA) :
    (eqSubst x t s A hA).IsAtomicInitial := hA.substSingleVar x s

/-- Derived left negation rule ($\neg\mathrm{L}$). -/
@[expose] noncomputable def notL (φ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ (φ :: Δ)) : G1cEqDeriv (∼φ :: Γ) Δ :=
  .impL φ ⊥ d (subsequent (by simp) (by simp) .botL)

/-- Derived right negation rule ($\neg\mathrm{R}$). -/
@[expose] def notR (φ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)} (d : G1cEqDeriv (φ :: Γ) Δ) :
    G1cEqDeriv Γ (∼φ :: Δ) := .impR φ ⊥ (d.weakR ⊥)

/-- Derived left conjunction rule ($\land\mathrm{L}$). -/
@[expose] noncomputable def andL (φ ψ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv (φ :: ψ :: Γ) Δ) : G1cEqDeriv ((φ ⊓ ψ) :: Γ) Δ :=
  notL (φ ⟹ ∼ψ) (.impR φ (∼ψ) (notR ψ (.exchL [] φ ψ Γ Δ d)))

/-- Derived right conjunction rule ($\land\mathrm{R}$). -/
@[expose] noncomputable def andR (φ ψ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d₁ : G1cEqDeriv Γ (φ :: Δ)) (d₂ : G1cEqDeriv Γ (ψ :: Δ)) : G1cEqDeriv Γ ((φ ⊓ ψ) :: Δ) :=
  notR (φ ⟹ ∼ψ) (.impL φ (∼ψ) d₁ (notL ψ d₂))

/-- Derived left disjunction rule ($\lor\mathrm{L}$). -/
@[expose] def orL (φ ψ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d₁ : G1cEqDeriv (φ :: Γ) Δ) (d₂ : G1cEqDeriv (ψ :: Γ) Δ) : G1cEqDeriv ((φ ⊔ ψ) :: Γ) Δ :=
  .impL (∼φ) ψ (notR φ d₁) d₂

/-- Derived right disjunction rule ($\lor\mathrm{R}$). -/
@[expose] noncomputable def orR (φ ψ : L.Formula ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ (φ :: ψ :: Δ)) : G1cEqDeriv Γ ((φ ⊔ ψ) :: Δ) := .impR (∼φ) ψ (notL φ d)

/-- Derived left existential quantifier rule ($\exists\mathrm{L}$), adding `1` to `sqi`. -/
@[expose] noncomputable def exL (A : L.BoundedFormula ℕ 1) (α : ℕ) {Γ Δ : List (L.Formula ℕ)}
    (hα : α ∉ sequentFreeVars (A.ex :: Γ) Δ) (d : G1cEqDeriv (openBound0 α A :: Γ) Δ) :
    G1cEqDeriv (A.ex :: Γ) Δ :=
  notL (∼A).all (.allR (∼A) α (by simpa [sequentFreeVars_cons_left] using hα)
    (notR (openBound0 α A) d))

/-- Derived right existential quantifier rule ($\exists\mathrm{R}$), adding `0` to `sqi`. -/
@[expose] noncomputable def exR (A : L.BoundedFormula ℕ 1) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ (substBound0 A t :: Δ)) : G1cEqDeriv Γ (A.ex :: Δ) :=
  notR (∼A).all (.allL (∼A) t (notL (substBound0 A t) d))

@[simp] theorem isEssentialCutFree_exL (A : L.BoundedFormula ℕ 1) (α : ℕ) {Γ Δ} (hα)
    (d : G1cEqDeriv (openBound0 α A :: Γ) Δ) :
    (exL A α hα d).IsEssentialCutFree ↔ d.IsEssentialCutFree := by simp [exL, notL, notR]

@[simp] theorem isAtomicInitial_exL (A : L.BoundedFormula ℕ 1) (α : ℕ) {Γ Δ} (hα)
    (d : G1cEqDeriv (openBound0 α A :: Γ) Δ) :
    (exL A α hα d).IsAtomicInitial ↔ d.IsAtomicInitial := by simp [exL, notL, notR]

@[simp] theorem sqi_exL (A : L.BoundedFormula ℕ 1) (α : ℕ) {Γ Δ} (hα)
    (d : G1cEqDeriv (openBound0 α A :: Γ) Δ) : (exL A α hα d).sqi = d.sqi + 1 := by
  simp [exL, notL, notR]

@[simp] theorem isEssentialCutFree_exR (A : L.BoundedFormula ℕ 1) (t : L.Term ℕ) {Γ Δ}
    (d : G1cEqDeriv Γ (substBound0 A t :: Δ)) :
    (exR A t d).IsEssentialCutFree ↔ d.IsEssentialCutFree := by simp [exR, notL, notR]

@[simp] theorem isAtomicInitial_exR (A : L.BoundedFormula ℕ 1) (t : L.Term ℕ) {Γ Δ}
    (d : G1cEqDeriv Γ (substBound0 A t :: Δ)) :
    (exR A t d).IsAtomicInitial ↔ d.IsAtomicInitial := by simp [exR, notL, notR]

@[simp] theorem sqi_exR (A : L.BoundedFormula ℕ 1) (t : L.Term ℕ) {Γ Δ}
    (d : G1cEqDeriv Γ (substBound0 A t :: Δ)) : (exR A t d).sqi = d.sqi := by simp [exR, notL, notR]

private lemma term_equal_subst (t s : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (t.equal s).subst σ = (t.subst σ).equal (s.subst σ) := by
  simp [Term.equal, Term.bdEqual, BoundedFormula.subst, BoundedFormula.mapTermRel,
    Term.subst_relabel, Term.relabel_subst, Function.comp_def]

private lemma onFormula_equal (g : L →ᴸ L') (t s : L.Term ℕ) :
    g.onFormula (t.equal s) = (g.onTerm t).equal (g.onTerm s) := by
  simp [LHom.onFormula, Term.equal, Term.bdEqual, ← LHom.onTerm_relabel]

/-- Capture-avoiding simultaneous free-variable substitution along `σ : ℕ → L.Term ℕ`. -/
noncomputable def subst {Γ Δ : List (L.Formula ℕ)} (σ : ℕ → L.Term ℕ) :
    G1cEqDeriv Γ Δ → G1cEqDeriv (Γ.map (·.subst σ)) (Δ.map (·.subst σ))
  | .ax φ => .ax (φ.subst σ)
  | .botL => .botL
  | .eqRefl t => (G1cEqDeriv.eqRefl (t.subst σ)).castR (by simp [term_equal_subst])
  | @G1cEqDeriv.eqSubstL _ x t s A hA Γ₀ _ d =>
    let S : Set ℕ := A.freeVarSet ∪ ⋃ y ∈ A.freeVarSet, (σ y).varSet
    have hS := A.finite_freeVarSet.union (A.finite_freeVarSet.biUnion fun y _ ↦ (σ y).finite_varSet)
    let z := freshVarFor S hS; have hzS : z ∉ S := freshVarFor_notMem S hS
    let A' := A.subst (Function.update σ x (Term.var z))
    have hsub (u₀ : L.Term ℕ) :
        substSingleVar z (u₀.subst σ) A' = (substSingleVar x u₀ A).subst σ := by
      dsimp [substSingleVar, A']; rw [subst_subst, subst_subst]
      refine subst_congr_freeVarSet fun y hy ↦ ?_; by_cases hyx : y = x <;> [simp [hyx]; skip]
      simp only [Function.update_of_ne hyx]
      exact (term_subst_congr_varSet fun w hw ↦ by simp [show w ≠ z from fun h ↦
        hzS (Set.mem_union_right _ (Set.mem_biUnion hy (h ▸ hw)))]).trans (Term.subst_var _)
    (G1cEqDeriv.eqSubstL (Γ := Γ₀.map (·.subst σ)) z (t.subst σ) (s.subst σ) A'
      (isAtomic_subst hA _) ((d.subst σ).castL (by simp [hsub s]))).castL
      (by simp [term_equal_subst, hsub t])
  | .weakL φ d => .weakL (φ.subst σ) (d.subst σ)
  | .weakR φ d => .weakR (φ.subst σ) (d.subst σ)
  | .contrL φ d => .contrL (φ.subst σ) (d.subst σ)
  | .contrR φ d => .contrR (φ.subst σ) (d.subst σ)
  | .exchL Γ₁ φ ψ Γ₂ Δ₀ d => (G1cEqDeriv.exchL (Γ₁.map (·.subst σ)) (φ.subst σ) (ψ.subst σ)
      (Γ₂.map (·.subst σ)) (Δ₀.map (·.subst σ)) ((d.subst σ).castL (by simp))).castL (by simp)
  | .exchR Γ₀ Δ₁ φ ψ Δ₂ d => (G1cEqDeriv.exchR (Γ₀.map (·.subst σ)) (Δ₁.map (·.subst σ))
      (φ.subst σ) (ψ.subst σ) (Δ₂.map (·.subst σ)) ((d.subst σ).castR (by simp))).castR (by simp)
  | .impL φ ψ d₁ d₂ => .impL (φ.subst σ) (ψ.subst σ) (d₁.subst σ) (d₂.subst σ)
  | .impR φ ψ d => .impR (φ.subst σ) (ψ.subst σ) (d.subst σ)
  | .allL A t d => .allL (A.subst σ) (t.subst σ) ((d.subst σ).castL (by simp [subst_substBound0]))
  | @G1cEqDeriv.allR _ A β Γ₀ Δ₀ hβ d =>
    let Γ' := Γ₀.map (·.subst σ); let Δ' := Δ₀.map (·.subst σ)
    let γ := freshVarFor (sequentFreeVars Γ' ((A.subst σ).all :: Δ')) (finite_sequentFreeVars _ _)
    have hγ := freshVarFor_notMem (sequentFreeVars Γ' ((A.subst σ).all :: Δ'))
      (finite_sequentFreeVars _ _)
    have hΓ' : Γ₀.map (·.subst (Function.update σ β (Term.var γ))) = Γ' :=
      List.map_congr_left fun φ hφ ↦ subst_congr_freeVarSet fun x hx ↦ Function.update_of_ne
        (fun h : x = β ↦ hβ (mem_sequentFreeVars_iff.mpr (Or.inl ⟨φ, hφ, h ▸ hx⟩))) _ _
    have hΔ' : Δ₀.map (·.subst (Function.update σ β (Term.var γ))) = Δ' :=
      List.map_congr_left fun ψ hψ ↦ subst_congr_freeVarSet fun x hx ↦ Function.update_of_ne
        (fun h : x = β ↦
          hβ (mem_sequentFreeVars_iff.mpr (Or.inr ⟨ψ, List.mem_cons_of_mem _ hψ, h ▸ hx⟩))) _ _
    have hA : β ∉ A.freeVarSet := fun h ↦
      hβ (mem_sequentFreeVars_iff.mpr (Or.inr ⟨A.all, List.mem_cons_self, h⟩))
    .allR (A.subst σ) γ hγ (((d.subst (Function.update σ β (Term.var γ))).castR
      (by rw [List.map_cons, subst_openBound0_fresh hA σ γ, hΔ'])).castL hΓ')
  | .cutEq t s d₁ d₂ => .cutEq (t.subst σ) (s.subst σ)
      ((d₁.subst σ).castR (by simp [term_equal_subst]))
      ((d₂.subst σ).castL (by simp [term_equal_subst]))
  | .cut φ d₁ d₂ => .cut (φ.subst σ) (d₁.subst σ) (d₂.subst σ)

@[simp] theorem isEssentialCutFree_subst {Γ Δ : List (L.Formula ℕ)} (σ : ℕ → L.Term ℕ)
    (d : G1cEqDeriv Γ Δ) : (d.subst σ).IsEssentialCutFree ↔ d.IsEssentialCutFree := by
  induction d generalizing σ <;> simp_all [subst]

theorem IsAtomicInitial.subst {Γ Δ : List (L.Formula ℕ)} (σ : ℕ → L.Term ℕ)
    {d : G1cEqDeriv Γ Δ} (h : d.IsAtomicInitial) : (d.subst σ).IsAtomicInitial := by
  induction d generalizing σ <;> simp_all [G1cEqDeriv.subst, isAtomic_subst]

@[simp] theorem sqi_subst {Γ Δ : List (L.Formula ℕ)} (σ : ℕ → L.Term ℕ) (d : G1cEqDeriv Γ Δ) :
    (d.subst σ).sqi = d.sqi := by induction d generalizing σ <;> simp_all [subst]

/-- Capture-avoiding single-variable term substitution `[α := t]` on a derivation. -/
@[expose] noncomputable def substTerm (α : ℕ) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ) : G1cEqDeriv (Γ.map (substSingleVar α t)) (Δ.map (substSingleVar α t)) :=
  d.subst (Function.update Term.var α t)

theorem substTerm_def (α : ℕ) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)} (d : G1cEqDeriv Γ Δ) :
    d.substTerm α t = d.subst (Function.update Term.var α t) := rfl

@[simp] theorem isEssentialCutFree_substTerm (α : ℕ) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ) : (d.substTerm α t).IsEssentialCutFree ↔ d.IsEssentialCutFree :=
  isEssentialCutFree_subst _ d

theorem IsAtomicInitial.substTerm (α : ℕ) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)}
    {d : G1cEqDeriv Γ Δ} (h : d.IsAtomicInitial) : (d.substTerm α t).IsAtomicInitial := h.subst _

@[simp] theorem sqi_substTerm (α : ℕ) (t : L.Term ℕ) {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ) : (d.substTerm α t).sqi = d.sqi := sqi_subst _ d

/-- Translates a $\mathbf{G1c}^{=}$-derivation along any language homomorphism `g : L →ᴸ L'`. -/
def onLHom (g : L →ᴸ L') {Γ Δ : List (L.Formula ℕ)} :
    G1cEqDeriv Γ Δ → G1cEqDeriv (Γ.map g.onFormula) (Δ.map g.onFormula)
  | .ax φ => .ax (g.onFormula φ)
  | .botL => .botL
  | .eqRefl t => (G1cEqDeriv.eqRefl (g.onTerm t)).castR (by simp [onFormula_equal])
  | @G1cEqDeriv.eqSubstL _ x t s A hA Γ₀ _ d =>
    (G1cEqDeriv.eqSubstL (Γ := Γ₀.map g.onFormula) x (g.onTerm t) (g.onTerm s) (g.onFormula A)
      (hA.onBoundedFormula g) ((d.onLHom g).castL (by simp))).castL (by simp [onFormula_equal])
  | .weakL φ d => .weakL (g.onFormula φ) (d.onLHom g)
  | .weakR φ d => .weakR (g.onFormula φ) (d.onLHom g)
  | .contrL φ d => .contrL (g.onFormula φ) (d.onLHom g)
  | .contrR φ d => .contrR (g.onFormula φ) (d.onLHom g)
  | .exchL Γ₁ φ ψ Γ₂ Δ₀ d => (G1cEqDeriv.exchL (Γ₁.map g.onFormula) (g.onFormula φ)
      (g.onFormula ψ) (Γ₂.map g.onFormula) (Δ₀.map g.onFormula)
      ((d.onLHom g).castL (by simp))).castL (by simp)
  | .exchR Γ₀ Δ₁ φ ψ Δ₂ d => (G1cEqDeriv.exchR (Γ₀.map g.onFormula) (Δ₁.map g.onFormula)
      (g.onFormula φ) (g.onFormula ψ) (Δ₂.map g.onFormula)
      ((d.onLHom g).castR (by simp))).castR (by simp)
  | .impL φ ψ d₁ d₂ => .impL (g.onFormula φ) (g.onFormula ψ) (d₁.onLHom g) (d₂.onLHom g)
  | .impR φ ψ d => .impR (g.onFormula φ) (g.onFormula ψ) (d.onLHom g)
  | .allL A t d => .allL (g.onBoundedFormula A) (g.onTerm t) ((d.onLHom g).castL (by simp))
  | .allR A α hα d => .allR (g.onBoundedFormula A) α
      (by simpa [sequentFreeVars, LHom.onFormula] using hα) ((d.onLHom g).castR (by simp))
  | .cutEq t s d₁ d₂ => .cutEq (g.onTerm t) (g.onTerm s)
      ((d₁.onLHom g).castR (by simp [onFormula_equal]))
      ((d₂.onLHom g).castL (by simp [onFormula_equal]))
  | .cut φ d₁ d₂ => .cut (g.onFormula φ) (d₁.onLHom g) (d₂.onLHom g)

private lemma isAtomic_onFormula (g : L →ᴸ L') {φ : L.Formula ℕ} (h : φ.IsAtomic) :
    (g.onFormula φ).IsAtomic := h.onBoundedFormula g

@[simp] theorem isEssentialCutFree_onLHom (g : L →ᴸ L') {Γ Δ : List (L.Formula ℕ)}
    (d : G1cEqDeriv Γ Δ) : (d.onLHom g).IsEssentialCutFree ↔ d.IsEssentialCutFree := by
  induction d <;> simp_all [onLHom]

theorem IsAtomicInitial.onLHom (g : L →ᴸ L') {Γ Δ : List (L.Formula ℕ)}
    {d : G1cEqDeriv Γ Δ} (h : d.IsAtomicInitial) : (d.onLHom g).IsAtomicInitial := by
  induction d <;> simp_all [G1cEqDeriv.onLHom, isAtomic_onFormula]

@[simp] theorem sqi_onLHom (g : L →ᴸ L') {Γ Δ : List (L.Formula ℕ)} (d : G1cEqDeriv Γ Δ) :
    (d.onLHom g).sqi = d.sqi := by induction d <;> simp_all [onLHom]

/-- **Soundness of $\mathbf{G1c}^{=}$**: every derivable sequent is semantically valid. -/
theorem sound {Γ Δ : List (L.Formula ℕ)} (d : G1cEqDeriv Γ Δ) : SequentValid Γ Δ := by
  intro M _ _ v hΓ; induction d generalizing v with
  | ax φ => exact ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | botL => exact False.elim (hΓ ⊥ List.mem_cons_self)
  | eqRefl t => exact ⟨t.equal t, List.mem_cons_self, by simp⟩
  | eqSubstL x t s A _ _ ih =>
    have hts : t.realize v = s.realize v := Formula.realize_equal.mp (hΓ _ List.mem_cons_self)
    have hAt := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [realize_substSingleVar, hts, ← realize_substSingleVar] at hAt
    exact ih v fun φ hφ ↦ (List.mem_cons.mp hφ).elim (· ▸ hAt)
      (fun h ↦ hΓ φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  | weakL _ _ ih => exact ih v fun φ hφ ↦ hΓ φ (List.mem_cons_of_mem _ hφ)
  | weakR _ _ ih => obtain ⟨ψ, hψ, hr⟩ := ih v hΓ; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hr⟩
  | contrL _ _ ih =>
    exact ih v fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hΓ _ List.mem_cons_self) (hΓ χ)
  | contrR _ _ ih =>
    obtain ⟨ψ, hψ, hr⟩ := ih v hΓ
    exact ⟨ψ, (List.mem_cons.mp hψ).elim (· ▸ List.mem_cons_self) id, hr⟩
  | exchL _ _ _ _ _ _ ih =>
    exact ih v fun χ hχ ↦ hΓ χ (by simp only [List.mem_append, List.mem_cons] at hχ ⊢; tauto)
  | exchR _ _ _ _ _ _ ih =>
    obtain ⟨χ, hχ, hr⟩ := ih v hΓ
    exact ⟨χ, by simp only [List.mem_append, List.mem_cons] at hχ ⊢; tauto, hr⟩
  | impL φ ψ _ _ ih₁ ih₂ =>
    have himp := Formula.realize_imp.mp (hΓ (φ ⟹ ψ) List.mem_cons_self)
    obtain ⟨χ, hχ, hr⟩ := ih₁ v fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)
    rcases List.mem_cons.mp hχ with hEq | hχ
    · exact ih₂ v fun θ hθ ↦ (List.mem_cons.mp hθ).elim (fun h ↦ h ▸ himp (hEq ▸ hr))
        (fun h ↦ hΓ θ (List.mem_cons_of_mem _ h))
    · exact ⟨χ, hχ, hr⟩
  | impR φ ψ _ ih =>
    classical
    by_cases hφ : φ.Realize v
    · obtain ⟨χ, hχ, hr⟩ := ih v fun θ hθ ↦ (List.mem_cons.mp hθ).elim (· ▸ hφ) (hΓ θ)
      rcases List.mem_cons.mp hχ with hEq | hχ
      · exact ⟨φ ⟹ ψ, List.mem_cons_self, Formula.realize_imp.mpr fun _ ↦ hEq ▸ hr⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hχ, hr⟩
    · exact ⟨φ ⟹ ψ, List.mem_cons_self, Formula.realize_imp.mpr fun h ↦ absurd h hφ⟩
  | allL A t _ ih =>
    have hall := BoundedFormula.realize_all.mp (hΓ A.all List.mem_cons_self) (t.realize v)
    rw [snoc_zero] at hall
    exact ih v fun θ hθ ↦ (List.mem_cons.mp hθ).elim
      (fun h ↦ h ▸ (realize_substBound0 A t v).mpr hall) (fun h ↦ hΓ θ (List.mem_cons_of_mem _ h))
  | @allR A α Γ₀ Δ₀ hα _ ih =>
    classical
    by_contra hnot; push Not at hnot; obtain ⟨hnotAll, hnotΔ⟩ := List.forall_mem_cons.mp hnot
    rw [Formula.Realize, BoundedFormula.realize_all] at hnotAll; push Not at hnotAll
    obtain ⟨a, ha⟩ := hnotAll
    obtain ⟨χ, hχ, hr⟩ := ih (Function.update v α a) fun φ hφ ↦
      (Formula.realize_congr_freeVarSet fun x hx ↦ (Function.update_of_ne (fun h : x = α ↦
        hα (mem_sequentFreeVars_iff.mpr (Or.inl ⟨φ, hφ, h ▸ hx⟩))) _ _).symm).mp (hΓ φ hφ)
    rcases List.mem_cons.mp hχ with hEq | hχ
    · rw [hEq, realize_openBound0, Function.update_self] at hr
      have hA : α ∉ A.freeVarSet := fun h ↦
        hα (mem_sequentFreeVars_iff.mpr (Or.inr ⟨A.all, List.mem_cons_self, h⟩))
      exact ha ((snoc_zero _ a).symm ▸ (BoundedFormula.realize_congr_freeVarSet
        (fun x hx ↦ Function.update_of_ne (fun h : x = α ↦ hA (h ▸ hx)) _ _) ![a]).mp hr)
    · exact hnotΔ χ hχ ((Formula.realize_congr_freeVarSet fun x hx ↦ Function.update_of_ne
        (fun h : x = α ↦
          hα (mem_sequentFreeVars_iff.mpr (Or.inr ⟨χ, List.mem_cons_of_mem _ hχ, h ▸ hx⟩))) _ _).mp
        hr)
  | cutEq _ _ _ _ ih₁ ih₂ | cut _ _ _ ih₁ ih₂ =>
    obtain ⟨χ, hχ, hr⟩ := ih₁ v hΓ; rcases List.mem_cons.mp hχ with hEq | hχ
    · exact ih₂ v fun θ hθ ↦ (List.mem_cons.mp hθ).elim (fun h ↦ h ▸ hEq ▸ hr) (hΓ θ)
    · exact ⟨χ, hχ, hr⟩

end G1cEqDeriv

private def bfSize {α : Type*} : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => bfSize φ + bfSize ψ + 1 | _, .all θ => bfSize θ + 1

private lemma bfSize_relabel {α β : Type*} {m k : ℕ} (g : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α k) : bfSize (BoundedFormula.relabel g φ) = bfSize φ := by
  induction φ <;> simp_all [BoundedFormula.relabel, BoundedFormula.mapTermRel, bfSize]

private lemma bfSize_subst {α β : Type*} {k : ℕ} (φ : L.BoundedFormula α k) (σ : α → L.Term β) :
    bfSize (φ.subst σ) = bfSize φ := by
  simp only [BoundedFormula.subst]; induction φ <;> simp_all [BoundedFormula.mapTermRel, bfSize]

private lemma bfSize_toFormula {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) :
    bfSize φ.toFormula = bfSize φ := by
  induction φ <;> simp_all [BoundedFormula.toFormula, Term.equal, Term.bdEqual,
    Relations.formula, Relations.boundedFormula, bfSize, bfSize_relabel]

private inductive SearchTask (L₀ : Language.{u, v}) : Type (max u v)
  | eq (t s : L₀.Term ℕ) | impL (φ ψ : L₀.Formula ℕ) | impR (φ ψ : L₀.Formula ℕ)
  | allL (A : L₀.BoundedFormula ℕ 1) (t : L₀.Term ℕ) | allR (A : L₀.BoundedFormula ℕ 1)

private def GoodSequent {L₀ : Language.{u, v}} (Γ Δ : List (L₀.Formula ℕ)) : Prop :=
  ∃ d : G1cEqDeriv Γ Δ, d.IsEssentialCutFree ∧ d.IsAtomicInitial

private lemma GoodSequent.mono {L₀ : Language.{u, v}} {Γ Γ' Δ Δ' : List (L₀.Formula ℕ)}
    (hΓ : ∀ φ ∈ Γ, φ ∈ Γ') (hΔ : ∀ ψ ∈ Δ, ψ ∈ Δ') : GoodSequent Γ Δ → GoodSequent Γ' Δ' :=
  fun ⟨d, hd1, hd2⟩ ↦ ⟨G1cEqDeriv.subsequent hΓ hΔ d, by simp [hd1], by simp [hd2]⟩

private lemma subst_update_vec {L₀ : Language.{u, v}} {k : ℕ} (us : Fin k → L₀.Term ℕ) (i : Fin k)
    {x : ℕ} (hx : x ∉ ⋃ j, (us j).varSet) (u : L₀.Term ℕ) (j : Fin k) :
    (Function.update us i (Term.var x) j).subst (Function.update Term.var x u) =
      Function.update us i u j := by
  by_cases hji : j = i <;> [simp [hji]; skip]
  simp only [Function.update_of_ne hji]; refine (term_subst_congr_varSet fun y hy ↦ ?_).trans
    (Term.subst_var (us j)); simp [show y ≠ x from fun h ↦ hx (Set.mem_iUnion.mpr ⟨j, h ▸ hy⟩)]

private lemma eqSubstL_vec {L₀ : Language.{u, v}} {k : ℕ} (extra : Set ℕ) (hextra : extra.Finite)
    (F : (Fin k → L₀.Term ℕ) → L₀.Formula ℕ) (hAt : ∀ us, (F us).IsAtomic)
    (hSub : ∀ (us : Fin k → L₀.Term ℕ) (i : Fin k), ∀ x ∉ extra ∪ ⋃ j, (us j).varSet,
      ∀ u, substSingleVar x u (F (Function.update us i (Term.var x))) = F (Function.update us i u))
    (ss ts : Fin k → L₀.Term ℕ) :
    GoodSequent (F ss :: (List.finRange k).map fun i ↦ (ss i).equal (ts i)) [F ts] := by
  classical
  suffices ∀ (D : Finset (Fin k)) (cur : Fin k → L₀.Term ℕ), (∀ j ∈ D, cur j = ss j) →
      (∀ j ∉ D, cur j = ts j) →
      GoodSequent (F cur :: (List.finRange k).map fun i ↦ (ss i).equal (ts i)) [F ts] from
    this Finset.univ ss (fun _ _ ↦ rfl) fun j hj ↦ absurd (Finset.mem_univ j) hj
  intro D; induction D using Finset.induction_on with
  | empty =>
    intro cur _ hcur; rw [show cur = ts from funext fun j ↦ hcur j (Finset.notMem_empty j)]
    exact GoodSequent.mono (by simp) (by simp) ⟨.ax (F ts), trivial, hAt ts⟩
  | @insert i0 D hi0 ih =>
    intro cur hD hnotD
    obtain ⟨dnext, hd1, hd2⟩ := ih (Function.update cur i0 (ts i0))
      (fun j hj ↦ by rw [Function.update_of_ne (fun h : j = i0 ↦ hi0 (h ▸ hj))]
                     exact hD j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ by by_cases h : j = i0
                     · simp [h]
                     · simp only [Function.update_of_ne h]
                       exact hnotD j fun hm ↦ (Finset.mem_insert.mp hm).elim h hj)
    let S : Set ℕ := extra ∪ ⋃ j, (cur j).varSet
    have hS : S.Finite := hextra.union (Set.finite_iUnion fun j ↦ (cur j).finite_varSet)
    let x := freshVarFor S hS; have hx : x ∉ S := freshVarFor_notMem S hS
    have hmem : (ss i0).equal (ts i0) ∈ (List.finRange k).map fun i ↦ (ss i).equal (ts i) :=
      List.mem_map_of_mem (List.mem_finRange i0)
    have hcur_ss : Function.update cur i0 (ss i0) = cur :=
      (hD i0 (Finset.mem_insert_self i0 D)) ▸ Function.update_eq_self i0 cur
    exact GoodSequent.mono
      (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun h ↦ List.mem_cons_of_mem _ (h ▸ hmem)) id)
      (fun _ h ↦ h) ⟨((G1cEqDeriv.eqSubstL x (ss i0) (ts i0)
        (F (Function.update cur i0 (Term.var x))) (hAt _)
        (dnext.castL (by rw [← hSub cur i0 x hx (ts i0)]))).castL
        (by rw [hSub cur i0 x hx (ss i0), hcur_ss])), by simp [hd1], by simp [hd2]⟩

private lemma not_goodSequent_countable_countermodel {L₀ : Language.{u, v}}
    [Countable L₀.Symbols] {Γ₀ Δ₀ : List (L₀.Formula ℕ)} (hunprov : ¬ GoodSequent Γ₀ Δ₀) :
    ∃ (M₀ : Type u) (_ : Inhabited M₀) (_ : L₀.Structure M₀) (v₀ : ℕ → M₀),
      (∀ φ ∈ Γ₀, φ.Realize v₀) ∧ (∀ ψ ∈ Δ₀, ¬ ψ.Realize v₀) := by
  classical
  have _ : Countable (L₀.BoundedFormula ℕ 1) :=
    Function.Injective.countable (f := fun A ↦ (⟨1, A⟩ : Σ n, L₀.BoundedFormula ℕ n))
      sigma_mk_injective
  have _ : Countable (SearchTask L₀) := by
    refine Function.Injective.countable (f := fun (t : SearchTask L₀) ↦ match t with
      | .eq u s => Sum.inl (u, s) | .impL φ ψ => Sum.inr (Sum.inl (φ, ψ))
      | .impR φ ψ => Sum.inr (Sum.inr (Sum.inl (φ, ψ)))
      | .allL A u => Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, u))))
      | .allR A => Sum.inr (Sum.inr (Sum.inr (Sum.inr A)))) ?_
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all
  have _ : Nonempty (SearchTask L₀) := ⟨.eq (Term.var 0) (Term.var 0)⟩
  obtain ⟨enumTask, henum⟩ := exists_surjective_nat (SearchTask L₀)
  let sched : ℕ → SearchTask L₀ := fun n ↦ enumTask n.unpair.1
  let step (p : List (L₀.Formula ℕ) × List (L₀.Formula ℕ)) :
      SearchTask L₀ → List (L₀.Formula ℕ) × List (L₀.Formula ℕ)
    | .eq t s => if ¬ GoodSequent (t.equal s :: p.1) p.2 then (t.equal s :: p.1, p.2)
                 else (p.1, t.equal s :: p.2)
    | .impL φ ψ => if (φ ⟹ ψ) ∈ p.1 then
        if ¬ GoodSequent p.1 (φ :: p.2) then (p.1, φ :: p.2) else (ψ :: p.1, p.2) else p
    | .impR φ ψ => if (φ ⟹ ψ) ∈ p.2 then (φ :: p.1, ψ :: p.2) else p
    | .allL A t => if A.all ∈ p.1 then (substBound0 A t :: p.1, p.2) else p
    | .allR A => if A.all ∈ p.2 then (p.1, openBound0
        (freshVarFor (sequentFreeVars p.1 (A.all :: p.2)) (finite_sequentFreeVars _ _)) A :: p.2)
        else p
  let chain : ℕ → List (L₀.Formula ℕ) × List (L₀.Formula ℕ) :=
    Nat.rec (Γ₀, Δ₀) fun n p ↦ step p (sched n)
  have hchain_succ (n : ℕ) : chain (n + 1) = step (chain n) (sched n) := rfl
  have hsub_step (n : ℕ) : (∀ {φ}, φ ∈ (chain n).1 → φ ∈ (chain (n + 1)).1) ∧
      (∀ {ψ}, ψ ∈ (chain n).2 → ψ ∈ (chain (n + 1)).2) := by
    rw [hchain_succ]; dsimp [step]; rcases sched n with _ | _ | _ | _ | _ <;>
      (dsimp only; split_ifs <;> exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩)
  have hmono {m n : ℕ} (hmn : m ≤ n) :
      (∀ {φ}, φ ∈ (chain m).1 → φ ∈ (chain n).1) ∧ (∀ {ψ}, ψ ∈ (chain m).2 → ψ ∈ (chain n).2) := by
    induction hmn with
    | refl => exact ⟨id, id⟩
    | @step k _ ih => exact ⟨fun h ↦ (hsub_step k).1 (ih.1 h), fun h ↦ (hsub_step k).2 (ih.2 h)⟩
  have hunprov_n (n : ℕ) : ¬ GoodSequent (chain n).1 (chain n).2 := by
    induction n with
    | zero => exact hunprov
    | succ n ih =>
      rw [hchain_succ]; dsimp [step]
      rcases sched n with ⟨t, s⟩ | ⟨φ, ψ⟩ | ⟨φ, ψ⟩ | ⟨A, t⟩ | ⟨A⟩ <;> dsimp only
      · by_cases hL : ¬ GoodSequent (t.equal s :: (chain n).1) (chain n).2 <;> simp only [hL]
        · exact hL
        · push Not at hL; obtain ⟨dL, hdL⟩ := hL; rintro ⟨dR, hdR⟩
          exact ih ⟨.cutEq t s dR dL, ⟨hdR.1, hdL.1⟩, ⟨hdR.2, hdL.2⟩⟩
      · by_cases himp : (φ ⟹ ψ) ∈ (chain n).1 <;> simp only [himp, ↓reduceIte]
        · by_cases hL : ¬ GoodSequent (chain n).1 (φ :: (chain n).2) <;> simp only [hL]
          · exact hL
          · push Not at hL; obtain ⟨dL, hdL⟩ := hL; rintro ⟨dR, hdR⟩
            exact ih (GoodSequent.mono (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ himp) id)
              (fun _ h ↦ h) ⟨.impL φ ψ dL dR, ⟨hdL.1, hdR.1⟩, ⟨hdL.2, hdR.2⟩⟩)
        · exact ih
      · split_ifs with hm <;> [exact fun ⟨d, hd⟩ ↦ ih (GoodSequent.mono (fun _ h ↦ h)
          (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hm) id) ⟨.impR φ ψ d, hd.1, hd.2⟩); exact ih]
      · split_ifs with hm <;> [exact fun ⟨d, hd⟩ ↦ ih (GoodSequent.mono
          (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hm) id) (fun _ h ↦ h)
          ⟨.allL A t d, hd.1, hd.2⟩); exact ih]
      · split_ifs with hm <;> [exact fun ⟨d, hd⟩ ↦ ih (GoodSequent.mono (fun _ h ↦ h)
          (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hm) id)
          ⟨.allR A _ (freshVarFor_notMem _ _) d, hd.1, hd.2⟩); exact ih]
  let Γinf : Set (L₀.Formula ℕ) := { φ | ∃ n, φ ∈ (chain n).1 }
  let Δinf : Set (L₀.Formula ℕ) := { ψ | ∃ n, ψ ∈ (chain n).2 }
  have hrun (task : SearchTask L₀) (m : ℕ) : ∃ n ≥ m, chain (n + 1) = step (chain n) task := by
    obtain ⟨i, rfl⟩ := henum task
    exact ⟨Nat.pair i m, Nat.right_le_pair i m, by simp [hchain_succ, sched]⟩
  have hfin_stage (L₁ : List (L₀.Formula ℕ)) (hall : ∀ φ ∈ L₁, φ ∈ Γinf) :
      ∃ N, ∀ φ ∈ L₁, φ ∈ (chain N).1 := by
    induction L₁ with
    | nil => exact ⟨0, by simp⟩
    | cons φ L₁ ih =>
      obtain ⟨m, hm⟩ := hall φ List.mem_cons_self
      obtain ⟨N, hN⟩ := ih fun χ hχ ↦ hall χ (List.mem_cons_of_mem _ hχ)
      exact ⟨max m N, fun χ hχ ↦ (List.mem_cons.mp hχ).elim
        (fun h ↦ h ▸ (hmono (le_max_left m N)).1 hm)
        (fun h ↦ (hmono (le_max_right m N)).1 (hN χ h))⟩
  have hnot_both {L₁ : List (L₀.Formula ℕ)} {ψ : L₀.Formula ℕ} (hg : GoodSequent L₁ [ψ])
      (hL₁ : ∀ φ ∈ L₁, φ ∈ Γinf) : ψ ∉ Δinf := fun ⟨m, hm⟩ ↦ by
    obtain ⟨N, hN⟩ := hfin_stage L₁ hL₁
    exact hunprov_n (max N m) (GoodSequent.mono
      (fun χ hχ ↦ (hmono (le_max_left N m)).1 (hN χ hχ))
      (fun χ hχ ↦ by rw [List.mem_singleton.mp hχ]; exact (hmono (le_max_right N m)).2 hm) hg)
  have heq_tot (t s : L₀.Term ℕ) : t.equal s ∈ Γinf ∨ t.equal s ∈ Δinf := by
    obtain ⟨n, _, hstep⟩ := hrun (.eq t s) 0; dsimp [step] at hstep
    by_cases hL : ¬ GoodSequent (t.equal s :: (chain n).1) (chain n).2 <;> simp only [hL] at hstep
    · exact Or.inl ⟨n + 1, hstep ▸ List.mem_cons_self⟩
    · exact Or.inr ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  let Req (t s : L₀.Term ℕ) : Prop := t.equal s ∈ Γinf
  have hReq_refl (t : L₀.Term ℕ) : Req t t :=
    (heq_tot t t).resolve_right (hnot_both ⟨.eqRefl t, trivial, trivial⟩ (by simp))
  have hEq_left {t s u : L₀.Term ℕ} (hts : Req t s) (htu : Req t u) : s.equal u ∉ Δinf := by
    let x := freshVarFor u.varSet u.finite_varSet
    have hx : x ∉ u.varSet := freshVarFor_notMem u.varSet u.finite_varSet
    have hsub (w : L₀.Term ℕ) : substSingleVar x w ((Term.var x).equal u) = w.equal u := by
      rw [substSingleVar_equal]; exact congrArg₂ _ (by simp [Function.update_self])
        ((term_subst_congr_varSet fun y hy ↦
          Function.update_of_ne (fun h : y = x ↦ hx (h ▸ hy)) _ _).trans (Term.subst_var u))
    have hAt : ((Term.var x).equal u).IsAtomic := .equal _ _
    exact hnot_both ⟨G1cEqDeriv.eqSubst x t s ((Term.var x).equal u) hAt, trivial,
      hAt.substSingleVar x s⟩
      (fun χ hχ ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
                     rcases hχ with rfl | rfl <;> [exact hts; exact hsub t ▸ htu]) ∘ (hsub s ▸ ·)
  have hReq_symm {t s : L₀.Term ℕ} (hts : Req t s) : Req s t :=
    (heq_tot s t).resolve_right (hEq_left hts (hReq_refl t))
  have hReq_trans {t s u : L₀.Term ℕ} (hts : Req t s) (hsu : Req s u) : Req t u :=
    (heq_tot t u).resolve_right (hEq_left (hReq_symm hts) hsu)
  have hfunc_congr {k : ℕ} (f : L₀.Functions k) (ss ts : Fin k → L₀.Term ℕ)
      (hst : ∀ i, Req (ss i) (ts i)) : Req (Term.func f ss) (Term.func f ts) :=
    (heq_tot _ _).resolve_right <| hnot_both
      (eqSubstL_vec (Term.func f ss).varSet (Term.func f ss).finite_varSet
        (fun us ↦ (Term.func f ss).equal (Term.func f us)) (fun _ ↦ .equal _ _)
        (fun us i x hx u ↦ by
          rw [substSingleVar_equal]; exact congrArg₂ _
            ((term_subst_congr_varSet fun y hy ↦ Function.update_of_ne
              (fun h : y = x ↦ hx (Set.mem_union_left _ (h ▸ hy))) _ _).trans (Term.subst_var _))
            (congrArg _ (funext fun j ↦
              subst_update_vec us i (fun h ↦ hx (Set.mem_union_right _ h)) u j))) ss ts)
      (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun h ↦ h ▸ hReq_refl _)
        (fun h ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact hst i))
  have hrel_congr {k : ℕ} (R : L₀.Relations k) (ss ts : Fin k → L₀.Term ℕ)
      (hst : ∀ i, Req (ss i) (ts i)) (hR : R.formula ss ∈ Γinf) : R.formula ts ∉ Δinf :=
    hnot_both (eqSubstL_vec ∅ Set.finite_empty (fun us ↦ R.formula us) (fun _ ↦ .rel R _)
      (fun us i x hx u ↦ by
        simp only [substSingleVar, Relations.formula, Relations.boundedFormula,
          BoundedFormula.subst, BoundedFormula.mapTermRel, Function.comp_def]
        exact congrArg _ (funext fun j ↦ by
          simpa [Term.relabel_subst, Term.subst_relabel, Function.comp_def] using
            congrArg (Term.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
              (subst_update_vec us i (fun h ↦ hx (Set.mem_union_right _ h)) u j))) ss ts)
      (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hR)
        (fun h ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact hst i))
  let termSetoid : Setoid (L₀.Term ℕ) := ⟨Req, hReq_refl, hReq_symm, hReq_trans⟩
  let M₀ : Type u := Quotient termSetoid
  let instInh : Inhabited M₀ := ⟨@Quotient.mk' _ termSetoid (Term.var 0)⟩
  let instStr : L₀.Structure M₀ :=
    { funMap := fun f xs ↦ @Quotient.mk' _ termSetoid (Term.func f fun i ↦ (xs i).out)
      RelMap := fun R xs ↦ ∃ us : Fin _ → L₀.Term ℕ,
        (∀ i, @Quotient.mk' _ termSetoid (us i) = xs i) ∧ R.formula us ∈ Γinf }
  let v₀ : ℕ → M₀ := fun n ↦ @Quotient.mk' _ termSetoid (Term.var n)
  have hterm_eval (t : L₀.Term ℕ) : t.realize v₀ = @Quotient.mk' _ termSetoid t := by
    induction t with
    | var _ => rfl
    | func f ts ih =>
      simp only [Term.realize_func, ih]
      exact Quotient.sound'
        (hfunc_congr f (fun i ↦ (@Quotient.mk' _ termSetoid (ts i)).out) ts
          fun i ↦ Quotient.exact' (Quotient.out_eq' (@Quotient.mk' _ termSetoid (ts i))))
  let unsum : L₀.Term (ℕ ⊕ Fin 0) → L₀.Term ℕ := Term.relabel (Sum.elim id Fin.elim0)
  have hunsum (t : L₀.Term (ℕ ⊕ Fin 0)) : (unsum t).relabel Sum.inl = t := by
    rw [Term.relabel_relabel]; refine (congrArg (fun f ↦ t.relabel f) ?_).trans t.relabel_id
    funext x; rcases x with _ | i <;> [rfl; exact i.elim0]
  have htruth (m : ℕ) : ∀ φ : L₀.Formula ℕ, bfSize φ = m →
      (φ ∈ Γinf → φ.Realize v₀) ∧ (φ ∈ Δinf → ¬ φ.Realize v₀) := by
    induction m using Nat.strong_induction_on with | ind m ih =>
    intro φ hsz; cases φ with
    | falsum => exact ⟨fun ⟨n, hn⟩ ↦ False.elim (hunprov_n n (GoodSequent.mono
        (fun χ hχ ↦ by rw [List.mem_singleton.mp hχ]; exact hn) (by simp)
        ⟨.botL, trivial, trivial⟩)), fun _ h ↦ h⟩
    | equal t₁ t₂ =>
      have hEq : BoundedFormula.equal t₁ t₂ = (unsum t₁).equal (unsum t₂) := by
        simp [Term.equal, Term.bdEqual, hunsum]
      rw [hEq]; refine ⟨fun hΓ ↦ ?_, fun hΔ hr ↦ ?_⟩
      · rw [Formula.realize_equal, hterm_eval, hterm_eval]; exact Quotient.sound' hΓ
      · rw [Formula.realize_equal, hterm_eval, hterm_eval] at hr
        exact hnot_both ⟨.ax ((unsum t₁).equal (unsum t₂)), by simp,
          by simp only [G1cEqDeriv.IsAtomicInitial, Term.equal, Term.bdEqual]
             exact BoundedFormula.IsAtomic.equal _ _⟩
          (fun χ hχ ↦ by rw [List.mem_singleton.mp hχ]; exact Quotient.exact' hr) hΔ
    | rel R ts =>
      have hRel : BoundedFormula.rel R ts = R.formula (fun i ↦ unsum (ts i)) := by
        simp [Relations.formula, Relations.boundedFormula, hunsum]
      rw [hRel, Formula.realize_rel]
      simp only [hterm_eval]; exact ⟨fun hΓ ↦ ⟨_, fun _ ↦ rfl, hΓ⟩,
        fun hΔ ⟨us, hus, hΓ⟩ ↦ hrel_congr R us _ (fun i ↦ Quotient.exact' (hus i)) hΓ hΔ⟩
    | imp φ₁ φ₂ =>
      subst hsz; have ih₁ := ih (bfSize φ₁) (by simp [bfSize]) φ₁ rfl
      have ih₂ := ih (bfSize φ₂) (by simp [bfSize]) φ₂ rfl; refine ⟨?_, ?_⟩
      · rintro ⟨m₀, hm₀⟩; obtain ⟨n, hmn, hstep⟩ := hrun (.impL φ₁ φ₂) m₀
        dsimp [step] at hstep; simp only [(hmono hmn).1 hm₀, ↓reduceIte] at hstep
        by_cases hL : ¬ GoodSequent (chain n).1 (φ₁ :: (chain n).2) <;> simp only [hL] at hstep
        · exact Formula.realize_imp.mpr fun h ↦ absurd h (ih₁.2 ⟨n + 1, hstep ▸ List.mem_cons_self⟩)
        · exact Formula.realize_imp.mpr fun _ ↦ ih₂.1 ⟨n + 1, hstep ▸ List.mem_cons_self⟩
      · rintro ⟨m₀, hm₀⟩ hr; obtain ⟨n, hmn, hstep⟩ := hrun (.impR φ₁ φ₂) m₀
        dsimp [step] at hstep; simp only [(hmono hmn).2 hm₀, ↓reduceIte] at hstep
        exact ih₂.2 ⟨n + 1, hstep ▸ List.mem_cons_self⟩
          (Formula.realize_imp.mp hr (ih₁.1 ⟨n + 1, hstep ▸ List.mem_cons_self⟩))
    | all A =>
      subst hsz; refine ⟨?_, ?_⟩
      · rintro ⟨m₀, hm₀⟩; rw [Formula.Realize, BoundedFormula.realize_all]
        refine fun x ↦ Quotient.inductionOn' x fun t ↦ ?_
        obtain ⟨n, hmn, hstep⟩ := hrun (.allL A t) m₀
        dsimp [step] at hstep; simp only [(hmono hmn).1 hm₀, ↓reduceIte] at hstep
        have hr := (ih (bfSize (substBound0 A t))
          (by simp [bfSize, substBound0, bfSize_subst, bfSize_toFormula])
          (substBound0 A t) rfl).1 ⟨n + 1, by rw [hstep]; exact List.mem_cons_self⟩
        rw [realize_substBound0, hterm_eval] at hr; exact (snoc_zero _ _) ▸ hr
      · rintro ⟨m₀, hm₀⟩ hr; obtain ⟨n, hmn, hstep⟩ := hrun (.allR A) m₀
        dsimp [step] at hstep; simp only [(hmono hmn).2 hm₀, ↓reduceIte] at hstep
        let α := freshVarFor (sequentFreeVars (chain n).1 (A.all :: (chain n).2))
          (finite_sequentFreeVars _ _)
        have hnot := (ih (bfSize (openBound0 α A))
          (by simp [bfSize, openBound0, Formula.relabel, bfSize_relabel, bfSize_toFormula])
          (openBound0 α A) rfl).2 ⟨n + 1, by rw [hstep]; exact List.mem_cons_self⟩
        rw [Formula.Realize, BoundedFormula.realize_all] at hr
        exact hnot ((realize_openBound0 _ A v₀).mpr ((snoc_zero _ _).symm ▸ hr _))
  exact ⟨M₀, instInh, instStr, v₀,
    fun φ hφ ↦ (htruth _ φ rfl).1 ⟨0, hφ⟩, fun ψ hψ ↦ (htruth _ ψ rfl).2 ⟨0, hψ⟩⟩

/-- **Completeness of Essential-Cut-Free Atomic-Initial $\mathbf{G1c}^{=}$**: every semantically
valid sequent $\Gamma \Rightarrow \Delta$ admits an essential-cut-free derivation in
$\mathbf{G1c}^{=}$ whose logical identity axioms `ax φ` are all atomic. -/
theorem exists_essentialCutFree_atomicInitial_of_sequentValid {Γ Δ : List (L.Formula ℕ)}
    (h : SequentValid Γ Δ) :
    ∃ d : G1cEqDeriv Γ Δ, d.IsEssentialCutFree ∧ d.IsAtomicInitial := by
  classical
  let S : Set (L.Formula ℕ) := { χ | χ ∈ Γ ++ Δ }
  let F₀ := ⋃ φ ∈ S, φ.functionsIn; let R₀ := ⋃ φ ∈ S, φ.relationsIn
  have _ : Finite F₀ := (Γ ++ Δ).finite_toSet.biUnion fun φ _ ↦ φ.finite_functionsIn
  have _ : Finite R₀ := (Γ ++ Δ).finite_toSet.biUnion fun φ _ ↦ φ.finite_relationsIn
  let ι := symbSublangIncl F₀ R₀
  have liftList (L₁ : List (L.Formula ℕ)) (hL : ∀ χ ∈ L₁, χ ∈ S) :
      ∃ L₀ : List ((symbSublang F₀ R₀).Formula ℕ), L₀.map ι.onFormula = L₁ := by
    induction L₁ with
    | nil => exact ⟨[], rfl⟩
    | cons χ L₁ ih =>
      obtain ⟨L₀, rfl⟩ := ih fun θ hθ ↦ hL θ (List.mem_cons_of_mem _ hθ)
      have hχ := hL χ List.mem_cons_self
      exact ⟨χ.restrictSymbols (fun _ hs ↦ Set.mem_biUnion hχ hs)
        (fun _ hs ↦ Set.mem_biUnion hχ hs) :: L₀,
        congrArg₂ List.cons (χ.onBoundedFormula_restrictSymbols _ _) rfl⟩
  obtain ⟨Γ₀, hΓ₀_eq⟩ := liftList Γ fun χ hχ ↦ List.mem_append_left Δ hχ
  obtain ⟨Δ₀, hΔ₀_eq⟩ := liftList Δ fun χ hχ ↦ List.mem_append_right Γ hχ
  rw [← hΓ₀_eq, ← hΔ₀_eq] at h ⊢; by_contra hunprov
  obtain ⟨M₀, _, _, v₀, hΓ₀, hΔ₀⟩ := not_goodSequent_countable_countermodel (Γ₀ := Γ₀) (Δ₀ := Δ₀)
    fun ⟨d₀, hd₁, hd₂⟩ ↦ hunprov ⟨d₀.onLHom ι, by simp [hd₁], hd₂.onLHom ι⟩
  let _ : L.Structure M₀ := ι.defaultExpansion M₀
  have _ : ι.IsExpansionOn M₀ := (@symbSublangIncl_injective L F₀ R₀).isExpansionOn_default M₀
  obtain ⟨ψ, hψ, hr⟩ := h.realize v₀ (List.forall_mem_map.mpr fun φ₀ hφ₀ ↦
    (ι.realize_onFormula φ₀).mpr (hΓ₀ φ₀ hφ₀))
  obtain ⟨ψ₀, hψ₀, rfl⟩ := List.mem_map.mp hψ
  exact hΔ₀ ψ₀ hψ₀ ((ι.realize_onFormula ψ₀).mp hr)

/-- Equivalence of Tarskian sequent validity and essential-cut-free atomic-initial provability in
$\mathbf{G1c}^{=}$. -/
theorem sequentValid_iff_exists_essentialCutFree_atomicInitial {Γ Δ : List (L.Formula ℕ)} :
    SequentValid Γ Δ ↔ ∃ d : G1cEqDeriv Γ Δ, d.IsEssentialCutFree ∧ d.IsAtomicInitial :=
  ⟨exists_essentialCutFree_atomicInitial_of_sequentValid, fun ⟨d, _⟩ ↦ d.sound⟩

/-- Equivalence of Tarskian sequent validity and provability in $\mathbf{G1c}^{=}$. -/
theorem sequentValid_iff_nonempty_g1cEqDeriv {Γ Δ : List (L.Formula ℕ)} :
    SequentValid Γ Δ ↔ Nonempty (G1cEqDeriv Γ Δ) :=
  ⟨fun h ↦ let ⟨d, _⟩ := exists_essentialCutFree_atomicInitial_of_sequentValid h; ⟨d⟩,
    fun ⟨d⟩ ↦ d.sound⟩

/-- First-order signature with one constant symbol and one unary predicate symbol. -/
@[expose] def constUnaryPredLanguage : Language.{0, 0} where
  Functions := fun | 0 => Unit | _ + 1 => Empty
  Relations := fun | 1 => Unit | _ => Empty

/-- The constant term $0$ in `constUnaryPredLanguage`. -/
@[expose] def zeroConstTerm : constUnaryPredLanguage.Term ℕ :=
  @Term.func constUnaryPredLanguage _ 0 () Fin.elim0

/-- The unary atomic bounded formula $P(\&0)$ in `constUnaryPredLanguage`. -/
@[expose] def unaryPredBoundFormula : constUnaryPredLanguage.BoundedFormula ℕ 1 :=
  @Relations.boundedFormula constUnaryPredLanguage _ 1 1 () (fun _ ↦ &0)

/-- Non-vacuity witness: $\Rightarrow x_0 = x_0$ is derivable (`sqi = 0`). -/
def g1cEqDerivReflVarZero :
    { d : G1cEqDeriv ([] : List (L.Formula ℕ)) [(Term.var 0).equal (Term.var 0)] //
      d.IsEssentialCutFree ∧ d.IsAtomicInitial ∧ d.sqi = 0 } :=
  ⟨.eqRefl (Term.var 0), trivial, trivial, rfl⟩

/-- Non-vacuity witness: $\forall x\,P(x) \Rightarrow P(0)$ is cut-free derivable (`sqi = 0`). -/
def g1cEqDerivAllUnaryPredInst :
    { d : G1cEqDeriv [unaryPredBoundFormula.all]
        [substBound0 unaryPredBoundFormula zeroConstTerm] //
      d.IsEssentialCutFree ∧ d.IsAtomicInitial ∧ d.sqi = 0 } :=
  have hAt : unaryPredBoundFormula.IsAtomic :=
    @BoundedFormula.IsAtomic.rel constUnaryPredLanguage ℕ 1 1 () (fun _ ↦ &0)
  ⟨.allL unaryPredBoundFormula zeroConstTerm (.ax _), trivial, hAt.substBound0 zeroConstTerm, rfl⟩

/-- Non-vacuity witness: $\exists x\,P(x) \Rightarrow \exists x\,P(x)$ is derivable (`sqi = 1`). -/
noncomputable def g1cEqDerivExUnaryPredId :
    { d : G1cEqDeriv [unaryPredBoundFormula.ex] [unaryPredBoundFormula.ex] //
      d.IsEssentialCutFree ∧ d.IsAtomicInitial ∧ d.sqi = 1 } :=
  have hAt : unaryPredBoundFormula.IsAtomic :=
    @BoundedFormula.IsAtomic.rel constUnaryPredLanguage ℕ 1 1 () (fun _ ↦ &0)
  have hfv :
      (0 : ℕ) ∉ sequentFreeVars [unaryPredBoundFormula.ex] [unaryPredBoundFormula.ex] := by
    have h0 : unaryPredBoundFormula.freeVarSet = ∅ := by
      ext y; simp [unaryPredBoundFormula, Relations.boundedFormula, BoundedFormula.freeVarSet_def]
    simp [sequentFreeVars, h0]
  ⟨G1cEqDeriv.exL unaryPredBoundFormula 0 hfv
      (G1cEqDeriv.exR unaryPredBoundFormula (Term.var 0)
        ((G1cEqDeriv.ax (openBound0 0 unaryPredBoundFormula)).castR
          (by rw [openBound0_eq_substBound0_var]))),
    by simp, by simpa using hAt.openBound0 0, by simp⟩

/-- Non-vacuity witness: $\Rightarrow \bot$ has no $\mathbf{G1c}^{=}$-derivation over any `L`. -/
theorem isEmpty_g1cEqDeriv_nil_bot : IsEmpty (G1cEqDeriv ([] : List (L.Formula ℕ)) [⊥]) :=
  ⟨fun d ↦ by
    let _ : L.Structure PUnit.{1} := { funMap := fun _ _ ↦ ⟨⟩, RelMap := fun _ _ ↦ False }
    obtain ⟨ψ, hψ, hr⟩ := d.sound.realize (M := PUnit.{1}) (fun _ ↦ ⟨⟩) (by simp)
    rw [List.mem_singleton.mp hψ] at hr; exact hr⟩

end Calculus

end FirstOrder.Language
