module

public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Tauto

/-!
# Gentzen Cut Elimination, Subformula Property, and Maehara–Craig Interpolation

Constructive syntactic cut elimination (Gentzen's Hauptsatz) via the Kleene–Schütte calculus
$\mathrm{G3}$, equivalence of $\mathfrak{LK}$, cut-free $\mathfrak{LK}$, and $\mathrm{G3}$
provability, Gentzen's subformula property and syntactic consistency, and Maehara–Craig syntactic
interpolation over an arbitrary universe-polymorphic variable carrier `α : Type u`.

## Main declarations

- `G3Deriv.weaken`, `G3Deriv.id`, `G3Deriv.cutImpRight`, `G3Deriv.cutAux`, `G3Deriv.cut`,
  `G3Deriv.invImpR`, `G3Deriv.toLKDeriv`, `G3Deriv.isCutFree_toLKDeriv`.
- `G3Deriv.topR`, `G3Deriv.negR`, `G3Deriv.negL`, `G3Deriv.orR`, `G3Deriv.orL`, `G3Deriv.andR`,
  `G3Deriv.andL`, `G3Deriv.exists_maehara_interpolant`.
- `LKDeriv.toG3Deriv`, `LKDeriv.elimCut`, `LKDeriv.isCutFree_elimCut`, `LKDeriv.ForallFormulas`,
  `LKDeriv.IsCutFree.forallFormulas_subformula`, `LKDeriv.not_isCutFree_nil_nil`,
  `LKDeriv.isEmpty_nil_nil`, `LKDeriv.modusPonensLM`.
- `PropForm.lkProves_iff_lkCutFreeProves`, `PropForm.lkProves_iff_g3Proves`,
  `PropForm.lkProves_imp_iff`, `PropForm.not_lkCutFreeProves_nil_nil`,
  `PropForm.not_lkProves_nil_nil`, `PropForm.not_liProves_nil_nil`, `PropForm.not_lmProves_nil_nil`,
  `PropForm.exists_maehara_interpolant_of_lkProves`,
  `PropForm.exists_craig_interpolant_of_lkProves_sequent`,
  `PropForm.exists_craig_interpolant_of_lkProves`.
-/

@[expose] public section

universe u

namespace G3Deriv

variable {α : Type u}

/-- Admissibility of weakening (context subsumption) in $\mathrm{G3}$. -/
def weaken {Γ Δ : List (PropForm α)} (d : G3Deriv Γ Δ) :
    ∀ {Γ' Δ' : List (PropForm α)}, (∀ x ∈ Γ, x ∈ Γ') → (∀ y ∈ Δ, y ∈ Δ') → G3Deriv Γ' Δ' :=
  match d with
  | .ax a hL hR => fun hΓ hΔ ↦ .ax a (hΓ _ hL) (hΔ _ hR)
  | .botL h => fun hΓ _ ↦ .botL (hΓ _ h)
  | .impL φ ψ h d₁ d₂ => fun hΓ hΔ ↦ .impL φ ψ (hΓ _ h)
      (d₁.weaken hΓ (fun y hy ↦ by simp only [List.mem_cons] at hy ⊢; exact hy.imp_right (hΔ y)))
      (d₂.weaken (fun x hx ↦ by simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hΓ x)) hΔ)
  | .impR φ ψ h d => fun hΓ hΔ ↦ .impR φ ψ (hΔ _ h)
      (d.weaken (fun x hx ↦ by simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hΓ x))
        (fun y hy ↦ by simp only [List.mem_cons] at hy ⊢; exact hy.imp_right (hΔ y)))

/-- Admissibility of the general identity axiom in $\mathrm{G3}$ for arbitrary formulas `φ`. -/
def id : ∀ (φ : PropForm α) {Γ Δ : List (PropForm α)}, φ ∈ Γ → φ ∈ Δ → G3Deriv Γ Δ
  | .var a, _, _, hL, hR => .ax a hL hR
  | .bot, _, _, hL, _ => .botL hL
  | .imp φ ψ, _, _, hL, hR => .impR φ ψ hR (.impL φ ψ (List.mem_cons_of_mem φ hL)
      (id φ List.mem_cons_self List.mem_cons_self) (id ψ List.mem_cons_self List.mem_cons_self))

/-- Inner structural induction for cut elimination when the cut formula is `ψ.imp χ` and the left
premise has been inverted to `e : G3Deriv (ψ :: Γ) (χ :: Δ)`. -/
noncomputable def cutImpRight {ψ χ : PropForm α}
    (ihψ : ∀ {Γ Δ : List (PropForm α)}, G3Deriv Γ (ψ :: Δ) → G3Deriv (ψ :: Γ) Δ → G3Deriv Γ Δ)
    (ihχ : ∀ {Γ Δ : List (PropForm α)}, G3Deriv Γ (χ :: Δ) → G3Deriv (χ :: Γ) Δ → G3Deriv Γ Δ)
    {Γ₂ Δ₂ : List (PropForm α)} (d₂ : G3Deriv Γ₂ Δ₂) {Γ Δ : List (PropForm α)}
    (e : G3Deriv (ψ :: Γ) (χ :: Δ))
    (hΓ₂ : ∀ x ∈ Γ₂, x = ψ.imp χ ∨ x ∈ Γ) (hΔ₂ : ∀ y ∈ Δ₂, y ∈ Δ) : G3Deriv Γ Δ :=
  match d₂ with
  | .ax a hL hR => .ax a ((hΓ₂ (.var a) hL).resolve_left nofun) (hΔ₂ _ hR)
  | .botL h => .botL ((hΓ₂ .bot h).resolve_left nofun)
  | .impR α₂ β₂ h f => .impR α₂ β₂ (hΔ₂ _ h) (cutImpRight ihψ ihχ f
      (e.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto)
        (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto))
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ Or.inr (hEq ▸ List.mem_cons_self))
        fun hx' ↦ (hΓ₂ x hx').imp_right (List.mem_cons_of_mem α₂))
      (fun y hy ↦ by simp only [List.mem_cons] at hy ⊢; exact hy.imp_right (hΔ₂ y)))
  | .impL α₂ β₂ h f₁ f₂ => by
    classical
    have f₁' : G3Deriv Γ (α₂ :: Δ) := cutImpRight ihψ ihχ f₁
      (e.weaken (fun _ hx ↦ hx) (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto))
      hΓ₂ (fun y hy ↦ by simp only [List.mem_cons] at hy ⊢; exact hy.imp_right (hΔ₂ y))
    have f₂' : G3Deriv (β₂ :: Γ) Δ := cutImpRight ihψ ihχ f₂
      (e.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) (fun _ hy ↦ hy))
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ Or.inr (hEq ▸ List.mem_cons_self))
        fun hx' ↦ (hΓ₂ x hx').imp_right (List.mem_cons_of_mem β₂)) hΔ₂
    exact if hEq : α₂.imp β₂ = ψ.imp χ then by
      injection hEq with hα hβ; subst hα hβ
      exact ihχ (ihψ (f₁'.weaken (fun _ hx ↦ hx)
        (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)) e) f₂'
    else .impL α₂ β₂ ((hΓ₂ _ h).resolve_left hEq) f₁' f₂'

/-- Middle structural induction on `d₁` for cut elimination in $\mathrm{G3}$. -/
noncomputable def cutAux (φ : PropForm α)
    (hImp : ∀ {ψ χ : PropForm α}, φ = ψ.imp χ → ∀ {Γ₂ Δ₂ : List (PropForm α)}, G3Deriv Γ₂ Δ₂ →
      ∀ {Γ Δ : List (PropForm α)}, G3Deriv (ψ :: Γ) (χ :: Δ) →
        (∀ x ∈ Γ₂, x = ψ.imp χ ∨ x ∈ Γ) → (∀ y ∈ Δ₂, y ∈ Δ) → G3Deriv Γ Δ)
    {Γ₁ Δ₁ : List (PropForm α)} (d₁ : G3Deriv Γ₁ Δ₁)
    {Γ₂ Δ₂ : List (PropForm α)} (d₂ : G3Deriv Γ₂ Δ₂) {Γ Δ : List (PropForm α)}
    (hΓ₁ : ∀ x ∈ Γ₁, x ∈ Γ) (hΔ₁ : ∀ y ∈ Δ₁, y = φ ∨ y ∈ Δ)
    (hΓ₂ : ∀ x ∈ Γ₂, x = φ ∨ x ∈ Γ) (hΔ₂ : ∀ y ∈ Δ₂, y ∈ Δ) : G3Deriv Γ Δ :=
  match d₁ with
  | .ax a hL hR => by
    classical
    exact if hEq : PropForm.var a = φ then
      d₂.weaken (fun x hx ↦ (hΓ₂ x hx).elim (fun h ↦ h ▸ hEq ▸ hΓ₁ (.var a) hL) fun h ↦ h) hΔ₂
    else .ax a (hΓ₁ _ hL) ((hΔ₁ _ hR).resolve_left hEq)
  | .botL h => .botL (hΓ₁ _ h)
  | .impL α₁ β₁ h e₁ e₂ => .impL α₁ β₁ (hΓ₁ _ h)
      (cutAux φ hImp e₁ d₂ hΓ₁
        (fun y hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ Or.inr (hEq ▸ List.mem_cons_self))
          fun hy' ↦ (hΔ₁ y hy').imp_right (List.mem_cons_of_mem α₁))
        hΓ₂ (fun y hy ↦ List.mem_cons_of_mem α₁ (hΔ₂ y hy)))
      (cutAux φ hImp e₂ d₂
        (fun x hx ↦ by simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hΓ₁ x)) hΔ₁
        (fun x hx ↦ (hΓ₂ x hx).imp_right (List.mem_cons_of_mem β₁)) hΔ₂)
  | .impR α₁ β₁ h e => by
    classical
    have e' : G3Deriv (α₁ :: Γ) (β₁ :: Δ) := cutAux φ hImp e d₂
      (fun x hx ↦ by simp only [List.mem_cons] at hx ⊢; exact hx.imp_right (hΓ₁ x))
      (fun y hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ Or.inr (hEq ▸ List.mem_cons_self))
        fun hy' ↦ (hΔ₁ y hy').imp_right (List.mem_cons_of_mem β₁))
      (fun x hx ↦ (hΓ₂ x hx).imp_right (List.mem_cons_of_mem α₁))
      (fun y hy ↦ List.mem_cons_of_mem β₁ (hΔ₂ y hy))
    exact if hEq : α₁.imp β₁ = φ then hImp hEq.symm d₂ e' (hEq ▸ hΓ₂) hΔ₂
    else .impR α₁ β₁ ((hΔ₁ _ h).resolve_left hEq) e'

/-- Admissibility of the Cut rule in $\mathrm{G3}$, proved by outer structural induction on `φ`. -/
noncomputable def cut : ∀ (φ : PropForm α) {Γ Δ : List (PropForm α)},
    G3Deriv Γ (φ :: Δ) → G3Deriv (φ :: Γ) Δ → G3Deriv Γ Δ
  | .var a, _, _, d₁, d₂ => cutAux (.var a) (by intro _ _ hEq; nomatch hEq) d₁ d₂
      (fun _ hx ↦ hx) (fun _ ↦ List.mem_cons.mp) (fun _ ↦ List.mem_cons.mp) (fun _ hy ↦ hy)
  | .bot, _, _, d₁, d₂ => cutAux .bot (by intro _ _ hEq; nomatch hEq) d₁ d₂
      (fun _ hx ↦ hx) (fun _ ↦ List.mem_cons.mp) (fun _ ↦ List.mem_cons.mp) (fun _ hy ↦ hy)
  | .imp ψ χ, _, _, d₁, d₂ => cutAux (ψ.imp χ)
      (fun {_ _} hEq {_ _} d₂' {_ _} e' hΓ₂' hΔ₂' ↦ by
        injection hEq with hψ hχ; subst hψ hχ; exact cutImpRight (cut ψ) (cut χ) d₂' e' hΓ₂' hΔ₂')
      d₁ d₂ (fun _ hx ↦ hx) (fun _ ↦ List.mem_cons.mp) (fun _ ↦ List.mem_cons.mp) (fun _ hy ↦ hy)

/-- Invertibility of right implication in $\mathrm{G3}$. -/
noncomputable def invImpR {φ ψ : PropForm α} {Γ Δ : List (PropForm α)}
    (d : G3Deriv Γ ((φ.imp ψ) :: Δ)) : G3Deriv (φ :: Γ) (ψ :: Δ) :=
  cut (φ.imp ψ)
    (d.weaken (fun _ hx ↦ List.mem_cons_of_mem φ hx)
      (fun _ hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
        fun hy' ↦ List.mem_cons_of_mem (φ.imp ψ) (List.mem_cons_of_mem ψ hy')))
    (.impL φ ψ List.mem_cons_self
      (id φ (List.mem_cons_of_mem (φ.imp ψ) List.mem_cons_self) List.mem_cons_self)
      (id ψ List.mem_cons_self List.mem_cons_self))

/-- Translates any $\mathrm{G3}$-derivation into a cut-free $\mathfrak{LK}$-derivation. -/
noncomputable def toLKDeriv {Γ Δ : List (PropForm α)} : G3Deriv Γ Δ → LKDeriv Γ Δ
  | .ax a hL hR => LKDeriv.contractMemR hR (LKDeriv.contractMemL hL (LKDeriv.idFull (.var a) Γ Δ))
  | .botL h => LKDeriv.contractMemL h (LKDeriv.botLFull Γ Δ)
  | .impL φ ψ h d₁ d₂ =>
    LKDeriv.contractMemL h
      (LKDeriv.contractListR _ (fun _ hx ↦ hx) (.impL φ ψ d₁.toLKDeriv d₂.toLKDeriv))
  | .impR φ ψ h d => LKDeriv.contractMemR h (.impR φ ψ d.toLKDeriv)

/-- Every $\mathfrak{LK}$-derivation produced by `G3Deriv.toLKDeriv` is cut-free. -/
@[simp] theorem isCutFree_toLKDeriv {Γ Δ : List (PropForm α)} (d : G3Deriv Γ Δ) :
    d.toLKDeriv.IsCutFree := by induction d <;> simp_all [toLKDeriv]

/-- Derived right verum rule in $\mathrm{G3}$ whenever `PropForm.top ∈ Δ`. -/
def topR {Γ Δ : List (PropForm α)} (h : .top ∈ Δ) : G3Deriv Γ Δ :=
  .impR .bot .bot h (.botL List.mem_cons_self)

/-- Derived right negation rule in $\mathrm{G3}$ whenever `φ.neg ∈ Δ`. -/
def negR (φ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.neg ∈ Δ)
    (d : G3Deriv (φ :: Γ) Δ) : G3Deriv Γ Δ :=
  .impR φ .bot h (d.weaken (fun _ hx ↦ hx) fun _ hy ↦ List.mem_cons_of_mem .bot hy)

/-- Derived left negation rule in $\mathrm{G3}$ whenever `φ.neg ∈ Γ`. -/
def negL (φ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.neg ∈ Γ)
    (d : G3Deriv Γ (φ :: Δ)) : G3Deriv Γ Δ :=
  .impL φ .bot h d (.botL List.mem_cons_self)

/-- Derived right disjunction rule in $\mathrm{G3}$ for `φ.or ψ ∈ Δ`. -/
def orR (φ ψ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.or ψ ∈ Δ)
    (d : G3Deriv Γ (φ :: ψ :: Δ)) : G3Deriv Γ Δ :=
  .impR (φ.imp .bot) ψ h (.impL φ .bot List.mem_cons_self
    (d.weaken (fun _ hx ↦ List.mem_cons_of_mem (φ.imp .bot) hx) fun _ hy ↦ hy)
    (.botL List.mem_cons_self))

/-- Derived left disjunction rule in $\mathrm{G3}$ for `φ.or ψ ∈ Γ`. -/
def orL (φ ψ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.or ψ ∈ Γ)
    (d₁ : G3Deriv (φ :: Γ) Δ) (d₂ : G3Deriv (ψ :: Γ) Δ) : G3Deriv Γ Δ :=
  .impL (φ.imp .bot) ψ h (.impR φ .bot List.mem_cons_self
    (d₁.weaken (fun _ hx ↦ hx) fun _ hy ↦
      List.mem_cons_of_mem .bot (List.mem_cons_of_mem (φ.imp .bot) hy))) d₂

/-- Derived right conjunction rule in $\mathrm{G3}$ for `φ.and ψ ∈ Δ`. -/
def andR (φ ψ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.and ψ ∈ Δ)
    (d₁ : G3Deriv Γ (φ :: Δ)) (d₂ : G3Deriv Γ (ψ :: Δ)) : G3Deriv Γ Δ :=
  .impR (φ.imp (ψ.imp .bot)) .bot h
    (.impL φ (ψ.imp .bot) List.mem_cons_self
      (d₁.weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx) fun _ hy ↦
        (List.mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ List.mem_cons_self) fun hy' ↦
          List.mem_cons_of_mem φ (List.mem_cons_of_mem .bot hy'))
      (.impL ψ .bot List.mem_cons_self
        (d₂.weaken (fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          fun _ hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ List.mem_cons_self) fun hy' ↦
            List.mem_cons_of_mem ψ (List.mem_cons_of_mem .bot hy'))
        (.botL List.mem_cons_self)))

/-- Derived left conjunction rule in $\mathrm{G3}$ for `φ.and ψ ∈ Γ`. -/
def andL (φ ψ : PropForm α) {Γ Δ : List (PropForm α)} (h : φ.and ψ ∈ Γ)
    (d : G3Deriv (φ :: ψ :: Γ) Δ) : G3Deriv Γ Δ :=
  .impL (φ.imp (ψ.imp .bot)) .bot h
    (.impR φ (ψ.imp .bot) List.mem_cons_self (.impR ψ .bot List.mem_cons_self
      (d.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦
        List.mem_cons_of_mem .bot (List.mem_cons_of_mem (ψ.imp .bot) (List.mem_cons_of_mem _ hy)))))
    (.botL List.mem_cons_self)

private lemma sequentVars_impL_fst {φ ψ : PropForm α} {Γ Δ : List (PropForm α)}
    (h : φ.imp ψ ∈ Γ) : PropForm.sequentVars Γ (φ :: Δ) = PropForm.sequentVars Γ Δ :=
  (PropForm.sequentVars_cons_right Γ φ Δ).trans (Set.union_eq_self_of_subset_left
    (Set.subset_union_left.trans (PropForm.varSet_subset_sequentVars_left h)))

private lemma sequentVars_impL_snd {φ ψ : PropForm α} {Γ Δ : List (PropForm α)}
    (h : φ.imp ψ ∈ Γ) : PropForm.sequentVars (ψ :: Γ) Δ = PropForm.sequentVars Γ Δ :=
  (PropForm.sequentVars_cons_left ψ Γ Δ).trans (Set.union_eq_self_of_subset_left
    (Set.subset_union_right.trans (PropForm.varSet_subset_sequentVars_left h)))

private lemma sequentVars_impR_absorb {φ ψ : PropForm α} {Γ Δ : List (PropForm α)}
    (h : φ.imp ψ ∈ Δ) : PropForm.sequentVars (φ :: Γ) (ψ :: Δ) = PropForm.sequentVars Γ Δ := by
  rw [PropForm.sequentVars_cons_left, PropForm.sequentVars_cons_right,
    Set.union_eq_self_of_subset_left
      (Set.subset_union_right.trans (PropForm.varSet_subset_sequentVars_right h)),
    Set.union_eq_self_of_subset_left
      (Set.subset_union_left.trans (PropForm.varSet_subset_sequentVars_right h))]

private lemma part_cons_left {x₀ : PropForm α} {xs xs₁ xs₂ : List (PropForm α)}
    (h : ∀ x ∈ xs, x ∈ xs₁ ∨ x ∈ xs₂) : ∀ x ∈ x₀ :: xs, x ∈ (x₀ :: xs₁) ∨ x ∈ xs₂ :=
  fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ Or.inl (hEq ▸ List.mem_cons_self))
    fun hx' ↦ (h x hx').imp_left (List.mem_cons_of_mem x₀)

private lemma part_cons_right {x₀ : PropForm α} {xs xs₁ xs₂ : List (PropForm α)}
    (h : ∀ x ∈ xs, x ∈ xs₁ ∨ x ∈ xs₂) : ∀ x ∈ x₀ :: xs, x ∈ xs₁ ∨ x ∈ (x₀ :: xs₂) :=
  fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ Or.inr (hEq ▸ List.mem_cons_self))
    fun hx' ↦ (h x hx').imp_right (List.mem_cons_of_mem x₀)

/-- Maehara's Sequent-Partition Lemma: given any $\mathrm{G3}$-derivation of `Γ ⇒ Δ` and any
covering partition `Γ ⊆ Γ₁ ∪ Γ₂`, `Δ ⊆ Δ₁ ∪ Δ₂`, there exists a Maehara interpolant `θ` whose
propositional variables occur in both `(Γ₁, Δ₁)` and `(Γ₂, Δ₂)` such that `Γ₁ ⇒ θ :: Δ₁` and
`θ :: Γ₂ ⇒ Δ₂` are both $\mathrm{G3}$-provable. -/
theorem exists_maehara_interpolant {Γ Δ : List (PropForm α)} (d : G3Deriv Γ Δ)
    (Γ₁ Γ₂ Δ₁ Δ₂ : List (PropForm α))
    (hΓ : ∀ x ∈ Γ, x ∈ Γ₁ ∨ x ∈ Γ₂) (hΔ : ∀ y ∈ Δ, y ∈ Δ₁ ∨ y ∈ Δ₂) :
    ∃ θ : PropForm α,
      θ.varSet ⊆ PropForm.sequentVars Γ₁ Δ₁ ∩ PropForm.sequentVars Γ₂ Δ₂ ∧
        PropForm.G3Proves Γ₁ (θ :: Δ₁) ∧ PropForm.G3Proves (θ :: Γ₂) Δ₂ := by
  induction d generalizing Γ₁ Γ₂ Δ₁ Δ₂ with
  | ax a hL hR =>
    rcases hΓ (.var a) hL with hL₁ | hL₂ <;> rcases hΔ (.var a) hR with hR₁ | hR₂
    · exact ⟨.bot, by simp, ⟨.ax a hL₁ (List.mem_cons_of_mem .bot hR₁)⟩, ⟨.botL List.mem_cons_self⟩⟩
    · exact ⟨.var a, Set.subset_inter (PropForm.varSet_subset_sequentVars_left hL₁)
        (PropForm.varSet_subset_sequentVars_right hR₂),
        ⟨.ax a hL₁ List.mem_cons_self⟩, ⟨.ax a List.mem_cons_self hR₂⟩⟩
    · refine ⟨(PropForm.var a).neg, ?_,
        ⟨negR (.var a) List.mem_cons_self (.ax a List.mem_cons_self (List.mem_cons_of_mem _ hR₁))⟩,
        ⟨negL (.var a) List.mem_cons_self (.ax a (List.mem_cons_of_mem _ hL₂) List.mem_cons_self)⟩⟩
      rw [PropForm.varSet_neg]
      exact Set.subset_inter (PropForm.varSet_subset_sequentVars_right hR₁)
        (PropForm.varSet_subset_sequentVars_left hL₂)
    · exact ⟨PropForm.top, by simp, ⟨topR List.mem_cons_self⟩,
        ⟨.ax a (List.mem_cons_of_mem _ hL₂) hR₂⟩⟩
  | botL h =>
    rcases hΓ .bot h with h₁ | h₂
    · exact ⟨.bot, by simp, ⟨.botL h₁⟩, ⟨.botL List.mem_cons_self⟩⟩
    · exact ⟨PropForm.top, by simp, ⟨topR List.mem_cons_self⟩, ⟨.botL (List.mem_cons_of_mem _ h₂)⟩⟩
  | impL φ ψ h _ _ ih₁ ih₂ =>
    rcases hΓ (φ.imp ψ) h with h₁ | h₂
    · obtain ⟨θ₁, hθ₁, ⟨e₁L⟩, ⟨e₁R⟩⟩ := ih₁ Γ₁ Γ₂ (φ :: Δ₁) Δ₂ hΓ (part_cons_left hΔ)
      obtain ⟨θ₂, hθ₂, ⟨e₂L⟩, ⟨e₂R⟩⟩ := ih₂ (ψ :: Γ₁) Γ₂ Δ₁ Δ₂ (part_cons_left hΓ) hΔ
      rw [sequentVars_impL_fst h₁] at hθ₁; rw [sequentVars_impL_snd h₁] at hθ₂
      refine ⟨θ₁.or θ₂, by rw [PropForm.varSet_or]; exact Set.union_subset hθ₁ hθ₂, ?_, ?_⟩
      · refine ⟨orR θ₁ θ₂ List.mem_cons_self (.impL φ ψ h₁ ?_ ?_)⟩
        · exact e₁L.weaken (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto
        · exact e₂L.weaken (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto
      · exact ⟨orL θ₁ θ₂ List.mem_cons_self
          (e₁R.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy)
          (e₂R.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy)⟩
    · obtain ⟨θ₁, hθ₁, ⟨e₁L⟩, ⟨e₁R⟩⟩ := ih₁ Γ₁ Γ₂ Δ₁ (φ :: Δ₂) hΓ (part_cons_right hΔ)
      obtain ⟨θ₂, hθ₂, ⟨e₂L⟩, ⟨e₂R⟩⟩ := ih₂ Γ₁ (ψ :: Γ₂) Δ₁ Δ₂ (part_cons_right hΓ) hΔ
      rw [sequentVars_impL_fst h₂] at hθ₁; rw [sequentVars_impL_snd h₂] at hθ₂
      refine ⟨θ₁.and θ₂, by rw [PropForm.varSet_and]; exact Set.union_subset hθ₁ hθ₂, ?_, ?_⟩
      · exact ⟨andR θ₁ θ₂ List.mem_cons_self
          (e₁L.weaken (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)
          (e₂L.weaken (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)⟩
      · refine ⟨andL θ₁ θ₂ List.mem_cons_self (.impL φ ψ
          (List.mem_cons_of_mem θ₁ (List.mem_cons_of_mem θ₂ (List.mem_cons_of_mem _ h₂))) ?_ ?_)⟩
        · exact e₁R.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy
        · exact e₂R.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy
  | impR φ ψ h _ ih =>
    rcases hΔ (φ.imp ψ) h with h₁ | h₂
    · obtain ⟨θ, hθ, ⟨eL⟩, hR⟩ :=
        ih (φ :: Γ₁) Γ₂ (ψ :: Δ₁) Δ₂ (part_cons_left hΓ) (part_cons_left hΔ)
      rw [sequentVars_impR_absorb h₁] at hθ
      exact ⟨θ, hθ, ⟨.impR φ ψ (List.mem_cons_of_mem θ h₁)
        (eL.weaken (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)⟩, hR⟩
    · obtain ⟨θ, hθ, hL, ⟨eR⟩⟩ :=
        ih Γ₁ (φ :: Γ₂) Δ₁ (ψ :: Δ₂) (part_cons_right hΓ) (part_cons_right hΔ)
      rw [sequentVars_impR_absorb h₂] at hθ
      exact ⟨θ, hθ, hL, ⟨.impR φ ψ h₂
        (eR.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy)⟩⟩

end G3Deriv

namespace LKDeriv

variable {α : Type u}

/-- Translates any $\mathfrak{LK}$-derivation (including cuts) into a $\mathrm{G3}$-derivation. -/
noncomputable def toG3Deriv {Γ Δ : List (PropForm α)} : LKDeriv Γ Δ → G3Deriv Γ Δ
  | .id φ => G3Deriv.id φ List.mem_cons_self List.mem_cons_self
  | .botL => .botL List.mem_cons_self
  | .weakL φ d => d.toG3Deriv.weaken (fun _ hx ↦ List.mem_cons_of_mem φ hx) (fun _ hy ↦ hy)
  | .weakR φ d => d.toG3Deriv.weaken (fun _ hx ↦ hx) (fun _ hy ↦ List.mem_cons_of_mem φ hy)
  | .contrL _ d =>
    d.toG3Deriv.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) (fun _ hy ↦ hy)
  | .contrR _ d =>
    d.toG3Deriv.weaken (fun _ hx ↦ hx) (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)
  | .exchL _ _ _ _ d => d.toG3Deriv.weaken
      (fun _ hx ↦ by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto) (fun _ hy ↦ hy)
  | .exchR _ _ _ _ d => d.toG3Deriv.weaken (fun _ hx ↦ hx)
      (fun _ hy ↦ by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
  | .impL φ ψ d₁ d₂ => .impL φ ψ List.mem_cons_self
      (d₁.toG3Deriv.weaken (fun _ hx ↦ List.mem_cons_of_mem (φ.imp ψ) hx)
        (fun _ hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          fun hy' ↦ List.mem_cons_of_mem φ (List.mem_append_left _ hy')))
      (d₂.toG3Deriv.weaken (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto)
        (fun _ hy ↦ List.mem_append_right _ hy))
  | .impR φ ψ d => .impR φ ψ List.mem_cons_self
      (d.toG3Deriv.weaken (fun _ hx ↦ hx) (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto))
  | .cut φ d₁ d₂ => G3Deriv.cut φ
      (d₁.toG3Deriv.weaken (fun _ hx ↦ hx)
        (fun _ hy ↦ (List.mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          fun hy' ↦ List.mem_cons_of_mem φ (List.mem_append_left _ hy')))
      (d₂.toG3Deriv.weaken (fun _ hx ↦ hx) (fun _ hy ↦ List.mem_append_right _ hy))

/-- Gentzen's Hauptsatz (Constructive Cut Elimination) on derivations `LKDeriv Γ Δ`. -/
noncomputable def elimCut {Γ Δ : List (PropForm α)} (d : LKDeriv Γ Δ) : LKDeriv Γ Δ :=
  d.toG3Deriv.toLKDeriv

/-- The derivation `d.elimCut` produced by cut elimination is always cut-free. -/
@[simp] theorem isCutFree_elimCut {Γ Δ : List (PropForm α)} (d : LKDeriv Γ Δ) :
    d.elimCut.IsCutFree := d.toG3Deriv.isCutFree_toLKDeriv

/-- Asserts that every formula occurring in any sequent of a derivation tree satisfies `P`. -/
@[simp] def ForallFormulas (P : PropForm α → Prop) {Γ Δ : List (PropForm α)} : LKDeriv Γ Δ → Prop
  | .id _ | .botL => ∀ χ ∈ Γ ++ Δ, P χ
  | .weakL _ d | .weakR _ d | .contrL _ d | .contrR _ d
  | .exchL _ _ _ _ d | .exchR _ _ _ _ d | .impR _ _ d => (∀ χ ∈ Γ ++ Δ, P χ) ∧ d.ForallFormulas P
  | .impL _ _ d₁ d₂ | .cut _ d₁ d₂ =>
      (∀ χ ∈ Γ ++ Δ, P χ) ∧ d₁.ForallFormulas P ∧ d₂.ForallFormulas P

/-- Monotonicity of `LKDeriv.ForallFormulas` in the formula predicate. -/
theorem ForallFormulas.mono {P Q : PropForm α → Prop} (hPQ : ∀ χ, P χ → Q χ)
    {Γ Δ : List (PropForm α)} {d : LKDeriv Γ Δ} (hd : d.ForallFormulas P) :
    d.ForallFormulas Q := by
  induction d with
  | id _ | botL => exact fun χ hχ ↦ hPQ χ (hd χ hχ)
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ _ _ ih | exchR _ _ _ _ _ ih | impR _ _ _ ih =>
    exact ⟨fun χ hχ ↦ hPQ χ (hd.1 χ hχ), ih hd.2⟩
  | impL _ _ _ _ ih₁ ih₂ | cut _ _ _ ih₁ ih₂ =>
    exact ⟨fun χ hχ ↦ hPQ χ (hd.1 χ hχ), ih₁ hd.2.1, ih₂ hd.2.2⟩

/-- Every derivation tree contains at least one leaf axiom formula satisfying `P`. -/
theorem ForallFormulas.exists_formula {P : PropForm α → Prop}
    {Γ Δ : List (PropForm α)} (d : LKDeriv Γ Δ) (hd : d.ForallFormulas P) : ∃ χ, P χ := by
  induction d with
  | id φ => exact ⟨φ, hd φ (by simp)⟩
  | botL => exact ⟨.bot, hd .bot (by simp)⟩
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ _ _ ih | exchR _ _ _ _ _ ih | impR _ _ _ ih => exact ih hd.2
  | impL _ _ _ _ ih₁ _ | cut _ _ _ ih₁ _ => exact ih₁ hd.2.1

/-- Gentzen's Subformula Property: in any cut-free derivation `d : LKDeriv Γ Δ`, every formula
occurring in any sequent of `d` is a syntactic subformula of some formula in `Γ ++ Δ`. -/
theorem IsCutFree.forallFormulas_subformula {Γ Δ : List (PropForm α)} {d : LKDeriv Γ Δ}
    (hcf : d.IsCutFree) :
    d.ForallFormulas (fun χ ↦ ∃ ψ ∈ Γ ++ Δ, PropForm.IsSubformula χ ψ) := by
  induction d with
  | id _ | botL => exact fun χ hχ ↦ ⟨χ, hχ, .refl χ⟩
  | weakL _ _ ih | weakR _ _ ih | contrL _ _ ih | contrR _ _ ih
  | exchL _ _ _ _ _ ih | exchR _ _ _ _ _ ih =>
    refine ⟨fun χ hχ ↦ ⟨χ, hχ, .refl χ⟩, (ih hcf).mono fun χ ⟨ψ, hψ, hsub⟩ ↦ ⟨ψ, ?_, hsub⟩⟩
    simp only [List.mem_append, List.mem_cons] at hψ ⊢; tauto
  | impL φ₁ φ₂ _ _ ih₁ ih₂ =>
    refine ⟨fun χ hχ ↦ ⟨χ, hχ, .refl χ⟩, (ih₁ hcf.1).mono fun χ ⟨ψ, hψ, hsub⟩ ↦ ?_,
      (ih₂ hcf.2).mono fun χ ⟨ψ, hψ, hsub⟩ ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hψ; rcases hψ with hΓ | hEq | hΔ₁
      · exact ⟨ψ, List.mem_append_left _ (List.mem_cons_of_mem _ hΓ), hsub⟩
      · exact ⟨.imp φ₁ φ₂, List.mem_append_left _ List.mem_cons_self, (hEq ▸ hsub).imp_left φ₂⟩
      · exact ⟨ψ, List.mem_append_right _ (List.mem_append_left _ hΔ₁), hsub⟩
    · simp only [List.mem_append, List.mem_cons] at hψ; rcases hψ with (hEq | hΓ) | hΔ₂
      · exact ⟨.imp φ₁ φ₂, List.mem_append_left _ List.mem_cons_self, (hEq ▸ hsub).imp_right φ₁⟩
      · exact ⟨ψ, List.mem_append_left _ (List.mem_cons_of_mem _ hΓ), hsub⟩
      · exact ⟨ψ, List.mem_append_right _ (List.mem_append_right _ hΔ₂), hsub⟩
  | impR φ₁ φ₂ _ ih =>
    refine ⟨fun χ hχ ↦ ⟨χ, hχ, .refl χ⟩, (ih hcf).mono fun χ ⟨ψ, hψ, hsub⟩ ↦ ?_⟩
    simp only [List.mem_append, List.mem_cons] at hψ; rcases hψ with (hEq | hΓ) | (hEq | hΔ)
    · exact ⟨.imp φ₁ φ₂, List.mem_append_right _ List.mem_cons_self, (hEq ▸ hsub).imp_left φ₂⟩
    · exact ⟨ψ, List.mem_append_left _ hΓ, hsub⟩
    · exact ⟨.imp φ₁ φ₂, List.mem_append_right _ List.mem_cons_self, (hEq ▸ hsub).imp_right φ₁⟩
    · exact ⟨ψ, List.mem_append_right _ (List.mem_cons_of_mem _ hΔ), hsub⟩
  | cut _ _ _ => exact False.elim hcf

/-- No cut-free derivation of the empty sequent `[] ⇒ []` exists. -/
theorem not_isCutFree_nil_nil (d : LKDeriv ([] : List (PropForm α)) []) : ¬ d.IsCutFree :=
  fun hcf ↦ let ⟨_, _, hψ, _⟩ := ForallFormulas.exists_formula d hcf.forallFormulas_subformula
    nomatch hψ

/-- Syntactic Consistency of $\mathfrak{LK}$: `LKDeriv [] []` is empty. -/
theorem isEmpty_nil_nil : IsEmpty (LKDeriv ([] : List (PropForm α)) []) :=
  ⟨fun d ↦ not_isCutFree_nil_nil d.elimCut d.isCutFree_elimCut⟩

/-- Positive witness for `LKDeriv.IsCutFree` over `Bool`. -/
theorem exists_isCutFree_bool : ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), d.IsCutFree :=
  ⟨[.var true], [.var true], .id (.var true), trivial⟩

/-- Negative witness for `LKDeriv.IsCutFree` over `Bool`. -/
theorem exists_not_isCutFree_bool :
    ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), ¬ d.IsCutFree :=
  ⟨[.var true], [.var true],
    .cut (.var true) (Δ₁ := []) (Δ₂ := [.var true]) (.id (.var true))
      (.weakL (.var true) (.id (.var true))), fun h ↦ h⟩

/-- Modus ponens `(φ → ψ), φ ⇒ ψ` as an explicit minimal (`IsLM`) derivation tree. -/
def modusPonensLM (φ ψ : PropForm α) : LKDeriv [φ.imp ψ, φ] [ψ] :=
  .impL φ ψ (Δ₁ := []) (Δ₂ := [ψ]) (.id φ)
    (.exchL [] [] φ ψ (.weakL φ (.id ψ)))

/-- `LKDeriv.modusPonensLM` belongs to the minimal calculus `IsLM`. -/
@[simp] theorem isLM_modusPonensLM (φ ψ : PropForm α) : (modusPonensLM φ ψ).IsLM :=
  ⟨rfl, Nat.le_refl 1, trivial, Nat.le_refl 1, Nat.le_refl 1, trivial⟩

/-- Positive witness for `LKDeriv.IsLM` over `Bool` exercising `impL`, `exchL`, and `weakL`. -/
theorem exists_isLM_bool : ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), d.IsLM :=
  ⟨[(PropForm.var true).imp (.var false), .var true], [.var false],
    modusPonensLM (.var true) (.var false), isLM_modusPonensLM _ _⟩

/-- Negative witness for `LKDeriv.IsLM` over `Bool` (`botL` is intuitionistic, not minimal). -/
theorem exists_not_isLM_bool : ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), ¬ d.IsLM :=
  ⟨[.bot], [], .botL, fun h ↦ h⟩

/-- Positive witness for `LKDeriv.IsLI` over `Bool` exercising `impL` and `botL`. -/
theorem exists_isLI_bool : ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), d.IsLI :=
  ⟨[(PropForm.var true).imp .bot, .var true], [],
    .impL (.var true) .bot (Δ₁ := []) (Δ₂ := []) (.id (.var true))
      (.exchL [] [] (.var true) .bot (.weakL (.var true) .botL)),
    ⟨rfl, Nat.zero_le 1, trivial, Nat.zero_le 1, Nat.zero_le 1, trivial⟩⟩

/-- Negative witness for `LKDeriv.IsLI` over `Bool` (right contraction is classical-only). -/
theorem exists_not_isLI_bool : ∃ (Γ Δ : List (PropForm Bool)) (d : LKDeriv Γ Δ), ¬ d.IsLI :=
  ⟨[.var true], [.var true], .contrR (.var true) (.weakR (.var true) (.id (.var true))), fun h ↦ h⟩

end LKDeriv

namespace PropForm

variable {α : Type u}

/-- Gentzen's Hauptsatz: $\mathfrak{LK}$-provability coincides with cut-free provability. -/
theorem lkProves_iff_lkCutFreeProves (Γ Δ : List (PropForm α)) :
    LKProves Γ Δ ↔ LKCutFreeProves Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.elimCut, d.isCutFree_elimCut⟩, LKCutFreeProves.lkProves⟩

/-- Equivalence of $\mathfrak{LK}$-provability and structural-free $\mathrm{G3}$-provability. -/
theorem lkProves_iff_g3Proves (Γ Δ : List (PropForm α)) : LKProves Γ Δ ↔ G3Proves Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toG3Deriv⟩, fun ⟨d⟩ ↦ ⟨d.toLKDeriv⟩⟩

/-- Invertibility of right implication for $\mathfrak{LK}$-provability. -/
theorem lkProves_imp_iff (φ ψ : PropForm α) (Γ Δ : List (PropForm α)) :
    LKProves Γ ((φ.imp ψ) :: Δ) ↔ LKProves (φ :: Γ) (ψ :: Δ) :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toG3Deriv.invImpR.toLKDeriv⟩, fun ⟨d⟩ ↦ ⟨d.impR φ ψ⟩⟩

/-- The empty sequent `[] ⇒ []` is not cut-free provable in $\mathfrak{LK}$. -/
theorem not_lkCutFreeProves_nil_nil : ¬ LKCutFreeProves ([] : List (PropForm α)) [] :=
  fun ⟨d, hcf⟩ ↦ d.not_isCutFree_nil_nil hcf

/-- The empty sequent `[] ⇒ []` is not provable in $\mathfrak{LK}$. -/
theorem not_lkProves_nil_nil : ¬ LKProves ([] : List (PropForm α)) [] :=
  fun ⟨d⟩ ↦ LKDeriv.isEmpty_nil_nil.false d

/-- The empty sequent `[] ⇒ []` is not provable in $\mathfrak{LI}$. -/
theorem not_liProves_nil_nil : ¬ LIProves ([] : List (PropForm α)) [] :=
  fun h ↦ not_lkProves_nil_nil h.lkProves

/-- The empty sequent `[] ⇒ []` is not provable in $\mathfrak{LM}$. -/
theorem not_lmProves_nil_nil : ¬ LMProves ([] : List (PropForm α)) [] :=
  fun h ↦ not_liProves_nil_nil h.liProves

/-- Modus ponens `[φ.imp ψ, φ] ⇒ [ψ]` is provable in minimal logic $\mathfrak{LM}$. -/
theorem lmProves_modus_ponens (φ ψ : PropForm α) : LMProves [φ.imp ψ, φ] [ψ] :=
  ⟨LKDeriv.modusPonensLM φ ψ, LKDeriv.isLM_modusPonensLM φ ψ⟩

/-- Modus ponens `[φ.imp ψ, φ] ⇒ [ψ]` is provable in intuitionistic logic $\mathfrak{LI}$. -/
theorem liProves_modus_ponens (φ ψ : PropForm α) : LIProves [φ.imp ψ, φ] [ψ] :=
  (lmProves_modus_ponens φ ψ).liProves

/-- Maehara's Sequent-Partition Interpolation Theorem for $\mathfrak{LK}$: any provable sequent
`(Γ₁ ++ Γ₂) ⇒ (Δ₁ ++ Δ₂)` admits a cut-free interpolant `θ` in their common vocabulary. -/
theorem exists_maehara_interpolant_of_lkProves {Γ₁ Γ₂ Δ₁ Δ₂ : List (PropForm α)}
    (h : LKProves (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)) :
    ∃ θ : PropForm α,
      θ.varSet ⊆ sequentVars Γ₁ Δ₁ ∩ sequentVars Γ₂ Δ₂ ∧
        LKCutFreeProves Γ₁ (θ :: Δ₁) ∧ LKCutFreeProves (θ :: Γ₂) Δ₂ := by
  rcases h with ⟨d⟩
  obtain ⟨θ, hθ, ⟨d₁⟩, ⟨d₂⟩⟩ :=
    d.toG3Deriv.exists_maehara_interpolant Γ₁ Γ₂ Δ₁ Δ₂
      (fun _ hx ↦ List.mem_append.mp hx) (fun _ hy ↦ List.mem_append.mp hy)
  exact ⟨θ, hθ, ⟨d₁.toLKDeriv, d₁.isCutFree_toLKDeriv⟩, ⟨d₂.toLKDeriv, d₂.isCutFree_toLKDeriv⟩⟩

/-- Syntactic Craig Interpolation (`[φ] ⇒ [ψ]` form) for $\mathfrak{LK}$: yields `θ` in
`φ.varSet ∩ ψ.varSet` with cut-free proofs of `[φ] ⇒ [θ]` and `[θ] ⇒ [ψ]`. -/
theorem exists_craig_interpolant_of_lkProves_sequent {φ ψ : PropForm α} (h : LKProves [φ] [ψ]) :
    ∃ θ : PropForm α,
      θ.varSet ⊆ φ.varSet ∩ ψ.varSet ∧ LKCutFreeProves [φ] [θ] ∧ LKCutFreeProves [θ] [ψ] := by
  obtain ⟨θ, hθ, h₁, h₂⟩ :=
    exists_maehara_interpolant_of_lkProves (Γ₁ := [φ]) (Γ₂ := []) (Δ₁ := []) (Δ₂ := [ψ]) h
  simp only [sequentVars_cons_left, sequentVars_cons_right, sequentVars_nil_nil,
    Set.union_empty] at hθ
  exact ⟨θ, hθ, h₁, h₂⟩

/-- Syntactic Craig Interpolation (`[] ⇒ [φ.imp ψ]` form) for $\mathfrak{LK}$: yields `θ` in
`φ.varSet ∩ ψ.varSet` with cut-free proofs of `[] ⇒ [φ.imp θ]` and `[] ⇒ [θ.imp ψ]`. -/
theorem exists_craig_interpolant_of_lkProves {φ ψ : PropForm α} (h : LKProves [] [φ.imp ψ]) :
    ∃ θ : PropForm α,
      θ.varSet ⊆ φ.varSet ∩ ψ.varSet ∧
        LKCutFreeProves [] [φ.imp θ] ∧ LKCutFreeProves [] [θ.imp ψ] := by
  obtain ⟨θ, hθ, ⟨d₁, hcf₁⟩, ⟨d₂, hcf₂⟩⟩ :=
    exists_craig_interpolant_of_lkProves_sequent ((lkProves_imp_iff φ ψ [] []).mp h)
  exact ⟨θ, hθ, ⟨d₁.impR φ θ, hcf₁⟩, ⟨d₂.impR θ ψ, hcf₂⟩⟩

/-- Distinct atomic variables `true` and `false` over `Bool` are not derivable from one another in
$\mathrm{G3}$. -/
theorem not_g3Proves_var_true_var_false : ¬ G3Proves [.var true] [.var false] := by
  rintro ⟨d⟩; cases d with
  | ax a hL hR =>
    simp only [List.mem_singleton, var.injEq] at hL hR
    exact Bool.false_ne_true (hR.symm.trans hL)
  | botL h | impL _ _ h _ _ | impR _ _ h _ => simp at h

/-- Positive witness for `PropForm.G3Proves` over `Bool`. -/
theorem exists_g3Proves_bool : ∃ Γ Δ : List (PropForm Bool), G3Proves Γ Δ :=
  ⟨[.var true], [.var true], ⟨.ax true List.mem_cons_self List.mem_cons_self⟩⟩

/-- Negative witness for `PropForm.G3Proves` over `Bool` separating distinct atomic variables. -/
theorem exists_not_g3Proves_bool : ∃ Γ Δ : List (PropForm Bool), ¬ G3Proves Γ Δ :=
  ⟨[.var true], [.var false], not_g3Proves_var_true_var_false⟩

/-- Positive witness for `PropForm.LKProves` over `Bool`. -/
theorem exists_lkProves_bool : ∃ Γ Δ : List (PropForm Bool), LKProves Γ Δ :=
  ⟨[.var true], [.var true], ⟨.id (.var true)⟩⟩

/-- Negative witness for `PropForm.LKProves` over `Bool` separating distinct atomic variables. -/
theorem exists_not_lkProves_bool : ∃ Γ Δ : List (PropForm Bool), ¬ LKProves Γ Δ :=
  ⟨[.var true], [.var false], fun h ↦
    not_g3Proves_var_true_var_false ((lkProves_iff_g3Proves _ _).mp h)⟩

/-- Active non-vacuity witness for syntactic Craig interpolation over `ℕ`: `(p₀ ∧ p₁) → (p₁ ∨ p₂)`
with incomparable variable sets `{0, 1}` and `{1, 2}` admits a cut-free interpolant on `{1}`. -/
theorem exists_craig_interpolant_witness_nat :
    ∃ θ : PropForm ℕ,
      θ.varSet ⊆ ({1} : Set ℕ) ∧
        LKCutFreeProves [] [((var 0).and (var 1)).imp θ] ∧
        LKCutFreeProves [] [θ.imp ((var 1).or (var 2))] := by
  have hprov : LKProves [] [((var 0 : PropForm ℕ).and (var 1)).imp ((var 1).or (var 2))] := by
    rw [lkProves_iff_g3Proves]
    exact ⟨.impR _ _ List.mem_cons_self (G3Deriv.andL (var 0) (var 1) List.mem_cons_self
      (G3Deriv.orR (var 1) (var 2) List.mem_cons_self
        (.ax 1 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))⟩
  obtain ⟨θ, hθ, h₁, h₂⟩ := exists_craig_interpolant_of_lkProves hprov
  refine ⟨θ, hθ.trans fun a ha ↦ ?_, h₁, h₂⟩
  simp only [varSet_and, varSet_or, varSet_var, Set.mem_inter_iff, Set.mem_union] at ha
  change (a = 0 ∨ a = 1) ∧ (a = 1 ∨ a = 2) at ha
  rcases ha with ⟨rfl | rfl, h01 | h02⟩ <;> first | exact rfl | nomatch h01 | nomatch h02

end PropForm
