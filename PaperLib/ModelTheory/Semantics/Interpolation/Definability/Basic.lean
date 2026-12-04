/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Satisfiability

import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Implicit and Explicit Definability and Padoa's Method in $L_{\omega_1\omega}$

This module develops implicit and explicit definability of relation and function symbols for
$L_{\omega_1\omega}$ theories and sentences over disjoint-union languages `L.sum L₁`, proves
soundness of explicit definability and isomorphism equivariance along `L`-isomorphisms between
`LHom.sumInl`-reducts, and establishes Padoa's expansion-disagreement and automorphism-obstruction
criteria for arbitrary (not necessarily countable) theories. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

Inside `PaperLib.FirstOrder.Language`:

- `Theoryω.ImplicitlyDefinesRel`, `Theoryω.ExplicitlyDefinesRel`,
  `Theoryω.ImplicitlyDefinesFun`, `Theoryω.ExplicitlyDefinesFun`, and their `Sentenceω`
  specializations: implicit and explicit definability of relation and function symbols of `L₁` over
  `L` relative to `T : (L.sum L₁).Theoryω` (or `φ : (L.sum L₁).Sentenceω`).

## Main results

Inside `PaperLib.FirstOrder.Language`:

- `Theoryω.implicitlyDefinesRel_def`, `Theoryω.implicitlyDefinesRel_iff`,
  `Theoryω.ImplicitlyDefinesRel.mono`, `Theoryω.explicitlyDefinesRel_def`,
  `Theoryω.explicitlyDefinesRel_iff`, `Theoryω.ExplicitlyDefinesRel.mono`,
  `Theoryω.implicitlyDefinesFun_def`, `Theoryω.implicitlyDefinesFun_iff`,
  `Theoryω.ImplicitlyDefinesFun.mono`, `Theoryω.explicitlyDefinesFun_def`,
  `Theoryω.explicitlyDefinesFun_iff`, `Theoryω.ExplicitlyDefinesFun.mono`, and their `Sentenceω`
  counterparts: unfolding and monotonicity APIs.
- `Theoryω.ExplicitlyDefinesRel.implicitlyDefinesRel`,
  `Theoryω.ExplicitlyDefinesFun.implicitlyDefinesFun`,
  `Theoryω.ExplicitlyDefinesRel.equiv_relMap_iff_of_small`,
  `Theoryω.ExplicitlyDefinesRel.equiv_relMap_iff`,
  `Theoryω.ExplicitlyDefinesFun.equiv_funMap_eq_of_small`,
  `Theoryω.ExplicitlyDefinesFun.equiv_funMap_eq`,
  `Theoryω.not_implicitlyDefinesRel_iff`, `Theoryω.not_implicitlyDefinesFun_iff`,
  `Theoryω.not_implicitlyDefinesRel_of_automorphism`,
  `Theoryω.not_explicitlyDefinesRel_of_automorphism`,
  `Theoryω.not_implicitlyDefinesFun_of_automorphism`,
  `Theoryω.not_explicitlyDefinesFun_of_automorphism`: soundness of explicit definability,
  equivariance along `L`-isomorphisms between `LHom.sumInl`-reducts, Padoa's asymmetric
  expansion-disagreement criterion, and Padoa's automorphism obstruction.

## References

* E. W. Beth, *On Padoa's Method in the Theory of Definition*, Indagationes Mathematicae 15
  (1953), 330–339, `doi:10.1016/s1385-7258(53)50042-3`.
* E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas*, Fundamenta
  Mathematicae 57 (1965), no. 3, 253–272, `doi:10.4064/fm-57-3-253-272`.
* H. J. Keisler, *Model Theory for Infinitary Logic*, Studies in Logic and the Foundations of
  Mathematics 62, North-Holland, Amsterdam (1971), `doi:10.1016/s0049-237x(08)x7034-x`,
  ISBN 0-7204-2258-2.
* W. Hodges, *Model Theory*, Cambridge University Press (1993),
  `doi:10.1017/cbo9780511551574`, ISBN 978-0-521-30442-9.
* W. Hodges, *A Shorter Model Theory*, Cambridge University Press (1997), ISBN 0-521-58713-1.
* D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316855560`.
* A. Padoa, *Essai d'une théorie algébrique des nombres entiers, précédé d'une Introduction
  logique à une théorie déductive quelconque*, Bibliothèque du Congrès International de
  Philosophie 3 (1901), 309–365, `doi:10.5840/wcp11901312`.

## Tags

model theory, infinitary logic, Beth definability, Padoa method, interpolation
-/

public section

universe u v u₁ v₁ w w₁ w₂

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Implicit and explicit definability -/

namespace Theoryω

open _root_.FirstOrder.Language.Theoryω

section Definitions

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
variable {T T' : (L.sum L₁).Theoryω} {n : ℕ}

/-- An $L_{\omega_1\omega}$ theory `T` over `L.sum L₁` **implicitly defines** an $n$-ary relation
symbol `R` of `L₁` over `L` if any two `(L.sum L₁)`-expansions of the same nonempty `L`-structure
in `Type (max u v u₁ v₁)` that both model `T` interpret `R` identically. -/
@[expose]
def ImplicitlyDefinesRel (T : (L.sum L₁).Theoryω) {n : ℕ} (R : L₁.Relations n) : Prop :=
  ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
    (S₁ S₂ : (L.sum L₁).Structure M),
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
    @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
    @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
    ∀ xs : Fin n → M,
      @Structure.RelMap _ M S₁ n (Sum.inr R) xs ↔ @Structure.RelMap _ M S₂ n (Sum.inr R) xs

/-- Unfolding lemma for `Theoryω.ImplicitlyDefinesRel`. -/
theorem implicitlyDefinesRel_def (T : (L.sum L₁).Theoryω) (R : L₁.Relations n) :
    ImplicitlyDefinesRel T R =
      ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.RelMap _ M S₁ n (Sum.inr R) xs ↔
            @Structure.RelMap _ M S₂ n (Sum.inr R) xs :=
  rfl

/-- Unfolding equivalence for `Theoryω.ImplicitlyDefinesRel`. -/
@[grind =]
theorem implicitlyDefinesRel_iff {R : L₁.Relations n} :
    ImplicitlyDefinesRel T R ↔
      ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.RelMap _ M S₁ n (Sum.inr R) xs ↔
            @Structure.RelMap _ M S₂ n (Sum.inr R) xs :=
  Iff.rfl

/-- Implicit definability of a relation symbol is monotone in the theory. -/
theorem ImplicitlyDefinesRel.mono {R : L₁.Relations n} (h : ImplicitlyDefinesRel T R)
    (hTT' : T ⊆ T') : ImplicitlyDefinesRel T' R :=
  fun M _ _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ ↦
    h M S₁ S₂ hExp₁ hExp₂ (@Model.mono _ _ _ M S₁ hM₁ hTT') (@Model.mono _ _ _ M S₂ hM₂ hTT')

/-- An $L_{\omega_1\omega}$ theory `T` over `L.sum L₁` **explicitly defines** an $n$-ary relation
symbol `R` of `L₁` over `L` if there exists an $L_{\omega_1\omega}$ bounded formula
`δ : L.BoundedFormulaω Empty n` such that `T` entails `∀ x₀ … x_{n-1}, R(x) ↔ δ(x)`. -/
@[expose]
def ExplicitlyDefinesRel (T : (L.sum L₁).Theoryω) {n : ℕ} (R : L₁.Relations n) : Prop :=
  ∃ δ : L.BoundedFormulaω Empty n,
    T.Entails (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
      (LHom.sumInl.onBoundedFormulaInf δ)).alls)

/-- Unfolding lemma for `Theoryω.ExplicitlyDefinesRel`. -/
theorem explicitlyDefinesRel_def (T : (L.sum L₁).Theoryω) (R : L₁.Relations n) :
    ExplicitlyDefinesRel T R =
      ∃ δ : L.BoundedFormulaω Empty n,
        T.Entails (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) :=
  rfl

/-- Unfolding equivalence for `Theoryω.ExplicitlyDefinesRel`. -/
@[grind =]
theorem explicitlyDefinesRel_iff {R : L₁.Relations n} :
    ExplicitlyDefinesRel T R ↔
      ∃ δ : L.BoundedFormulaω Empty n,
        T.Entails (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) :=
  Iff.rfl

/-- Explicit definability of a relation symbol is monotone in the theory. -/
theorem ExplicitlyDefinesRel.mono {R : L₁.Relations n} (h : ExplicitlyDefinesRel T R)
    (hTT' : T ⊆ T') : ExplicitlyDefinesRel T' R :=
  let ⟨δ, hδ⟩ := h
  ⟨δ, hδ.mono hTT'⟩

/-- An $L_{\omega_1\omega}$ theory `T` over `L.sum L₁` **implicitly defines** an $n$-ary function
symbol `f` of `L₁` over `L` if any two `(L.sum L₁)`-expansions of the same nonempty `L`-structure
in `Type (max u v u₁ v₁)` that both model `T` interpret `f` identically. -/
@[expose]
def ImplicitlyDefinesFun (T : (L.sum L₁).Theoryω) {n : ℕ} (f : L₁.Functions n) : Prop :=
  ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
    (S₁ S₂ : (L.sum L₁).Structure M),
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
    @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
    @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
    ∀ xs : Fin n → M,
      @Structure.funMap _ M S₁ n (Sum.inr f) xs = @Structure.funMap _ M S₂ n (Sum.inr f) xs

/-- Unfolding lemma for `Theoryω.ImplicitlyDefinesFun`. -/
theorem implicitlyDefinesFun_def (T : (L.sum L₁).Theoryω) (f : L₁.Functions n) :
    ImplicitlyDefinesFun T f =
      ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.funMap _ M S₁ n (Sum.inr f) xs =
            @Structure.funMap _ M S₂ n (Sum.inr f) xs :=
  rfl

/-- Unfolding equivalence for `Theoryω.ImplicitlyDefinesFun`. -/
@[grind =]
theorem implicitlyDefinesFun_iff {f : L₁.Functions n} :
    ImplicitlyDefinesFun T f ↔
      ∀ (M : Type (max u v u₁ v₁)) [iM : L.Structure M] [Nonempty M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ →
        @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.funMap _ M S₁ n (Sum.inr f) xs =
            @Structure.funMap _ M S₂ n (Sum.inr f) xs :=
  Iff.rfl

/-- Implicit definability of a function symbol is monotone in the theory. -/
theorem ImplicitlyDefinesFun.mono {f : L₁.Functions n} (h : ImplicitlyDefinesFun T f)
    (hTT' : T ⊆ T') : ImplicitlyDefinesFun T' f :=
  fun M _ _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ ↦
    h M S₁ S₂ hExp₁ hExp₂ (@Model.mono _ _ _ M S₁ hM₁ hTT') (@Model.mono _ _ _ M S₂ hM₂ hTT')

/-- An $L_{\omega_1\omega}$ theory `T` over `L.sum L₁` **explicitly defines** an $n$-ary function
symbol `f` of `L₁` over `L` if there exists an $L_{\omega_1\omega}$ bounded formula
`δ : L.BoundedFormulaω Empty (n + 1)` defining the graph of `f`, so that `T` entails
`∀ x₀ … x_{n-1} y, f(x) = y ↔ δ(x, y)`. -/
@[expose]
def ExplicitlyDefinesFun (T : (L.sum L₁).Theoryω) {n : ℕ} (f : L₁.Functions n) : Prop :=
  ∃ δ : L.BoundedFormulaω Empty (n + 1),
    T.Entails (((BoundedFormulaInf.equal
      (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
      (Term.var (Sum.inr (Fin.last n)))).iff
      (LHom.sumInl.onBoundedFormulaInf δ)).alls)

/-- Unfolding lemma for `Theoryω.ExplicitlyDefinesFun`. -/
theorem explicitlyDefinesFun_def (T : (L.sum L₁).Theoryω) (f : L₁.Functions n) :
    ExplicitlyDefinesFun T f =
      ∃ δ : L.BoundedFormulaω Empty (n + 1),
        T.Entails (((BoundedFormulaInf.equal
          (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
          (Term.var (Sum.inr (Fin.last n)))).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) :=
  rfl

/-- Unfolding equivalence for `Theoryω.ExplicitlyDefinesFun`. -/
@[grind =]
theorem explicitlyDefinesFun_iff {f : L₁.Functions n} :
    ExplicitlyDefinesFun T f ↔
      ∃ δ : L.BoundedFormulaω Empty (n + 1),
        T.Entails (((BoundedFormulaInf.equal
          (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
          (Term.var (Sum.inr (Fin.last n)))).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) :=
  Iff.rfl

/-- Explicit definability of a function symbol is monotone in the theory. -/
theorem ExplicitlyDefinesFun.mono {f : L₁.Functions n} (h : ExplicitlyDefinesFun T f)
    (hTT' : T ⊆ T') : ExplicitlyDefinesFun T' f :=
  let ⟨δ, hδ⟩ := h
  ⟨δ, hδ.mono hTT'⟩

end Definitions

/-! ### Soundness, equivariance, and Padoa's method -/

section Padoa

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
variable {T : (L.sum L₁).Theoryω} {n : ℕ}

private lemma realize_rel_definition_iff {M : Type w} [iM : (L.sum L₁).Structure M]
    {R : L₁.Relations n} {δ : L.BoundedFormulaω Empty n} :
    @SentenceInf.Realize _ ℕ
        (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) M iM ↔
      ∀ xs : Fin n → M,
        @Structure.RelMap _ M iM n (Sum.inr R) xs ↔
          @BoundedFormulaInf.Realize L ℕ Empty M
            (@LHom.reduct L (L.sum L₁) LHom.sumInl M iM) n δ Empty.elim xs := by
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  have hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iML iM :=
    @LHom.isExpansionOn_reduct L (L.sum L₁) LHom.sumInl M iM
  rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
  refine forall_congr' fun xs ↦ ?_
  rw [BoundedFormulaInf.realize_iff,
    @LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M iML iM hExp n δ
      Empty.elim xs]
  rfl

private lemma realize_fun_definition_iff {M : Type w} [iM : (L.sum L₁).Structure M]
    {f : L₁.Functions n} {δ : L.BoundedFormulaω Empty (n + 1)} :
    @SentenceInf.Realize _ ℕ
        (((BoundedFormulaInf.equal
          (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
          (Term.var (Sum.inr (Fin.last n)))).iff
          (LHom.sumInl.onBoundedFormulaInf δ)).alls) M iM ↔
      ∀ (xs : Fin n → M) (y : M),
        @Structure.funMap _ M iM n (Sum.inr f) xs = y ↔
          @BoundedFormulaInf.Realize L ℕ Empty M
            (@LHom.reduct L (L.sum L₁) LHom.sumInl M iM) (n + 1) δ Empty.elim (Fin.snoc xs y) := by
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  have hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iML iM :=
    @LHom.isExpansionOn_reduct L (L.sum L₁) LHom.sumInl M iM
  rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
  constructor
  · intro h xs y
    have hxy := h (Fin.snoc xs y)
    rw [BoundedFormulaInf.realize_iff,
      @LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M iML iM hExp (n + 1) δ
        Empty.elim (Fin.snoc xs y)] at hxy
    refine Iff.trans ?_ hxy
    change _ ↔ @Term.realize _ M iM _ (Sum.elim Empty.elim (Fin.snoc xs y))
        (Term.func (LHom.sumInr.onFunction f) fun i ↦ Term.var (Sum.inr i.castSucc)) =
      @Term.realize _ M iM _ (Sum.elim Empty.elim (Fin.snoc xs y))
        (Term.var (Sum.inr (Fin.last n)))
    simp only [Term.realize_func, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  · intro h zs
    rw [BoundedFormulaInf.realize_iff,
      @LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M iML iM hExp (n + 1) δ
        Empty.elim zs]
    have hzs := h (Fin.init zs) (zs (Fin.last n))
    rw [Fin.snoc_init_self] at hzs
    refine Iff.trans ?_ hzs
    change @Term.realize _ M iM _ (Sum.elim Empty.elim zs)
        (Term.func (LHom.sumInr.onFunction f) fun i ↦ Term.var (Sum.inr i.castSucc)) =
      @Term.realize _ M iM _ (Sum.elim Empty.elim zs) (Term.var (Sum.inr (Fin.last n))) ↔ _
    simp only [Term.realize_func, Term.realize_var, Sum.elim_inr]
    rfl

/-- Equivalence of bounded-formula realization across two `L`-structures on `M` expanded by the
same `(L.sum L₁)`-structure along `LHom.sumInl`. -/
private lemma realize_reduct_iff_of_isExpansionOn {M : Type w}
    {iML : L.Structure M} {S : (L.sum L₁).Structure M}
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iML S)
    {m : ℕ} (δ : L.BoundedFormulaω Empty m) (xs : Fin m → M) :
    @BoundedFormulaInf.Realize L ℕ Empty M
        (@LHom.reduct L (L.sum L₁) LHom.sumInl M S) m δ Empty.elim xs ↔
      @BoundedFormulaInf.Realize L ℕ Empty M iML m δ Empty.elim xs :=
  (@LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M
    (@LHom.reduct L (L.sum L₁) LHom.sumInl M S) S
    (@LHom.isExpansionOn_reduct L (L.sum L₁) LHom.sumInl M S) m δ Empty.elim xs).symm.trans
    (@LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M iML S hExp m δ
      Empty.elim xs)

/-- **Soundness of explicit relational definability.** For any (not necessarily countable)
$L_{\omega_1\omega}$ theory `T`, explicit definability of `R` implies implicit definability of
`R`. -/
theorem ExplicitlyDefinesRel.implicitlyDefinesRel {R : L₁.Relations n}
    (h : ExplicitlyDefinesRel T R) : ImplicitlyDefinesRel T R := by
  obtain ⟨δ, hδ⟩ := h
  intro M iM _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ xs
  have h₁ := ((@realize_rel_definition_iff L L₁ n M S₁ R δ).1
    (@Entails.realize_of_small _ T _ hδ M S₁ ‹_› inferInstance hM₁) xs).trans
    (realize_reduct_iff_of_isExpansionOn hExp₁ δ xs)
  have h₂ := ((@realize_rel_definition_iff L L₁ n M S₂ R δ).1
    (@Entails.realize_of_small _ T _ hδ M S₂ ‹_› inferInstance hM₂) xs).trans
    (realize_reduct_iff_of_isExpansionOn hExp₂ δ xs)
  exact h₁.trans h₂.symm

/-- **Soundness of explicit functional definability.** For any (not necessarily countable)
$L_{\omega_1\omega}$ theory `T`, explicit definability of `f` implies implicit definability of
`f`. -/
theorem ExplicitlyDefinesFun.implicitlyDefinesFun {f : L₁.Functions n}
    (h : ExplicitlyDefinesFun T f) : ImplicitlyDefinesFun T f := by
  obtain ⟨δ, hδ⟩ := h
  intro M iM _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ xs
  let y := @Structure.funMap _ M S₂ n (Sum.inr f) xs
  have h₁ := ((@realize_fun_definition_iff L L₁ n M S₁ f δ).1
    (@Entails.realize_of_small _ T _ hδ M S₁ ‹_› inferInstance hM₁) xs y).trans
    (realize_reduct_iff_of_isExpansionOn hExp₁ δ (Fin.snoc xs y))
  have h₂ := ((@realize_fun_definition_iff L L₁ n M S₂ f δ).1
    (@Entails.realize_of_small _ T _ hδ M S₂ ‹_› inferInstance hM₂) xs y).trans
    (realize_reduct_iff_of_isExpansionOn hExp₂ δ (Fin.snoc xs y))
  exact h₁.2 (h₂.1 rfl)

private lemma equiv_relMap_of_realize_def {R : L₁.Relations n} {δ : L.BoundedFormulaω Empty n}
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [hExp₁ : (LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [hExp₂ : (LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂]
    (h₁ : @SentenceInf.Realize _ ℕ
      (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
        (LHom.sumInl.onBoundedFormulaInf δ)).alls) M₁ iM₁)
    (h₂ : @SentenceInf.Realize _ ℕ
      (((BoundedFormulaInf.rel (Sum.inr R) fun i ↦ Term.var (Sum.inr i)).iff
        (LHom.sumInl.onBoundedFormulaInf δ)).alls) M₂ iM₂)
    (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    @Structure.RelMap (L.sum L₁) M₁ iM₁ n (Sum.inr R) xs ↔
      @Structure.RelMap (L.sum L₁) M₂ iM₂ n (Sum.inr R) (e ∘ xs) := by
  have hr₁ := ((@realize_rel_definition_iff L L₁ n M₁ iM₁ R δ).1 h₁ xs).trans
    (realize_reduct_iff_of_isExpansionOn hExp₁ δ xs)
  have hr₂ := ((@realize_rel_definition_iff L L₁ n M₂ iM₂ R δ).1 h₂ (e ∘ xs)).trans
    (realize_reduct_iff_of_isExpansionOn hExp₂ δ (e ∘ xs))
  have he : δ.Realize (e ∘ Empty.elim) (e ∘ xs) ↔ δ.Realize Empty.elim xs :=
    StrongHomClass.realize_boundedFormulaInf e δ
  rw [Subsingleton.elim (e ∘ (Empty.elim : Empty → M₁)) Empty.elim] at he
  exact hr₁.trans (he.symm.trans hr₂.symm)

private lemma equiv_funMap_of_realize_def {f : L₁.Functions n}
    {δ : L.BoundedFormulaω Empty (n + 1)}
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [hExp₁ : (LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [hExp₂ : (LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂]
    (h₁ : @SentenceInf.Realize _ ℕ
      (((BoundedFormulaInf.equal
        (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
        (Term.var (Sum.inr (Fin.last n)))).iff
        (LHom.sumInl.onBoundedFormulaInf δ)).alls) M₁ iM₁)
    (h₂ : @SentenceInf.Realize _ ℕ
      (((BoundedFormulaInf.equal
        (Term.func (Sum.inr f) fun i ↦ Term.var (Sum.inr i.castSucc))
        (Term.var (Sum.inr (Fin.last n)))).iff
        (LHom.sumInl.onBoundedFormulaInf δ)).alls) M₂ iM₂)
    (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    e (@Structure.funMap (L.sum L₁) M₁ iM₁ n (Sum.inr f) xs) =
      @Structure.funMap (L.sum L₁) M₂ iM₂ n (Sum.inr f) (e ∘ xs) := by
  let y := @Structure.funMap (L.sum L₁) M₁ iM₁ n (Sum.inr f) xs
  have hr₁ := ((@realize_fun_definition_iff L L₁ n M₁ iM₁ f δ).1 h₁ xs y).trans
    (realize_reduct_iff_of_isExpansionOn hExp₁ δ (Fin.snoc xs y))
  have hr₂ := ((@realize_fun_definition_iff L L₁ n M₂ iM₂ f δ).1 h₂ (e ∘ xs) (e y)).trans
    (realize_reduct_iff_of_isExpansionOn hExp₂ δ (Fin.snoc (e ∘ xs) (e y)))
  have he : δ.Realize (e ∘ Empty.elim) (e ∘ Fin.snoc xs y) ↔
      δ.Realize Empty.elim (Fin.snoc xs y) :=
    StrongHomClass.realize_boundedFormulaInf e δ
  rw [Subsingleton.elim (e ∘ (Empty.elim : Empty → M₁)) Empty.elim, Fin.comp_snoc] at he
  exact (hr₂.2 (he.2 (hr₁.1 rfl))).symm

/-- **Isomorphism equivariance of explicitly defined relations (small models, arbitrary `T`).**
If `Theoryω.ExplicitlyDefinesRel T R`, any `L`-isomorphism between the `L`-structures expanded along
`LHom.sumInl` by two nonempty `Small.{max u v u₁ v₁}` models of `T` preserves `R`. -/
theorem ExplicitlyDefinesRel.equiv_relMap_iff_of_small {R : L₁.Relations n}
    (h : ExplicitlyDefinesRel T R)
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁] [Small.{max u v u₁ v₁} M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂] [Small.{max u v u₁ v₁} M₂]
    (hM₁ : T.Model M₁) (hM₂ : T.Model M₂) (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    @Structure.RelMap (L.sum L₁) M₁ iM₁ n (Sum.inr R) xs ↔
      @Structure.RelMap (L.sum L₁) M₂ iM₂ n (Sum.inr R) (e ∘ xs) := by
  obtain ⟨δ, hδ⟩ := h
  exact equiv_relMap_of_realize_def (hδ.realize_of_small M₁ hM₁) (hδ.realize_of_small M₂ hM₂) e xs

/-- **Isomorphism equivariance of explicitly defined functions (small models, arbitrary `T`).**
If `Theoryω.ExplicitlyDefinesFun T f`, any `L`-isomorphism between the `L`-structures expanded along
`LHom.sumInl` by two nonempty `Small.{max u v u₁ v₁}` models of `T` commutes with `f`. -/
theorem ExplicitlyDefinesFun.equiv_funMap_eq_of_small {f : L₁.Functions n}
    (h : ExplicitlyDefinesFun T f)
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁] [Small.{max u v u₁ v₁} M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂] [Small.{max u v u₁ v₁} M₂]
    (hM₁ : T.Model M₁) (hM₂ : T.Model M₂) (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    e (@Structure.funMap (L.sum L₁) M₁ iM₁ n (Sum.inr f) xs) =
      @Structure.funMap (L.sum L₁) M₂ iM₂ n (Sum.inr f) (e ∘ xs) := by
  obtain ⟨δ, hδ⟩ := h
  exact equiv_funMap_of_realize_def (hδ.realize_of_small M₁ hM₁) (hδ.realize_of_small M₂ hM₂) e xs

/-- **Isomorphism equivariance of explicitly defined relations across all universes.**
For a countable theory `T`, if `Theoryω.ExplicitlyDefinesRel T R`, then any `L`-isomorphism between
the `L`-structures expanded along `LHom.sumInl` by two nonempty models of `T` in arbitrary universes
preserves `R`. -/
theorem ExplicitlyDefinesRel.equiv_relMap_iff {R : L₁.Relations n} (hT : T.Countable)
    (h : ExplicitlyDefinesRel T R)
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂]
    (hM₁ : T.Model M₁) (hM₂ : T.Model M₂) (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    @Structure.RelMap (L.sum L₁) M₁ iM₁ n (Sum.inr R) xs ↔
      @Structure.RelMap (L.sum L₁) M₂ iM₂ n (Sum.inr R) (e ∘ xs) := by
  obtain ⟨δ, hδ⟩ := h
  exact equiv_relMap_of_realize_def (hδ.realize hT M₁ hM₁) (hδ.realize hT M₂ hM₂) e xs

/-- **Isomorphism equivariance of explicitly defined functions across all universes.**
For a countable theory `T`, if `Theoryω.ExplicitlyDefinesFun T f`, then any `L`-isomorphism between
the `L`-structures expanded along `LHom.sumInl` by two nonempty models of `T` in arbitrary universes
commutes with `f`. -/
theorem ExplicitlyDefinesFun.equiv_funMap_eq {f : L₁.Functions n} (hT : T.Countable)
    (h : ExplicitlyDefinesFun T f)
    {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁]
    [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂]
    (hM₁ : T.Model M₁) (hM₂ : T.Model M₂) (e : M₁ ≃[L] M₂) (xs : Fin n → M₁) :
    e (@Structure.funMap (L.sum L₁) M₁ iM₁ n (Sum.inr f) xs) =
      @Structure.funMap (L.sum L₁) M₂ iM₂ n (Sum.inr f) (e ∘ xs) := by
  obtain ⟨δ, hδ⟩ := h
  exact equiv_funMap_of_realize_def (hδ.realize hT M₁ hM₁) (hδ.realize hT M₂ hM₂) e xs

/-- **Padoa's expansion-disagreement criterion for relations.** A theory `T` fails to implicitly
define `R` if and only if some nonempty `L`-structure in `Type (max u v u₁ v₁)` admits two
`(L.sum L₁)`-expansions modeling `T` and a tuple `xs` on which the first expansion satisfies `R`
and the second does not. -/
theorem not_implicitlyDefinesRel_iff {R : L₁.Relations n} :
    ¬ ImplicitlyDefinesRel T R ↔
      ∃ (M : Type (max u v u₁ v₁)) (iM : L.Structure M), Nonempty M ∧
        ∃ (S₁ S₂ : (L.sum L₁).Structure M),
          @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ ∧
          @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ ∧
          @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ ∧
          @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ ∧
          ∃ xs : Fin n → M,
            @Structure.RelMap _ M S₁ n (Sum.inr R) xs ∧
              ¬ @Structure.RelMap _ M S₂ n (Sum.inr R) xs := by
  constructor
  · intro h
    rw [implicitlyDefinesRel_iff] at h
    push Not at h
    rcases h with ⟨M, iM, hne, S₁, S₂, hExp₁, hExp₂, hM₁, hM₂, xs, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact ⟨M, iM, hne, S₁, S₂, hExp₁, hExp₂, hM₁, hM₂, xs, h₁, h₂⟩
    · exact ⟨M, iM, hne, S₂, S₁, hExp₂, hExp₁, hM₂, hM₁, xs, h₂, h₁⟩
  · rintro ⟨M, iM, hne, S₁, S₂, hExp₁, hExp₂, hM₁, hM₂, xs, hR₁, hR₂⟩ hImp
    exact hR₂ ((@hImp M iM hne S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ xs).1 hR₁)

/-- **Padoa's expansion-disagreement criterion for functions.** A theory `T` fails to implicitly
define `f` if and only if some nonempty `L`-structure in `Type (max u v u₁ v₁)` admits two
`(L.sum L₁)`-expansions modeling `T` that disagree on `f` at some tuple `xs`. -/
theorem not_implicitlyDefinesFun_iff {f : L₁.Functions n} :
    ¬ ImplicitlyDefinesFun T f ↔
      ∃ (M : Type (max u v u₁ v₁)) (iM : L.Structure M), Nonempty M ∧
        ∃ (S₁ S₂ : (L.sum L₁).Structure M),
          @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ ∧
          @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ ∧
          @_root_.FirstOrder.Language.Theoryω.Model _ T M S₁ ∧
          @_root_.FirstOrder.Language.Theoryω.Model _ T M S₂ ∧
          ∃ xs : Fin n → M,
            @Structure.funMap _ M S₁ n (Sum.inr f) xs ≠
              @Structure.funMap _ M S₂ n (Sum.inr f) xs := by
  rw [implicitlyDefinesFun_iff]
  push Not
  rfl

private lemma isExpansionOn_inducedStructure {M : Type w} {N : Type w₁}
    {iML : L.Structure M} {S : (L.sum L₁).Structure M}
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iML S) (e : M ≃ N) :
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl N
      (@Equiv.inducedStructure L M N iML e)
      (@Equiv.inducedStructure (L.sum L₁) M N S e) := by
  refine @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl N
    (@Equiv.inducedStructure L M N iML e) (@Equiv.inducedStructure (L.sum L₁) M N S e)
    (fun {k} g ys ↦ ?_) (fun {k} P ys ↦ ?_)
  · rw [@Equiv.inducedStructure_funMap (L.sum L₁) M N S e,
      @Equiv.inducedStructure_funMap L M N iML e]
    exact congrArg e (@LHom.map_onFunction L (L.sum L₁) LHom.sumInl M iML S hExp k g (e.symm ∘ ys))
  · rw [@Equiv.inducedStructure_RelMap (L.sum L₁) M N S e,
      @Equiv.inducedStructure_RelMap L M N iML e]
    exact @LHom.map_onRelation L (L.sum L₁) LHom.sumInl M iML S hExp k P (e.symm ∘ ys)

/-- Transport a small nonempty model `M` of `T` and an `L`-automorphism `σ` of its `L`-part to two
`(L.sum L₁)`-expansions on `Shrink.{max u v u₁ v₁} M` over the same `L`-structure. -/
private lemma shrink_automorphism_expansions {M : Type w} [iML : L.Structure M]
    [iM : (L.sum L₁).Structure M] [hExp : (LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M]
    [Small.{max u v u₁ v₁} M] (hM : T.Model M) (σ : M ≃[L] M) :
    let e : M ≃ Shrink.{max u v u₁ v₁} M := equivShrink M
    let iNL : L.Structure (Shrink.{max u v u₁ v₁} M) := e.inducedStructure
    let S₁ : (L.sum L₁).Structure (Shrink.{max u v u₁ v₁} M) :=
      @Equiv.inducedStructure (L.sum L₁) M _ iM e
    let S₂ : (L.sum L₁).Structure (Shrink.{max u v u₁ v₁} M) :=
      @Equiv.inducedStructure (L.sum L₁) M _ iM (σ.toEquiv.trans e)
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl _ iNL S₁ ∧
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl _ iNL S₂ ∧
      @_root_.FirstOrder.Language.Theoryω.Model _ T _ S₁ ∧
      @_root_.FirstOrder.Language.Theoryω.Model _ T _ S₂ := by
  let e : M ≃ Shrink.{max u v u₁ v₁} M := equivShrink M
  let iNL : L.Structure (Shrink.{max u v u₁ v₁} M) := e.inducedStructure
  let S₁ : (L.sum L₁).Structure (Shrink.{max u v u₁ v₁} M) :=
    @Equiv.inducedStructure (L.sum L₁) M _ iM e
  let S₂ : (L.sum L₁).Structure (Shrink.{max u v u₁ v₁} M) :=
    @Equiv.inducedStructure (L.sum L₁) M _ iM (σ.toEquiv.trans e)
  refine ⟨isExpansionOn_inducedStructure hExp e, ?_, ?_, ?_⟩
  · refine @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl _ iNL S₂
      (fun {k} g ys ↦ ?_) (fun {k} P ys ↦ ?_)
    · rw [@Equiv.inducedStructure_funMap (L.sum L₁) M _ iM (σ.toEquiv.trans e),
        @Equiv.inducedStructure_funMap L M _ _ e, _root_.Equiv.trans_apply]
      congr 1
      rw [LHom.map_onFunction (LHom.sumInl : L →ᴸ L.sum L₁)]
      have hmap := σ.map_fun g ((σ.toEquiv.trans e).symm ∘ ys)
      have hcomp : (σ ∘ (σ.toEquiv.trans e).symm ∘ ys) = (e.symm ∘ ys) := by
        funext i; exact σ.apply_symm_apply (e.symm (ys i))
      rwa [hcomp] at hmap
    · rw [@Equiv.inducedStructure_RelMap (L.sum L₁) M _ iM (σ.toEquiv.trans e),
        @Equiv.inducedStructure_RelMap L M _ _ e,
        LHom.map_onRelation (LHom.sumInl : L →ᴸ L.sum L₁)]
      refine propext ?_
      have hmap := σ.map_rel P ((σ.toEquiv.trans e).symm ∘ ys)
      have hcomp : (σ ∘ (σ.toEquiv.trans e).symm ∘ ys) = (e.symm ∘ ys) := by
        funext i; exact σ.apply_symm_apply (e.symm (ys i))
      rw [hcomp] at hmap
      exact hmap.symm
  · exact (@StrongHomClass.theoryω_model_iff _ M _ iM S₁ _ _ _
      (@Equiv.inducedStructureEquiv (L.sum L₁) M _ iM e) T).1 hM
  · exact (@StrongHomClass.theoryω_model_iff _ M _ iM S₂ _ _ _
      (@Equiv.inducedStructureEquiv (L.sum L₁) M _ iM (σ.toEquiv.trans e)) T).1 hM

/-- **Padoa's automorphism obstruction for implicit relational definability.**
If a nonempty `Small.{max u v u₁ v₁}` model `M` of an arbitrary theory `T` admits an
`L`-automorphism `σ` of its `LHom.sumInl`-reduct that fails to preserve `R` on some tuple `xs`,
then `T` does not implicitly define `R`. -/
theorem not_implicitlyDefinesRel_of_automorphism {R : L₁.Relations n}
    {M : Type w} [L.Structure M] [iM : (L.sum L₁).Structure M]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M] [Nonempty M] [Small.{max u v u₁ v₁} M]
    (hM : T.Model M) (σ : M ≃[L] M)
    (hσ : ∃ xs : Fin n → M,
      ¬ (@Structure.RelMap (L.sum L₁) M iM n (Sum.inr R) xs ↔
          @Structure.RelMap (L.sum L₁) M iM n (Sum.inr R) (σ ∘ xs))) :
    ¬ ImplicitlyDefinesRel T R := by
  intro hImp
  obtain ⟨xs, hxs⟩ := hσ
  obtain ⟨hExp₁, hExp₂, hMod₁, hMod₂⟩ := shrink_automorphism_expansions hM σ
  let e : M ≃ Shrink.{max u v u₁ v₁} M := equivShrink M
  have heq := @hImp (Shrink.{max u v u₁ v₁} M) e.inducedStructure e.symm.nonempty
    (@Equiv.inducedStructure (L.sum L₁) M _ iM e)
    (@Equiv.inducedStructure (L.sum L₁) M _ iM (σ.toEquiv.trans e))
    hExp₁ hExp₂ hMod₁ hMod₂ (e ∘ σ ∘ xs)
  have h1 : (e.symm ∘ e ∘ σ ∘ xs) = (σ ∘ xs) := funext fun i ↦ e.symm_apply_apply (σ (xs i))
  have h2 : ((σ.toEquiv.trans e).symm ∘ e ∘ σ ∘ xs) = xs := funext fun i ↦ by
    change σ.symm (e.symm (e (σ (xs i)))) = xs i
    rw [e.symm_apply_apply, σ.symm_apply_apply]
  change @Structure.RelMap (L.sum L₁) M iM n (Sum.inr R) (e.symm ∘ e ∘ σ ∘ xs) ↔
    @Structure.RelMap (L.sum L₁) M iM n (Sum.inr R)
      ((σ.toEquiv.trans e).symm ∘ e ∘ σ ∘ xs) at heq
  rw [h1, h2] at heq
  exact hxs heq.symm

/-- **Padoa's automorphism obstruction for explicit relational definability.**
If a nonempty `Small.{max u v u₁ v₁}` model `M` of an arbitrary theory `T` admits an
`L`-automorphism `σ` of its `LHom.sumInl`-reduct that fails to preserve `R` on some tuple `xs`,
then `T` does not explicitly define `R`. -/
theorem not_explicitlyDefinesRel_of_automorphism {R : L₁.Relations n}
    {M : Type w} [L.Structure M] [iM : (L.sum L₁).Structure M]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M] [Nonempty M] [Small.{max u v u₁ v₁} M]
    (hM : T.Model M) (σ : M ≃[L] M)
    (hσ : ∃ xs : Fin n → M,
      ¬ (@Structure.RelMap (L.sum L₁) M iM n (Sum.inr R) xs ↔
          @Structure.RelMap (L.sum L₁) M iM n (Sum.inr R) (σ ∘ xs))) :
    ¬ ExplicitlyDefinesRel T R :=
  fun hExp ↦ not_implicitlyDefinesRel_of_automorphism hM σ hσ hExp.implicitlyDefinesRel

/-- **Padoa's automorphism obstruction for implicit functional definability.**
If a nonempty `Small.{max u v u₁ v₁}` model `M` of an arbitrary theory `T` admits an
`L`-automorphism `σ` of its `LHom.sumInl`-reduct that fails to commute with `f` on some tuple
`xs`, then `T` does not implicitly define `f`. -/
theorem not_implicitlyDefinesFun_of_automorphism {f : L₁.Functions n}
    {M : Type w} [L.Structure M] [iM : (L.sum L₁).Structure M]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M] [Nonempty M] [Small.{max u v u₁ v₁} M]
    (hM : T.Model M) (σ : M ≃[L] M)
    (hσ : ∃ xs : Fin n → M,
      σ (@Structure.funMap (L.sum L₁) M iM n (Sum.inr f) xs) ≠
        @Structure.funMap (L.sum L₁) M iM n (Sum.inr f) (σ ∘ xs)) :
    ¬ ImplicitlyDefinesFun T f := by
  intro hImp
  obtain ⟨xs, hxs⟩ := hσ
  obtain ⟨hExp₁, hExp₂, hMod₁, hMod₂⟩ := shrink_automorphism_expansions hM σ
  let e : M ≃ Shrink.{max u v u₁ v₁} M := equivShrink M
  have heq := @hImp (Shrink.{max u v u₁ v₁} M) e.inducedStructure e.symm.nonempty
    (@Equiv.inducedStructure (L.sum L₁) M _ iM e)
    (@Equiv.inducedStructure (L.sum L₁) M _ iM (σ.toEquiv.trans e))
    hExp₁ hExp₂ hMod₁ hMod₂ (e ∘ σ ∘ xs)
  have h1 : (e.symm ∘ e ∘ σ ∘ xs) = (σ ∘ xs) := funext fun i ↦ e.symm_apply_apply (σ (xs i))
  have h2 : ((σ.toEquiv.trans e).symm ∘ e ∘ σ ∘ xs) = xs := funext fun i ↦ by
    change σ.symm (e.symm (e (σ (xs i)))) = xs i
    rw [e.symm_apply_apply, σ.symm_apply_apply]
  change e (@Structure.funMap (L.sum L₁) M iM n (Sum.inr f) (e.symm ∘ e ∘ σ ∘ xs)) =
    e (σ (@Structure.funMap (L.sum L₁) M iM n (Sum.inr f)
      ((σ.toEquiv.trans e).symm ∘ e ∘ σ ∘ xs))) at heq
  rw [h1, h2] at heq
  exact hxs (e.injective heq.symm)

/-- **Padoa's automorphism obstruction for explicit functional definability.**
If a nonempty `Small.{max u v u₁ v₁}` model `M` of an arbitrary theory `T` admits an
`L`-automorphism `σ` of its `LHom.sumInl`-reduct that fails to commute with `f` on some tuple
`xs`, then `T` does not explicitly define `f`. -/
theorem not_explicitlyDefinesFun_of_automorphism {f : L₁.Functions n}
    {M : Type w} [L.Structure M] [iM : (L.sum L₁).Structure M]
    [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M] [Nonempty M] [Small.{max u v u₁ v₁} M]
    (hM : T.Model M) (σ : M ≃[L] M)
    (hσ : ∃ xs : Fin n → M,
      σ (@Structure.funMap (L.sum L₁) M iM n (Sum.inr f) xs) ≠
        @Structure.funMap (L.sum L₁) M iM n (Sum.inr f) (σ ∘ xs)) :
    ¬ ExplicitlyDefinesFun T f :=
  fun hExp ↦ not_implicitlyDefinesFun_of_automorphism hM σ hσ hExp.implicitlyDefinesFun

end Padoa

end Theoryω

/-! ### Single-sentence definability definitions -/

namespace Sentenceω

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
variable {φ : (L.sum L₁).Sentenceω} {n : ℕ}

/-- An $L_{\omega_1\omega}$ sentence `φ` over `L.sum L₁` **implicitly defines** a relation symbol
`R` of `L₁` over `L` when the singleton theory `{φ}` implicitly defines `R`. -/
@[expose]
def ImplicitlyDefinesRel (φ : (L.sum L₁).Sentenceω) (R : L₁.Relations n) : Prop :=
  Theoryω.ImplicitlyDefinesRel {φ} R

/-- Unfolding lemma for `Sentenceω.ImplicitlyDefinesRel`. -/
theorem implicitlyDefinesRel_def (φ : (L.sum L₁).Sentenceω) (R : L₁.Relations n) :
    ImplicitlyDefinesRel φ R = Theoryω.ImplicitlyDefinesRel {φ} R :=
  rfl

/-- Unfolding equivalence for `Sentenceω.ImplicitlyDefinesRel`. -/
@[simp, grind =]
theorem implicitlyDefinesRel_iff {R : L₁.Relations n} :
    ImplicitlyDefinesRel φ R ↔ Theoryω.ImplicitlyDefinesRel {φ} R :=
  Iff.rfl

/-- An $L_{\omega_1\omega}$ sentence `φ` over `L.sum L₁` **explicitly defines** a relation symbol
`R` of `L₁` over `L` when the singleton theory `{φ}` explicitly defines `R`. -/
@[expose]
def ExplicitlyDefinesRel (φ : (L.sum L₁).Sentenceω) (R : L₁.Relations n) : Prop :=
  Theoryω.ExplicitlyDefinesRel {φ} R

/-- Unfolding lemma for `Sentenceω.ExplicitlyDefinesRel`. -/
theorem explicitlyDefinesRel_def (φ : (L.sum L₁).Sentenceω) (R : L₁.Relations n) :
    ExplicitlyDefinesRel φ R = Theoryω.ExplicitlyDefinesRel {φ} R :=
  rfl

/-- Unfolding equivalence for `Sentenceω.ExplicitlyDefinesRel`. -/
@[simp, grind =]
theorem explicitlyDefinesRel_iff {R : L₁.Relations n} :
    ExplicitlyDefinesRel φ R ↔ Theoryω.ExplicitlyDefinesRel {φ} R :=
  Iff.rfl

/-- An $L_{\omega_1\omega}$ sentence `φ` over `L.sum L₁` **implicitly defines** a function symbol
`f` of `L₁` over `L` when the singleton theory `{φ}` implicitly defines `f`. -/
@[expose]
def ImplicitlyDefinesFun (φ : (L.sum L₁).Sentenceω) (f : L₁.Functions n) : Prop :=
  Theoryω.ImplicitlyDefinesFun {φ} f

/-- Unfolding lemma for `Sentenceω.ImplicitlyDefinesFun`. -/
theorem implicitlyDefinesFun_def (φ : (L.sum L₁).Sentenceω) (f : L₁.Functions n) :
    ImplicitlyDefinesFun φ f = Theoryω.ImplicitlyDefinesFun {φ} f :=
  rfl

/-- Unfolding equivalence for `Sentenceω.ImplicitlyDefinesFun`. -/
@[simp, grind =]
theorem implicitlyDefinesFun_iff {f : L₁.Functions n} :
    ImplicitlyDefinesFun φ f ↔ Theoryω.ImplicitlyDefinesFun {φ} f :=
  Iff.rfl

/-- An $L_{\omega_1\omega}$ sentence `φ` over `L.sum L₁` **explicitly defines** a function symbol
`f` of `L₁` over `L` when the singleton theory `{φ}` explicitly defines `f`. -/
@[expose]
def ExplicitlyDefinesFun (φ : (L.sum L₁).Sentenceω) (f : L₁.Functions n) : Prop :=
  Theoryω.ExplicitlyDefinesFun {φ} f

/-- Unfolding lemma for `Sentenceω.ExplicitlyDefinesFun`. -/
theorem explicitlyDefinesFun_def (φ : (L.sum L₁).Sentenceω) (f : L₁.Functions n) :
    ExplicitlyDefinesFun φ f = Theoryω.ExplicitlyDefinesFun {φ} f :=
  rfl

/-- Unfolding equivalence for `Sentenceω.ExplicitlyDefinesFun`. -/
@[simp, grind =]
theorem explicitlyDefinesFun_iff {f : L₁.Functions n} :
    ExplicitlyDefinesFun φ f ↔ Theoryω.ExplicitlyDefinesFun {φ} f :=
  Iff.rfl

end Sentenceω

end PaperLib.FirstOrder.Language
