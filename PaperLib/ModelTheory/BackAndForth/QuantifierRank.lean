module

public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.BackAndForth.Equivalence
public import TauCeti.ModelTheory.Infinitary.QuantifierRank
public import TauCeti.ModelTheory.Scott.AtomicDiagram

import TauCeti.ModelTheory.BackAndForth.Karp
import TauCeti.ModelTheory.Syntax

/-!
# Finitary Quantifier Rank and Bounded-Rank Tuple Equivalence

This module develops finitary first-order quantifier rank
(`FirstOrder.Language.BoundedFormula.quantifierRank`), bound-variable relabelling
(`FirstOrder.Language.BoundedFormula.mapBound`), and bounded-rank tuple equivalence
(`FirstOrder.Language.BoundedRankEquiv`) across arbitrary universes and signatures, together with
syntactic preservation identities, zero-rank quantifier-free equivalence, the ordinal embedding
identity into `L_{∞ω}`, relational bridges to `TauCeti.BFEquiv` and `TauCeti.SameAtomicType`, and
`[Nontrivial]` separation witnesses.

## Main declarations

- `FirstOrder.Language.BoundedFormula.quantifierRank`: recursive finitary quantifier rank of a
  bounded formula, together with `@[simp, grind =]` syntactic laws,
  `FirstOrder.Language.BoundedFormula.mapBound`,
  `FirstOrder.Language.BoundedFormula.quantifierRank_mapBound`, `IsQF` zero-rank equivalence
  (`FirstOrder.Language.BoundedFormula.quantifierRank_eq_zero_iff_isQF`), and the exact ordinal
  embedding identity (`FirstOrder.Language.BoundedFormula.qrank_toInf_eq_natCast`).
- `FirstOrder.Language.BoundedRankEquiv`: agreement of `n`-tuples on finitary formulas of
  quantifier rank at most `k`, with equivalence/monotonicity/reindexing/isomorphism laws,
  elementary-equivalence characterization on empty tuples
  (`FirstOrder.Language.forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent`), relational
  bridges (`TauCeti.BFEquiv.boundedRankEquiv`,
  `FirstOrder.Language.boundedRankEquiv_zero_iff_sameAtomicType`), and `[Nontrivial]` witnesses
  (`FirstOrder.Language.exists_nontrivial_boundedRankEquiv_witnesses`).
-/

@[expose] public section

namespace FirstOrder.Language

/-! ### Finitary quantifier rank -/

namespace BoundedFormula

section Syntax

universe u v u' u'' u₁ v₁ uι w
variable {L : Language.{u, v}} {L' : Language.{u₁, v₁}}
variable {α : Type u'} {β : Type u''} {n : ℕ}

/-- The finitary quantifier rank of a bounded `L`-formula: `0` on `falsum`, equations, and
relational atoms, the maximum across implication, and `+ 1` under universal quantification. -/
def quantifierRank : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .all φ => φ.quantifierRank + 1

/-- The false formula `falsum` has quantifier rank `0`. -/
@[simp, grind =]
theorem quantifierRank_falsum : (falsum : L.BoundedFormula α n).quantifierRank = 0 := rfl

/-- The bottom formula `⊥` has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_bot : (⊥ : L.BoundedFormula α n).quantifierRank = 0 :=
  rfl

/-- An equality atom has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).quantifierRank = 0 := rfl

/-- A term-equality formula `t₁.bdEqual t₂` has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).quantifierRank = 0 := rfl

/-- A relational atom has quantifier rank `0`. -/
@[simp, grind =]
theorem quantifierRank_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).quantifierRank = 0 := rfl

/-- A relation-application formula `R.boundedFormula ts` has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_boundedFormula {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).quantifierRank = 0 := rfl

/-- Implication takes the maximum quantifier rank of its two sides. -/
@[simp, grind =] theorem quantifierRank_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := rfl

/-- Universal quantification increases quantifier rank by `1`. -/
@[simp, grind =] theorem quantifierRank_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.quantifierRank = φ.quantifierRank + 1 := rfl

/-- Negation preserves quantifier rank. -/
@[simp, grind =] theorem quantifierRank_not (φ : L.BoundedFormula α n) :
    φ.not.quantifierRank = φ.quantifierRank := by
  rw [BoundedFormula.not, quantifierRank_imp, quantifierRank_bot, Nat.max_zero]

/-- The top formula `⊤` has quantifier rank `0`. -/
@[simp, grind =] theorem quantifierRank_top : (⊤ : L.BoundedFormula α n).quantifierRank = 0 := by
  change (⊥ : L.BoundedFormula α n).not.quantifierRank = 0
  rw [quantifierRank_not, quantifierRank_bot]

/-- Disjunction takes the maximum quantifier rank of its two disjuncts. -/
@[simp, grind =] theorem quantifierRank_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  change (φ.not.imp ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank
  rw [quantifierRank_imp, quantifierRank_not]

/-- Conjunction takes the maximum quantifier rank of its two conjuncts. -/
@[simp, grind =] theorem quantifierRank_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  change (φ.imp ψ.not).not.quantifierRank = max φ.quantifierRank ψ.quantifierRank
  rw [quantifierRank_not, quantifierRank_imp, quantifierRank_not]

/-- Biconditional takes the maximum quantifier rank of its two sides. -/
@[simp, grind =] theorem quantifierRank_iff (φ ψ : L.BoundedFormula α n) :
    (φ.iff ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  rw [BoundedFormula.iff, quantifierRank_inf, quantifierRank_imp, quantifierRank_imp,
    max_comm ψ.quantifierRank φ.quantifierRank, max_self]

/-- Existential quantification increases quantifier rank by `1`. -/
@[simp, grind =] theorem quantifierRank_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.quantifierRank = φ.quantifierRank + 1 := by
  rw [BoundedFormula.ex, quantifierRank_not, quantifierRank_all, quantifierRank_not]

/-- Universally closing all `n` bound-variable slots adds `n` to the quantifier rank. -/
@[simp, grind =] theorem quantifierRank_alls : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    φ.alls.quantifierRank = φ.quantifierRank + n
  | 0, φ => by simp [alls]
  | n + 1, φ => by
    simp only [alls, quantifierRank_alls, quantifierRank_all]
    omega

/-- Existentially closing all `n` bound-variable slots adds `n` to the quantifier rank. -/
@[simp, grind =] theorem quantifierRank_exs : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    φ.exs.quantifierRank = φ.quantifierRank + n
  | 0, φ => by simp [exs]
  | n + 1, φ => by
    simp only [exs, quantifierRank_exs, quantifierRank_ex]
    omega

/-- Casting bound-variable arity along `m ≤ n` preserves quantifier rank. -/
@[simp, grind =] theorem quantifierRank_castLE : ∀ {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m),
    (φ.castLE h).quantifierRank = φ.quantifierRank
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, h, .imp φ ψ => by
    simp [castLE, quantifierRank_castLE h φ, quantifierRank_castLE h ψ]
  | _, _, h, .all φ => by
    simp [castLE, quantifierRank_castLE (Nat.succ_le_succ h) φ]

private theorem quantifierRank_mapTermRel {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.BoundedFormula β (g (n + 1)) → L'.BoundedFormula β (g n + 1))
    (hh : ∀ n (ψ : L'.BoundedFormula β (g (n + 1))), (h n ψ).quantifierRank = ψ.quantifierRank) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      (φ.mapTermRel ft fr h).quantifierRank = φ.quantifierRank
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    simp only [mapTermRel, quantifierRank_imp,
      quantifierRank_mapTermRel ft fr h hh φ, quantifierRank_mapTermRel ft fr h hh ψ]
  | n, .all φ => by
    simp only [mapTermRel, quantifierRank_all, hh n,
      quantifierRank_mapTermRel ft fr h hh φ]

/-- Relabelling free variables into `β ⊕ Fin m` preserves quantifier rank. -/
@[simp, grind =]
theorem quantifierRank_relabel {m k : ℕ} (g : α → β ⊕ Fin m) (φ : L.BoundedFormula α k) :
    (φ.relabel g).quantifierRank = φ.quantifierRank :=
  quantifierRank_mapTermRel _ _ _ (fun _ ψ ↦ quantifierRank_castLE _ ψ) φ

/-- Lifting bound variables at threshold `m` by `n'` preserves quantifier rank. -/
@[simp, grind =] theorem quantifierRank_liftAt {n : ℕ} (n' m : ℕ) (φ : L.BoundedFormula α n) :
    (φ.liftAt n' m).quantifierRank = φ.quantifierRank :=
  quantifierRank_mapTermRel _ _ _ (fun _ ψ ↦ quantifierRank_castLE _ ψ) φ

/-- Mapping symbols along a language homomorphism preserves quantifier rank. -/
@[simp, grind =] theorem quantifierRank_onBoundedFormula (g : L →ᴸ L') :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      (g.onBoundedFormula φ).quantifierRank = φ.quantifierRank
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    simp only [LHom.onBoundedFormula, quantifierRank_imp,
      quantifierRank_onBoundedFormula g φ, quantifierRank_onBoundedFormula g ψ]
  | _, .all φ => by
    simp only [LHom.onBoundedFormula, quantifierRank_all,
      quantifierRank_onBoundedFormula g φ]

/-- A finite disjunction of formulas of quantifier rank at most `k` has quantifier rank at most
`k`. -/
theorem quantifierRank_iSup_le [Finite β] {f : β → L.BoundedFormula α n} {k : ℕ}
    (hf : ∀ b, (f b).quantifierRank ≤ k) :
    (BoundedFormula.iSup f).quantifierRank ≤ k := by
  have : Fintype β := Fintype.ofFinite β
  suffices ∀ l : List β, ((l.map f).foldr (· ⊔ ·) ⊥).quantifierRank ≤ k from this _
  intro l
  induction l with
  | nil => simp
  | cons b l ih => simp [hf b, ih]

/-- A finite conjunction of formulas of quantifier rank at most `k` has quantifier rank at most
`k`. -/
theorem quantifierRank_iInf_le [Finite β] {f : β → L.BoundedFormula α n} {k : ℕ}
    (hf : ∀ b, (f b).quantifierRank ≤ k) :
    (BoundedFormula.iInf f).quantifierRank ≤ k := by
  have : Fintype β := Fintype.ofFinite β
  suffices ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).quantifierRank ≤ k from this _
  intro l
  induction l with
  | nil => simp
  | cons b l ih => simp [hf b, ih]

/-- Every atomic formula has quantifier rank `0`. -/
theorem IsAtomic.quantifierRank_eq_zero {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.quantifierRank = 0 := by
  cases h <;> rfl

/-- Every quantifier-free formula has quantifier rank `0`. -/
theorem IsQF.quantifierRank_eq_zero {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    φ.quantifierRank = 0 := by
  induction h with
  | falsum => rfl
  | of_isAtomic ha => exact ha.quantifierRank_eq_zero
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A bounded formula has quantifier rank `0` if and only if it is quantifier-free. -/
theorem quantifierRank_eq_zero_iff_isQF {φ : L.BoundedFormula α n} :
    φ.quantifierRank = 0 ↔ φ.IsQF := by
  refine ⟨?_, IsQF.quantifierRank_eq_zero⟩
  induction φ with
  | falsum => intro _; exact IsQF.falsum
  | equal t₁ t₂ => intro _; exact (IsAtomic.equal t₁ t₂).isQF
  | rel R ts => intro _; exact (IsAtomic.rel R ts).isQF
  | imp φ ψ ihφ ihψ =>
    simp only [quantifierRank_imp, Nat.max_eq_zero_iff]
    exact fun ⟨hφ, hψ⟩ ↦ (ihφ hφ).imp (ihψ hψ)
  | all φ =>
    simp

/-- Embedding a finitary bounded formula into `L_{∞ω}` at any branching carrier `ι` maps its
finitary quantifier rank to the corresponding natural-number ordinal. -/
@[simp, grind =]
theorem qrank_toInf_eq_natCast {ι : Type uι} : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    (BoundedFormula.toInf (ι := ι) φ).qrank = (φ.quantifierRank : Ordinal.{uι})
  | _, .falsum => by simp
  | _, .equal _ _ => by simp
  | _, .rel _ _ => by simp
  | _, .imp φ ψ => by
    rw [toInf_imp, BoundedFormulaInf.qrank_imp, qrank_toInf_eq_natCast φ,
      qrank_toInf_eq_natCast ψ, quantifierRank_imp]
    exact (Monotone.map_max (fun _ _ h ↦ Nat.cast_le.mpr h)).symm
  | _, .all φ => by
    simp [qrank_toInf_eq_natCast φ, Order.succ_eq_add_one]

/-- Relabel bound-variable indices along `f : Fin m → Fin n`, leaving free variables in `α`
fixed. -/
def mapBound : ∀ {m n : ℕ}, (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts =>
    .rel R fun i ↦ (ts i).relabel (Sum.map id f)
  | _, _, f, .imp φ ψ => (mapBound f φ).imp (mapBound f ψ)
  | _, n, f, .all φ =>
    (mapBound (Fin.snoc (Fin.castSucc ∘ f) (Fin.last n)) φ).all

/-- Relabelling bound variables preserves `falsum`. -/
@[simp, grind =] theorem mapBound_falsum {m n : ℕ} (f : Fin m → Fin n) :
    (falsum : L.BoundedFormula α m).mapBound f = falsum := rfl

/-- Relabelling bound variables of an equality atom relabels both terms along `Sum.map id f`. -/
@[simp, grind =] theorem mapBound_equal {m n : ℕ} (f : Fin m → Fin n)
    (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    (equal t₁ t₂).mapBound f = equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f)) := rfl

/-- Relabelling bound variables of a relational atom relabels each argument term along
`Sum.map id f`. -/
@[simp, grind =] theorem mapBound_rel {m n l : ℕ} (f : Fin m → Fin n) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (rel R ts).mapBound f = rel R fun i ↦ (ts i).relabel (Sum.map id f) := rfl

/-- Relabelling bound variables distributes over implication. -/
@[simp, grind =] theorem mapBound_imp {m n : ℕ} (f : Fin m → Fin n)
    (φ ψ : L.BoundedFormula α m) :
    (φ.imp ψ).mapBound f = (φ.mapBound f).imp (ψ.mapBound f) := rfl

/-- Relabelling bound variables under `all` shifts `f` and keeps the newly bound slot fixed. -/
@[simp, grind =] theorem mapBound_all {m n : ℕ} (f : Fin m → Fin n)
    (φ : L.BoundedFormula α (m + 1)) :
    φ.all.mapBound f = (φ.mapBound (Fin.snoc (Fin.castSucc ∘ f) (Fin.last n))).all := rfl

/-- Relabelling bound variables along `f : Fin m → Fin n` preserves quantifier rank. -/
@[simp, grind =] theorem quantifierRank_mapBound :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m),
      (φ.mapBound f).quantifierRank = φ.quantifierRank
  | _, _, _, .falsum => rfl
  | _, _, _, .equal _ _ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, f, .imp φ ψ => by
    simp only [mapBound, quantifierRank_imp,
      quantifierRank_mapBound f φ, quantifierRank_mapBound f ψ]
  | _, _, f, .all φ => by
    simp only [mapBound, quantifierRank_all, quantifierRank_mapBound _ φ]

/-- Realizing `φ.mapBound f` at `(v, xs)` evaluates `φ` at `(v, xs ∘ f)`. -/
@[simp, grind =] theorem realize_mapBound {M : Type w} [L.Structure M] :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin n → M),
      (φ.mapBound f).Realize v xs ↔ φ.Realize v (xs ∘ f)
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, f, .equal t₁ t₂, v, xs => by
    simp only [mapBound, Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
      funext x
      cases x <;> rfl
    rw [hcomp]
  | _, _, f, .rel R ts, v, xs => by
    simp only [mapBound, Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
      funext x
      cases x <;> rfl
    rw [hcomp]
  | _, _, f, .imp φ ψ, v, xs => by
    simp only [mapBound, realize_imp,
      realize_mapBound f φ v xs, realize_mapBound f ψ v xs]
  | _, n, f, .all φ, v, xs => by
    simp only [mapBound, realize_all]
    refine forall_congr' fun x ↦ ?_
    rw [realize_mapBound _ φ v (Fin.snoc xs x), Fin.snoc_comp_snoc_castSucc_comp]

end Syntax

end BoundedFormula

section AtomicFormulaRank

universe u v
variable {L : Language.{u, v}} {n : ℕ}

/-- The finitary atomic formula testing a position equality or relational atom has quantifier
rank `0`. -/
@[simp, grind =]
theorem _root_.TauCeti.AtomicIdx.quantifierRank_toFormula (τ : TauCeti.AtomicIdx L n) :
    τ.toFormula.quantifierRank = 0 := by
  cases τ <;> simp

end AtomicFormulaRank

/-! ### Bounded-rank equivalence -/

section BoundedRankEquiv

universe u v w w' w'' o

/-- Rank-`k` first-order equivalence of `n`-tuples `a` in `M` and `b` in `N`: agreement on every
bounded `L`-formula with no free variables, `n` bound-variable slots, and quantifier rank at most
`k`. -/
def BoundedRankEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormula Empty n, φ.quantifierRank ≤ k →
    (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

variable {L : Language.{u, v}}
variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- Definitional unfolding of `FirstOrder.Language.BoundedRankEquiv`. -/
theorem boundedRankEquiv_def (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    L.BoundedRankEquiv k a b =
      ∀ φ : L.BoundedFormula Empty n, φ.quantifierRank ≤ k →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := rfl

/-- Unfolding characterization of `FirstOrder.Language.BoundedRankEquiv`. -/
@[simp, grind =] theorem boundedRankEquiv_iff {k n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    L.BoundedRankEquiv k a b ↔
      ∀ φ : L.BoundedFormula Empty n, φ.quantifierRank ≤ k →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

namespace BoundedRankEquiv

/-- Bounded-rank equivalence is reflexive. -/
@[refl] theorem refl (k : ℕ) {n : ℕ} (a : Fin n → M) : L.BoundedRankEquiv k a a :=
  fun _ _ ↦ Iff.rfl

/-- Bounded-rank equivalence is symmetric across independent universes. -/
@[symm] theorem symm {k n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : L.BoundedRankEquiv k a b) :
    L.BoundedRankEquiv k b a :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Bounded-rank equivalence is transitive across three structures. -/
@[trans] theorem trans {k n : ℕ} {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (hab : L.BoundedRankEquiv k a b) (hbc : L.BoundedRankEquiv k b c) :
    L.BoundedRankEquiv k a c :=
  fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

/-- Bounded-rank equivalence is downward monotone in the rank bound `k`. -/
theorem mono {k₁ k₂ n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BoundedRankEquiv k₂ a b) (hk : k₁ ≤ k₂) :
    L.BoundedRankEquiv k₁ a b :=
  fun φ hφ ↦ h φ (hφ.trans hk)

/-- Bounded-rank equivalence is preserved under simultaneous coordinate reindexing along
`g : Fin m → Fin n`. -/
theorem comp {k m n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : L.BoundedRankEquiv k a b) (g : Fin m → Fin n) :
    L.BoundedRankEquiv k (a ∘ g) (b ∘ g) := by
  intro φ hφ
  rw [← BoundedFormula.realize_mapBound g φ Empty.elim a,
    ← BoundedFormula.realize_mapBound g φ Empty.elim b]
  exact h (BoundedFormula.mapBound g φ) (by rwa [BoundedFormula.quantifierRank_mapBound])

end BoundedRankEquiv

/-- Every `L`-isomorphism preserves bounded-rank equivalence at all ranks and arities. -/
theorem Equiv.boundedRankEquiv (e : M ≃[L] N) (k : ℕ) {n : ℕ} (a : Fin n → M) :
    L.BoundedRankEquiv k a (e ∘ a) := by
  intro φ _
  simpa only [Subsingleton.elim (e ∘ (Empty.elim : Empty → M)) Empty.elim] using
    (StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := a)).symm

/-- Agreement of the empty tuples at every finite quantifier rank `k : ℕ` is equivalent to
first-order elementary equivalence `M ≅[L] N`, for arbitrary languages and possibly empty
carriers. -/
theorem forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent :
    (∀ k : ℕ, L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) ↔
      M ≅[L] N := by
  rw [elementarilyEquivalent_iff]
  constructor
  · intro h φ
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using
      h φ.quantifierRank φ le_rfl
  · intro h k φ _
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using h φ

/-- Over a relational language, tuples with the same atomic type agree on all quantifier-free
bounded formulas with no free variables. -/
theorem _root_.TauCeti.SameAtomicType.realize_iff_of_isQF [L.IsRelational] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (hab : TauCeti.SameAtomicType (L := L) a b)
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsQF) :
    φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b := by
  induction hφ with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      obtain ⟨i, rfl⟩ := Term.exists_eq_var_inr_of_isRelational t₁
      obtain ⟨j, rfl⟩ := Term.exists_eq_var_inr_of_isRelational t₂
      simp only [Term.bdEqual, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
      exact hab.eq_iff i j
    | rel R ts =>
      choose g hg using fun i ↦ Term.exists_eq_var_inr_of_isRelational (ts i)
      obtain rfl : ts = fun i ↦ Term.var (Sum.inr (g i)) := funext hg
      simp only [Relations.boundedFormula, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
      exact hab.rel_iff R g
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, ih₁, ih₂]

/-- Over a relational language, back-and-forth equivalence at finite depth `k` implies bounded-rank
equivalence at rank `k`. -/
theorem _root_.TauCeti.BFEquiv.boundedRankEquiv [L.IsRelational] {k n : ℕ}
    {a : Fin n → M} {b : Fin n → N}
    (h : TauCeti.BFEquiv (L := L) (k : Ordinal.{o}) n a b) :
    L.BoundedRankEquiv k a b := by
  intro φ hφ
  rw [← BoundedFormula.realize_toInf (ι := PUnit.{1}) (φ := φ) (v := Empty.elim) (xs := a),
    ← BoundedFormula.realize_toInf (ι := PUnit.{1}) (φ := φ) (v := Empty.elim) (xs := b)]
  refine h.realize_iff_of_qrank_le (BoundedFormula.toInf (ι := PUnit.{1}) φ) ?_
    Empty.elim Empty.elim
  simp only [BoundedFormula.qrank_toInf_eq_natCast, Ordinal.lift_natCast, Nat.cast_le, hφ]

/-- Over a relational language, rank-`0` equivalence is equivalent to atomic-type agreement. -/
theorem boundedRankEquiv_zero_iff_sameAtomicType [L.IsRelational] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} :
    L.BoundedRankEquiv 0 a b ↔ TauCeti.SameAtomicType (L := L) a b := by
  constructor
  · intro h
    rw [TauCeti.sameAtomicType_def]
    intro τ
    simpa only [TauCeti.AtomicIdx.realize_toFormula] using
      h τ.toFormula (by simp)
  · intro hab φ hφ
    exact hab.realize_iff_of_isQF
      (BoundedFormula.quantifierRank_eq_zero_iff_isQF.mp (Nat.eq_zero_of_le_zero hφ))

end BoundedRankEquiv

section BoundedRankWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `BoundedRankEquiv` on `Fin 2`: the `2`-tuple
`(0, 0)` agrees with itself at rank `0`, whereas `(0, 0)` and `(0, 1)` are separated at rank `0`
by `x₀ = x₁`. -/
theorem exists_nontrivial_boundedRankEquiv_witnesses :
    ∃ (M : Type) (_ : Nontrivial M) (instM : Language.empty.Structure M)
      (a b : Fin 2 → M),
      @BoundedRankEquiv Language.empty M M instM instM 0 2 a a ∧
        ¬ @BoundedRankEquiv Language.empty M M instM instM 0 2 a b := by
  refine ⟨Fin 2, inferInstance, Language.emptyStructure, fun _ ↦ 0, ![0, 1],
    @BoundedRankEquiv.refl Language.empty (Fin 2) Language.emptyStructure 0 2 (fun _ ↦ 0), ?_⟩
  intro h
  let φ : Language.empty.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))
  have hiff := h φ (by simp [φ])
  have hL : @BoundedFormula.Realize Language.empty (Fin 2) Language.emptyStructure Empty 2
      φ Empty.elim (fun _ ↦ 0) := rfl
  have hR : ¬ @BoundedFormula.Realize Language.empty (Fin 2) Language.emptyStructure Empty 2
      φ Empty.elim ![0, 1] := by
    simp [φ, Term.bdEqual, BoundedFormula.Realize]
  exact hR (hiff.mp hL)

end BoundedRankWitnesses

end FirstOrder.Language
