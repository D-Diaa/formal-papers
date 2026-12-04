module

public import PaperLib.Logic.SecondOrder.FixedPoint.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.GaloisConnection.Defs

/-!
# First-Order and Second-Order Logic with Simultaneous Least Fixed Points: Semantics

This module defines Tarski semantics (`SOLFPFormula.Realize`), model abstractions via Galois
connections into complete lattices (`ModelAbstraction`, `definableModelAbstraction`), abstract
semantics (`SOLFPFormula.AbstractRealize`), substitution and dualization semantics, polarity
monotonicity/antitonicity, and fixed-point operator monotonicity for
$\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$.

## Main definitions

- `PaperLib.Logic.SecondOrder.FixedPoint.PredInterp`: predicate-variable interpretations,
  simultaneous/single extensions, pullbacks, and pointwise negation.
- `PaperLib.Logic.SecondOrder.FixedPoint.rawLfp`, `SOLFPFormula.Realize`,
  `SOLFPFormula.simFixedPointOpFun`, `SOLFPFormula.closedSimFixedPointOpFun`,
  `SOLFPFormula.Models`, `SOLFPFormula.Valid`, `SOLFPFormula.Equiv`: Tarski semantics.
- `PaperLib.Logic.SecondOrder.FixedPoint.ModelAbstraction`, `ComplementClosed`,
  `definableModelAbstraction`: Galois-connection and Moore-family definable model abstractions.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.AbstractRealize`,
  `abstractSimFixedPointOpFun`, `AbstractModels`, `AbstractValid`, `AbstractEquiv`: abstract
  semantics $(\mathcal{M}, G) \models_a \varphi$.

## Main results

- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.abstractRealize_standard`,
  `abstractRealize_iff_realize_of_isFO`: agreement of abstract and Tarski semantics on the
  standard abstraction and on $\mathrm{FO}$.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.abstractRealize_substBound`,
  `abstractRealize_substPred`, `abstractRealize_dualPred_of_isSO`: substitution and dualization.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.abstractRealize_mono_of_occursPos`,
  `abstractRealize_anti_of_occursNeg`, `realize_mono_of_occursPos`, `realize_anti_of_occursNeg`:
  polarity monotonicity and antitonicity.
- `PaperLib.Logic.SecondOrder.FixedPoint.SOLFPFormula.monotone_simFixedPointOpFun`,
  `monotone_abstractSimFixedPointOpFun`: monotonicity of simultaneous LFP operators.

## References

- Y. N. Moschovakis, *Elementary Induction on Abstract Structures*, North-Holland, 1974.
  DOI: `10.1016/s0049-237x(08)x7092-2`.
- Y. Gurevich and S. Shelah, *Fixed-point extensions of first-order logic*, Ann. Pure Appl. Logic,
  32 (1986), 265–280. DOI: `10.1016/0168-0072(86)90055-2`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. DOI: `10.1017/cbo9780511809088`.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004.
  DOI: `10.1007/978-3-662-07003-1`.
-/

public section

universe u' w u v z

namespace PaperLib.Logic.SecondOrder.FixedPoint

open FirstOrder FirstOrder.Language

/-! ### 1. Complete-Lattice Least Fixed Points and Predicate Interpretations -/

/-- Knaster–Tarski least fixed-point formula `sInf { a | f a ≤ a }` on a complete lattice,
agreeing definitionally with `OrderHom.lfp ⟨f, hf⟩` whenever `f` is monotone. -/
@[expose] def rawLfp {E : Type*} [CompleteLattice E] (f : E → E) : E :=
  sInf { a | f a ≤ a }

theorem rawLfp_eq_lfp {E : Type*} [CompleteLattice E] {f : E → E} (hf : Monotone f) :
    rawLfp f = (⟨f, hf⟩ : E →o E).lfp := rfl

theorem rawLfp_le {E : Type*} [CompleteLattice E] {f : E → E} (hf : Monotone f)
    {a : E} (ha : f a ≤ a) : rawLfp f ≤ a :=
  (⟨f, hf⟩ : E →o E).lfp_le ha

theorem le_rawLfp {E : Type*} [CompleteLattice E] {f : E → E} (hf : Monotone f)
    {a : E} (ha : ∀ b, f b ≤ b → a ≤ b) : a ≤ rawLfp f :=
  (⟨f, hf⟩ : E →o E).le_lfp ha

theorem map_rawLfp {E : Type*} [CompleteLattice E] {f : E → E} (hf : Monotone f) :
    f (rawLfp f) = rawLfp f :=
  (⟨f, hf⟩ : E →o E).map_lfp

theorem rawLfp_mono_fun {E : Type*} [CompleteLattice E] {f g : E → E}
    (hfg : ∀ x, f x ≤ g x) : rawLfp f ≤ rawLfp g :=
  sInf_le_sInf fun a ha ↦ (hfg a).trans ha

/-- An interpretation of arity-indexed predicate variables in `P` as relations on `M`. -/
abbrev PredInterp (P : PredSig) (M : Type u') : Type u' :=
  ∀ {k : ℕ}, P k → (Fin k → M) → Prop

namespace PredInterp

variable {P Q : PredSig} {M : Type u'}

/-- The unique predicate interpretation of `EmptyPred` on `M`. -/
@[expose] def empty (M : Type u') : PredInterp EmptyPred M :=
  fun p _ ↦ Empty.elim p

/-- Extend a predicate interpretation `I` on `P` to `SimPred P ks` by assigning `R j` to each
fresh predicate variable `simVar j`. -/
@[expose] def simExtend (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (R : ∀ j : Fin m, (Fin (ks j) → M) → Prop) : PredInterp (SimPred P ks) M
  | _, Sum.inl p => I p
  | _, Sum.inr ⟨j, rfl⟩ => R j

/-- Extend a predicate interpretation `I` on `P` to `OptionPred P k` by assigning `R` to
`optionVar k`. -/
@[expose] def optionExtend (I : PredInterp P M) (k : ℕ) (R : (Fin k → M) → Prop) :
    PredInterp (OptionPred P k) M
  | _, Sum.inl p => I p
  | _, Sum.inr ⟨⟨0, _⟩, rfl⟩ => R

/-- Pull back a predicate interpretation `I` on `Q` along a predicate-signature morphism
`f : PredHom P Q`. -/
@[expose] def comap (f : PredHom P Q) (I : PredInterp Q M) : PredInterp P M :=
  fun p ↦ I (f p)

/-- Pointwise negation of a predicate interpretation. -/
@[expose] def neg (I : PredInterp P M) : PredInterp P M :=
  fun p xs ↦ ¬ I p xs

/-- `MonotoneOn S I J` asserts that `I ≤ J` pointwise on predicate variables in `S` and `I = J`
pointwise on predicate variables outside `S`. -/
structure MonotoneOn (S : ∀ {k}, P k → Prop) (I J : PredInterp P M) : Prop where
  /-- Inclusion `I p ≤ J p` when `S p` holds. -/
  le_on : ∀ {k : ℕ} (p : P k), S p → ∀ xs : Fin k → M, I p xs → J p xs
  /-- Agreement `I p = J p` when `¬ S p` holds. -/
  eq_off : ∀ {k : ℕ} (p : P k), ¬ S p → ∀ xs : Fin k → M, I p xs ↔ J p xs

@[simp]
theorem simExtend_inl (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (R : ∀ j : Fin m, (Fin (ks j) → M) → Prop) {k : ℕ} (p : P k) :
    simExtend I ks R (Sum.inl p) = I p := rfl

@[simp]
theorem simExtend_simVar (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (R : ∀ j : Fin m, (Fin (ks j) → M) → Prop) (j : Fin m) :
    simExtend I ks R (simVar j) = R j := rfl

@[simp]
theorem optionExtend_inl (I : PredInterp P M) (k : ℕ) (R : (Fin k → M) → Prop)
    {l : ℕ} (p : P l) :
    optionExtend I k R (Sum.inl p) = I p := rfl

@[simp]
theorem optionExtend_optionVar (I : PredInterp P M) (k : ℕ) (R : (Fin k → M) → Prop) :
    optionExtend I k R (optionVar k) = R := rfl

theorem monotoneOn_refl (S : ∀ {k}, P k → Prop) (I : PredInterp P M) : MonotoneOn S I I :=
  ⟨fun _ _ _ h ↦ h, fun _ _ _ ↦ Iff.rfl⟩

theorem monotoneOn_simExtend {S : ∀ {k}, P k → Prop} {I J : PredInterp P M}
    (hIJ : MonotoneOn S I J) {m : ℕ} (ks : Fin m → ℕ)
    (R : ∀ j : Fin m, (Fin (ks j) → M) → Prop) :
    MonotoneOn (SOLFPFormula.liftPredSetSim S ks) (simExtend I ks R) (simExtend J ks R) := by
  refine ⟨fun {_} x hx ys h ↦ ?_, fun {_} x hx ys ↦ ?_⟩
  · rcases x with p | ⟨j, rfl⟩
    · exact hIJ.le_on p hx ys h
    · exact False.elim hx
  · rcases x with p | ⟨j, rfl⟩
    · exact hIJ.eq_off p hx ys
    · exact Iff.rfl

theorem monotoneOn_simExtend_bound (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    {R₁ R₂ : ∀ j : Fin m, (Fin (ks j) → M) → Prop} (hR : R₁ ≤ R₂) :
    MonotoneOn (SOLFPFormula.simBoundSet P ks) (simExtend I ks R₁) (simExtend I ks R₂) := by
  refine ⟨fun {_} x hx ys h ↦ ?_, fun {_} x hx ys ↦ ?_⟩
  · rcases x with _ | ⟨j, rfl⟩
    · exact False.elim hx
    · exact hR j ys h
  · rcases x with _ | ⟨j, rfl⟩
    · exact Iff.rfl
    · exact False.elim (hx trivial)

theorem monotoneOn_optionExtend {S : ∀ {k}, P k → Prop} {I J : PredInterp P M}
    (hIJ : MonotoneOn S I J) (k : ℕ) (R : (Fin k → M) → Prop) :
    MonotoneOn (SOLFPFormula.liftPredSetSim S ![k])
      (optionExtend I k R) (optionExtend J k R) := by
  refine ⟨fun {_} x hx ys h ↦ ?_, fun {_} x hx ys ↦ ?_⟩
  · rcases x with p | ⟨⟨j, hj⟩, rfl⟩
    · exact hIJ.le_on p hx ys h
    · exact False.elim hx
  · rcases x with p | ⟨⟨j, hj⟩, rfl⟩
    · exact hIJ.eq_off p hx ys
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact Iff.rfl

end PredInterp

/-! ### 2. Tarski Semantics of $\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ -/

namespace SOLFPFormula

variable {L : Language.{u, v}} {P Q : PredSig} {α β : Type w} {n : ℕ}

/-- Tarski realization `SOLFPFormula.Realize φ v I xs` of an
$\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$ formula `φ` in an `L`-structure `M` under free-variable
valuation `v : α → M`, predicate-variable interpretation `I : PredInterp P M`, and bound-variable
tuple `xs : Fin n → M`. -/
@[expose] def Realize {M : Type u'} [L.Structure M] :
    ∀ {P : PredSig} {n : ℕ},
      SOLFPFormula L α P n → (α → M) → PredInterp P M → (Fin n → M) → Prop
  | _, _, .falsum, _, _, _ => False
  | _, _, .equal t₁ t₂, v, _, xs =>
    t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, _, .rel r ts, v, _, xs =>
    Structure.RelMap r (fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, _, .predVar X ts, v, I, xs =>
    I X (fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, _, .imp φ₁ φ₂, v, I, xs =>
    φ₁.Realize v I xs → φ₂.Realize v I xs
  | _, _, .all φ, v, I, xs =>
    ∀ a : M, φ.Realize v I (Fin.snoc xs a)
  | _, _, .allPred k φ, v, I, xs =>
    ∀ R : (Fin k → M) → Prop, φ.Realize v (PredInterp.optionExtend I k R) xs
  | _, _, @SOLFPFormula.lfp _ _ _ _ m ks i Φ ts, v, I, xs =>
    (rawLfp (fun X : ∀ j : Fin m, (Fin (ks j) → M) → Prop ↦
      fun j ys ↦ (Φ j).Realize v (PredInterp.simExtend I ks X) ys)) i
      (fun r ↦ (ts r).realize (Sum.elim v xs))

/-- The parametric simultaneous fixed-point operator `F_Φ^{M,v}` on tuples of relations induced by
a system `Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j)`. -/
@[expose] def simFixedPointOpFun (M : Type u') [L.Structure M] (v : α → M) (I : PredInterp P M)
    {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (X : ∀ j : Fin m, (Fin (ks j) → M) → Prop) :
    ∀ j : Fin m, (Fin (ks j) → M) → Prop :=
  fun j ys ↦ (Φ j).Realize v (PredInterp.simExtend I ks X) ys

/-- The universally closed simultaneous fixed-point operator quantifying over all free-variable
assignments `v' : α → M`. -/
@[expose] def closedSimFixedPointOpFun (M : Type u') [L.Structure M] (I : PredInterp P M)
    {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (X : ∀ j : Fin m, (Fin (ks j) → M) → Prop) :
    ∀ j : Fin m, (Fin (ks j) → M) → Prop :=
  fun j ys ↦ ∀ v' : α → M, (Φ j).Realize v' (PredInterp.simExtend I ks X) ys

/-- A formula `φ` holds in an `L`-structure `M` under `I` (`M, I ⊨ φ`) if `φ.Realize v I xs`
holds for all valuations `v` and bound tuples `xs`. -/
@[expose] def Models (M : Type u') [L.Structure M] (I : PredInterp P M)
    (φ : SOLFPFormula L α P n) : Prop :=
  ∀ (v : α → M) (xs : Fin n → M), φ.Realize v I xs

/-- A formula `φ` is valid (`⊨ φ`) at model universe `u'` if `M, I ⊨ φ` for every `L`-structure
`M : Type u'` and `I`. -/
@[expose] def Valid (φ : SOLFPFormula L α P n) : Prop :=
  ∀ (M : Type u') [L.Structure M] (I : PredInterp P M), Models M I φ

/-- Semantic equivalence `φ₁ ≡ φ₂` across all `L`-structures of universe `u'` and predicate
interpretations. -/
@[expose] def Equiv (φ₁ φ₂ : SOLFPFormula L α P n) : Prop :=
  ∀ (M : Type u') [L.Structure M] (I : PredInterp P M), Models M I (φ₁.iff φ₂)

@[simp]
theorem realize_falsum {M : Type u'} [L.Structure M] (v : α → M) (I : PredInterp P M)
    (xs : Fin n → M) :
    (.falsum : SOLFPFormula L α P n).Realize v I xs ↔ False := Iff.rfl

@[simp]
theorem realize_equal {M : Type u'} [L.Structure M] (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.equal (P := P) t₁ t₂).Realize v I xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp]
theorem realize_rel {M : Type u'} [L.Structure M] {l : ℕ} (r : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.rel (P := P) r ts).Realize v I xs ↔
      Structure.RelMap r (fun i ↦ (ts i).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem realize_predVar {M : Type u'} [L.Structure M] {l : ℕ} (X : P l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.predVar X ts).Realize v I xs ↔
      I X (fun i ↦ (ts i).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem realize_imp {M : Type u'} [L.Structure M] (φ₁ φ₂ : SOLFPFormula L α P n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.imp φ₂).Realize v I xs ↔ (φ₁.Realize v I xs → φ₂.Realize v I xs) := Iff.rfl

@[simp]
theorem realize_neg {M : Type u'} [L.Structure M] (φ : SOLFPFormula L α P n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.neg.Realize v I xs ↔ ¬ φ.Realize v I xs := Iff.rfl

@[simp]
theorem realize_top {M : Type u'} [L.Structure M] (v : α → M) (I : PredInterp P M)
    (xs : Fin n → M) :
    (top : SOLFPFormula L α P n).Realize v I xs ↔ True := by
  simp only [top_def, realize_neg, realize_falsum, not_false_eq_true]

@[simp]
theorem realize_and {M : Type u'} [L.Structure M] (φ₁ φ₂ : SOLFPFormula L α P n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.and φ₂).Realize v I xs ↔ (φ₁.Realize v I xs ∧ φ₂.Realize v I xs) := by
  simp only [and_def, realize_neg, realize_imp, Classical.not_imp, not_not]

@[simp]
theorem realize_or {M : Type u'} [L.Structure M] (φ₁ φ₂ : SOLFPFormula L α P n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.or φ₂).Realize v I xs ↔ (φ₁.Realize v I xs ∨ φ₂.Realize v I xs) := by
  simp only [or_def, realize_imp, realize_neg, or_iff_not_imp_left]

@[simp]
theorem realize_iff {M : Type u'} [L.Structure M] (φ₁ φ₂ : SOLFPFormula L α P n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.iff φ₂).Realize v I xs ↔ (φ₁.Realize v I xs ↔ φ₂.Realize v I xs) := by
  simp only [iff_def, realize_and, realize_imp, iff_iff_implies_and_implies]

@[simp]
theorem realize_all {M : Type u'} [L.Structure M] (φ : SOLFPFormula L α P (n + 1))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.all.Realize v I xs ↔ ∀ a : M, φ.Realize v I (Fin.snoc xs a) := Iff.rfl

@[simp]
theorem realize_ex {M : Type u'} [L.Structure M] (φ : SOLFPFormula L α P (n + 1))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.ex.Realize v I xs ↔ ∃ a : M, φ.Realize v I (Fin.snoc xs a) := by
  simp only [ex_def, realize_neg, realize_all, not_forall, not_not]

@[simp]
theorem realize_allPred {M : Type u'} [L.Structure M] (k : ℕ)
    (φ : SOLFPFormula L α (OptionPred P k) n) (v : α → M) (I : PredInterp P M)
    (xs : Fin n → M) :
    (SOLFPFormula.allPred k φ).Realize v I xs ↔
      ∀ R : (Fin k → M) → Prop, φ.Realize v (PredInterp.optionExtend I k R) xs := Iff.rfl

@[simp]
theorem realize_exPred {M : Type u'} [L.Structure M] (k : ℕ)
    (φ : SOLFPFormula L α (OptionPred P k) n) (v : α → M) (I : PredInterp P M)
    (xs : Fin n → M) :
    (exPred k φ).Realize v I xs ↔
      ∃ R : (Fin k → M) → Prop, φ.Realize v (PredInterp.optionExtend I k R) xs := by
  simp only [exPred_def, realize_neg, realize_allPred, not_forall, not_not]

@[simp]
theorem realize_lfp {M : Type u'} [L.Structure M] {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.lfp ks i Φ ts).Realize v I xs ↔
      (rawLfp (simFixedPointOpFun M v I ks Φ)) i
        (fun r ↦ (ts r).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem realize_conjList {M : Type u'} [L.Structure M] (φs : List (SOLFPFormula L α P n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (conjList φs).Realize v I xs ↔ ∀ φ ∈ φs, φ.Realize v I xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp]
theorem realize_disjList {M : Type u'} [L.Structure M] (φs : List (SOLFPFormula L α P n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (disjList φs).Realize v I xs ↔ ∃ φ ∈ φs, φ.Realize v I xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

end SOLFPFormula

/-! ### 3. Model Abstractions and Abstract Semantics -/

/-- A model abstraction `(M, G)` over a domain `M` consists of a complete lattice `V k` of abstract
`k`-ary relations for every `k : ℕ` together with a Galois connection `(α k, γ k)` of monotone
maps between concrete relations `(Fin k → M) → Prop` and `V k`. -/
structure ModelAbstraction (M : Type u') where
  /-- Abstract `k`-ary relation carrier for each arity `k`. -/
  V : ℕ → Type w
  /-- Complete lattice structure on `V k` for each arity `k`. -/
  [instCompleteLattice : ∀ k : ℕ, CompleteLattice (V k)]
  /-- Monotone abstraction map sending concrete relations on `M^k` to `V k`. -/
  α : ∀ k : ℕ, ((Fin k → M) → Prop) →o V k
  /-- Monotone concretization map sending abstract relations in `V k` to concrete relations
  on `M^k`. -/
  γ : ∀ k : ℕ, V k →o ((Fin k → M) → Prop)
  /-- Galois connection `α k R ≤ A ↔ R ≤ γ k A` for every `k`. -/
  gc : ∀ k : ℕ, GaloisConnection (α k) (γ k)

instance instCompleteLatticeModelAbstraction (M : Type u')
    (G : ModelAbstraction.{u', w} M) (k : ℕ) : CompleteLattice (G.V k) :=
  G.instCompleteLattice k

namespace ModelAbstraction

/-- The trivial (standard) model abstraction on `M` with `V k = (Fin k → M) → Prop` and
`α k = γ k = OrderHom.id`. -/
@[expose] def standard (M : Type u') : ModelAbstraction.{u', u'} M where
  V k := (Fin k → M) → Prop
  instCompleteLattice _ := inferInstance
  α _ := OrderHom.id
  γ _ := OrderHom.id
  gc _ := GaloisConnection.id

theorem standard_α (M : Type u') (k : ℕ) : (standard M).α k = OrderHom.id := rfl

theorem standard_γ (M : Type u') (k : ℕ) : (standard M).γ k = OrderHom.id := rfl

@[simp]
theorem standard_α_apply (M : Type u') (k : ℕ) (R : (Fin k → M) → Prop) :
    (standard M).α k R = R := rfl

@[simp]
theorem standard_γ_apply (M : Type u') (k : ℕ) (R : (Fin k → M) → Prop) :
    (standard M).γ k R = R := rfl

end ModelAbstraction

/-- Typeclass asserting that a model abstraction `G` is closed under complements. -/
class ComplementClosed {M : Type u'} (G : ModelAbstraction.{u', w} M) : Prop where
  /-- Every abstract relation `R : G.V k` has a complement `R' : G.V k` with `γ k R' = (γ k R)ᶜ`. -/
  exists_compl : ∀ (k : ℕ) (R : G.V k), ∃ R' : G.V k, ∀ xs : Fin k → M, G.γ k R' xs ↔ ¬ G.γ k R xs

instance instComplementClosedStandard (M : Type u') :
    ComplementClosed (ModelAbstraction.standard M) where
  exists_compl _ R := ⟨fun xs ↦ ¬ R xs, fun _ ↦ Iff.rfl⟩

/-- A definable model abstraction `(M, G_𝒞)` induced by a family `V k` of `k`-ary relations on `M`
(such as relations definable by formulas in a fragment `𝒞`) that forms a Moore family, i.e., is
closed under arbitrary intersections. -/
@[expose] def definableModelAbstraction {M : Type u'} (V : ∀ k : ℕ, Set ((Fin k → M) → Prop))
    (hInter : ∀ (k : ℕ) (ℱ : Set ((Fin k → M) → Prop)),
      ℱ ⊆ V k → (fun xs ↦ ∀ R ∈ ℱ, R xs) ∈ V k) :
    ModelAbstraction.{u', u'} M where
  V k := { R : (Fin k → M) → Prop // R ∈ V k }
  instCompleteLattice k :=
    { le A B := A.1 ≤ B.1
      le_refl _ _ h := h
      le_trans _ _ _ h₁ h₂ xs h := h₂ xs (h₁ xs h)
      le_antisymm _ _ h₁ h₂ := Subtype.ext (funext fun xs ↦ propext ⟨h₁ xs, h₂ xs⟩)
      top := ⟨fun _ ↦ True, by
        simpa using hInter k (∅ : Set ((Fin k → M) → Prop)) (Set.empty_subset _)⟩
      le_top _ _ _ := trivial
      bot := ⟨fun xs ↦ ∀ R ∈ V k, R xs, hInter k (V k) Set.Subset.rfl⟩
      bot_le A xs h := h A.1 A.2
      sup A B := ⟨fun xs ↦ ∀ R ∈ V k, A.1 ≤ R → B.1 ≤ R → R xs, by
        have h := hInter k { R | R ∈ V k ∧ A.1 ≤ R ∧ B.1 ≤ R } fun _ h ↦ h.1
        convert h using 1
        funext xs
        exact propext ⟨fun h R ⟨h1, h2, h3⟩ ↦ h R h1 h2 h3,
          fun h R h1 h2 h3 ↦ h R ⟨h1, h2, h3⟩⟩⟩
      le_sup_left _ _ xs hA _ _ hAR _ := hAR xs hA
      le_sup_right _ _ xs hB _ _ _ hBR := hBR xs hB
      sup_le _ _ C hAC hBC xs h := h C.1 C.2 hAC hBC
      inf A B := ⟨fun xs ↦ A.1 xs ∧ B.1 xs, by
        have hmem : ({A.1, B.1} : Set ((Fin k → M) → Prop)) ⊆ V k := by
          intro R hR
          rcases hR with rfl | rfl <;> exact Subtype.prop _
        have h := hInter k {A.1, B.1} hmem
        convert h using 1
        funext xs
        exact propext ⟨fun ⟨hA, hB⟩ R hR ↦ by rcases hR with rfl | rfl; exacts [hA, hB],
          fun h ↦ ⟨h A.1 (by simp), h B.1 (by simp)⟩⟩⟩
      inf_le_left _ _ _ h := h.1
      inf_le_right _ _ _ h := h.2
      le_inf _ _ _ hCA hCB xs h := ⟨hCA xs h, hCB xs h⟩
      sSup S := ⟨fun xs ↦ ∀ R ∈ V k, (∀ A ∈ S, A.1 ≤ R) → R xs, by
        have h := hInter k { R | R ∈ V k ∧ ∀ A ∈ S, A.1 ≤ R } fun _ h ↦ h.1
        convert h using 1
        funext xs
        exact propext ⟨fun h R ⟨h1, h2⟩ ↦ h R h1 h2, fun h R h1 h2 ↦ h R ⟨h1, h2⟩⟩⟩
      sInf S := ⟨fun xs ↦ ∀ A ∈ S, A.1 xs, by
        have h := hInter k (Subtype.val '' S) (Set.image_subset_iff.mpr fun A _ ↦ A.2)
        convert h using 1
        funext xs
        exact propext ⟨fun h R ⟨A, hA, hRA⟩ ↦ hRA ▸ h A hA,
          fun h A hA ↦ h A.1 ⟨A, hA, rfl⟩⟩⟩
      isLUB_sSup S :=
        ⟨fun A hA xs h R _ hSR ↦ hSR A hA xs h,
         fun B hB xs h ↦ h B.1 B.2 (fun A hA ↦ hB hA)⟩
      isGLB_sInf S :=
        ⟨fun A hA xs h ↦ h A hA,
         fun B hB xs h A hA ↦ hB hA xs h⟩ }
  α k :=
    { toFun R := ⟨fun xs ↦ ∀ S ∈ V k, R ≤ S → S xs, by
        have h := hInter k { S | S ∈ V k ∧ R ≤ S } fun _ h ↦ h.1
        convert h using 1
        funext xs
        exact propext ⟨fun h S ⟨h1, h2⟩ ↦ h S h1 h2, fun h S h1 h2 ↦ h S ⟨h1, h2⟩⟩⟩
      monotone' _ _ hRS xs hS T hT hRT := hS T hT (hRS.trans hRT) }
  γ _ :=
    { toFun A := A.1
      monotone' _ _ h := h }
  gc k R A :=
    ⟨fun h xs hR ↦ h xs (fun _ _ hRS ↦ hRS xs hR), fun h xs hα ↦ hα A.1 A.2 h⟩

namespace SOLFPFormula

variable {L : Language.{u, v}} {P Q : PredSig} {α β : Type w} {n : ℕ}

/-- Abstract realization `(M, G), v, I, xs ⊨_a φ` of an $\mathrm{SO}[\mathrm{LFP}^{\mathrm{SIM}}]$
formula `φ` in a model abstraction `(M, G)`. -/
@[expose] def AbstractRealize {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M) :
    ∀ {P : PredSig} {n : ℕ},
      SOLFPFormula L α P n → (α → M) → PredInterp P M → (Fin n → M) → Prop
  | _, _, .falsum, _, _, _ => False
  | _, _, .equal t₁ t₂, v, _, xs =>
    t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, _, .rel r ts, v, _, xs =>
    Structure.RelMap r (fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, _, .predVar X ts, v, I, xs =>
    I X (fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, _, .imp φ₁ φ₂, v, I, xs =>
    φ₁.AbstractRealize G v I xs → φ₂.AbstractRealize G v I xs
  | _, _, .all φ, v, I, xs =>
    ∀ a : M, φ.AbstractRealize G v I (Fin.snoc xs a)
  | _, _, .allPred k φ, v, I, xs =>
    ∀ R : G.V k, φ.AbstractRealize G v (PredInterp.optionExtend I k (G.γ k R)) xs
  | _, _, @SOLFPFormula.lfp _ _ _ _ m ks i Φ ts, v, I, xs =>
    G.γ (ks i)
      ((rawLfp (fun Y : ∀ j : Fin m, G.V (ks j) ↦
        fun j ↦ G.α (ks j) (fun ys ↦
          (Φ j).AbstractRealize G v
            (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))) ys))) i)
      (fun r ↦ (ts r).realize (Sum.elim v xs))

/-- The abstract simultaneous fixed-point operator `F_Φ^#` on `∀ j : Fin m, G.V (ks j)`. -/
@[expose] def abstractSimFixedPointOpFun (M : Type u') [L.Structure M]
    (G : ModelAbstraction.{u', z} M) (v : α → M) (I : PredInterp P M)
    {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (Y : ∀ j : Fin m, G.V (ks j)) : ∀ j : Fin m, G.V (ks j) :=
  fun j ↦ G.α (ks j) (fun ys ↦
    (Φ j).AbstractRealize G v
      (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))) ys)

/-- Abstract satisfaction `(M, G), I ⊨_a φ` across all valuations `v` and bound tuples `xs`. -/
@[expose] def AbstractModels (M : Type u') [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (I : PredInterp P M) (φ : SOLFPFormula L α P n) : Prop :=
  ∀ (v : α → M) (xs : Fin n → M), φ.AbstractRealize G v I xs

/-- Abstract validity `⊨_a φ` across all `L`-structures of universe `u'`, model abstractions
`(M, G)` of universe `z`, and predicate interpretations `I`. -/
@[expose] def AbstractValid (φ : SOLFPFormula L α P n) : Prop :=
  ∀ (M : Type u') [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (I : PredInterp P M), AbstractModels M G I φ

/-- Abstract semantic equivalence `φ₁ ≡_a φ₂` across all `L`-structures of universe `u'` and model
abstractions of universe `z`. -/
@[expose] def AbstractEquiv (φ₁ φ₂ : SOLFPFormula L α P n) : Prop :=
  ∀ (M : Type u') [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (I : PredInterp P M), AbstractModels M G I (φ₁.iff φ₂)

@[simp]
theorem abstractRealize_falsum {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (.falsum : SOLFPFormula L α P n).AbstractRealize G v I xs ↔ False := Iff.rfl

@[simp]
theorem abstractRealize_equal {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.equal (P := P) t₁ t₂).AbstractRealize G v I xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp]
theorem abstractRealize_rel {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    {l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.rel (P := P) r ts).AbstractRealize G v I xs ↔
      Structure.RelMap r (fun i ↦ (ts i).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem abstractRealize_predVar {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    {l : ℕ} (X : P l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.predVar X ts).AbstractRealize G v I xs ↔
      I X (fun i ↦ (ts i).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem abstractRealize_imp {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ₁ φ₂ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.imp φ₂).AbstractRealize G v I xs ↔
      (φ₁.AbstractRealize G v I xs → φ₂.AbstractRealize G v I xs) := Iff.rfl

@[simp]
theorem abstractRealize_neg {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.neg.AbstractRealize G v I xs ↔ ¬ φ.AbstractRealize G v I xs := Iff.rfl

@[simp]
theorem abstractRealize_top {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (top : SOLFPFormula L α P n).AbstractRealize G v I xs ↔ True := by
  simp only [top_def, abstractRealize_neg, abstractRealize_falsum, not_false_eq_true]

@[simp]
theorem abstractRealize_and {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ₁ φ₂ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.and φ₂).AbstractRealize G v I xs ↔
      (φ₁.AbstractRealize G v I xs ∧ φ₂.AbstractRealize G v I xs) := by
  simp only [and_def, abstractRealize_neg, abstractRealize_imp, Classical.not_imp, not_not]

@[simp]
theorem abstractRealize_or {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ₁ φ₂ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.or φ₂).AbstractRealize G v I xs ↔
      (φ₁.AbstractRealize G v I xs ∨ φ₂.AbstractRealize G v I xs) := by
  simp only [or_def, abstractRealize_imp, abstractRealize_neg, or_iff_not_imp_left]

@[simp]
theorem abstractRealize_iff {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ₁ φ₂ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ₁.iff φ₂).AbstractRealize G v I xs ↔
      (φ₁.AbstractRealize G v I xs ↔ φ₂.AbstractRealize G v I xs) := by
  simp only [iff_def, abstractRealize_and, abstractRealize_imp, iff_iff_implies_and_implies]

@[simp]
theorem abstractRealize_all {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ : SOLFPFormula L α P (n + 1)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.all.AbstractRealize G v I xs ↔
      ∀ a : M, φ.AbstractRealize G v I (Fin.snoc xs a) := Iff.rfl

@[simp]
theorem abstractRealize_ex {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φ : SOLFPFormula L α P (n + 1)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.ex.AbstractRealize G v I xs ↔
      ∃ a : M, φ.AbstractRealize G v I (Fin.snoc xs a) := by
  simp only [ex_def, abstractRealize_neg, abstractRealize_all, not_forall, not_not]

@[simp]
theorem abstractRealize_allPred {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.allPred k φ).AbstractRealize G v I xs ↔
      ∀ R : G.V k, φ.AbstractRealize G v (PredInterp.optionExtend I k (G.γ k R)) xs := Iff.rfl

@[simp]
theorem abstractRealize_exPred {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (k : ℕ) (φ : SOLFPFormula L α (OptionPred P k) n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (exPred k φ).AbstractRealize G v I xs ↔
      ∃ R : G.V k, φ.AbstractRealize G v (PredInterp.optionExtend I k (G.γ k R)) xs := by
  simp only [exPred_def, abstractRealize_neg, abstractRealize_allPred, not_forall, not_not]

@[simp]
theorem abstractRealize_lfp {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (SOLFPFormula.lfp ks i Φ ts).AbstractRealize G v I xs ↔
      G.γ (ks i) ((rawLfp (abstractSimFixedPointOpFun M G v I ks Φ)) i)
        (fun r ↦ (ts r).realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem abstractRealize_conjList {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φs : List (SOLFPFormula L α P n)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (conjList φs).AbstractRealize G v I xs ↔ ∀ φ ∈ φs, φ.AbstractRealize G v I xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp]
theorem abstractRealize_disjList {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    (φs : List (SOLFPFormula L α P n)) (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (disjList φs).AbstractRealize G v I xs ↔ ∃ φ ∈ φs, φ.AbstractRealize G v I xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

@[simp]
theorem abstractRealize_standard {M : Type u'} [L.Structure M] :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n)
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      φ.AbstractRealize (ModelAbstraction.standard M) v I xs ↔ φ.Realize v I xs
  | _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _, _ => Iff.rfl
  | _, _, .predVar _ _, _, _, _ => Iff.rfl
  | _, _, .imp φ₁ φ₂, v, I, xs =>
    imp_congr (abstractRealize_standard φ₁ v I xs) (abstractRealize_standard φ₂ v I xs)
  | _, _, .all φ, v, I, xs =>
    forall_congr' fun a ↦ abstractRealize_standard φ v I (Fin.snoc xs a)
  | _, _, .allPred k φ, v, I, xs =>
    forall_congr' fun R ↦ abstractRealize_standard φ v (PredInterp.optionExtend I k R) xs
  | _, _, .lfp ks i Φ ts, v, I, xs => by
    simp only [abstractRealize_lfp, realize_lfp]
    have hop : abstractSimFixedPointOpFun M (ModelAbstraction.standard M) v I ks Φ =
        simFixedPointOpFun M v I ks Φ := by
      funext X j ys
      exact propext (abstractRealize_standard (Φ j) v (PredInterp.simExtend I ks X) ys)
    rw [hop]
    rfl

theorem abstractRealize_iff_realize_of_isFO {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsFO →
      ∀ (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
        φ.AbstractRealize G v I xs ↔ φ.Realize v I xs
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _, _, _ => Iff.rfl
  | _, _, .predVar _ _, _, _, _, _ => Iff.rfl
  | _, _, .imp φ₁ φ₂, hφ, v, I, xs =>
    imp_congr (abstractRealize_iff_realize_of_isFO G φ₁ hφ.1 v I xs)
      (abstractRealize_iff_realize_of_isFO G φ₂ hφ.2 v I xs)
  | _, _, .all φ, hφ, v, I, xs =>
    forall_congr' fun a ↦ abstractRealize_iff_realize_of_isFO G φ hφ v I (Fin.snoc xs a)
  | _, _, .allPred _ _, hφ, _, _, _ => False.elim hφ
  | _, _, .lfp _ _ _ _, hφ, _, _, _ => False.elim hφ

theorem valid_of_abstractValid (φ : SOLFPFormula L α P n)
    (h : ∀ (M : Type u') [L.Structure M] (G : ModelAbstraction.{u', u'} M)
      (I : PredInterp P M), AbstractModels M G I φ) :
    Valid.{u', w, u, v} φ := by
  intro M _ I v xs
  exact (abstractRealize_standard φ v I xs).mp (h M (ModelAbstraction.standard M) I v xs)

theorem models_of_abstractModels {M : Type u'} [L.Structure M] (I : PredInterp P M)
    (φ : SOLFPFormula L α P n) (h : AbstractModels M (ModelAbstraction.standard M) I φ) :
    Models M I φ :=
  fun v xs ↦ (abstractRealize_standard φ v I xs).mp (h v xs)

/-! ### 4. Substitution, Relabeling, and Dualization Semantics -/

private theorem realize_term_substBound {M : Type u'} [L.Structure M] {k : ℕ}
    (t : L.Term (α ⊕ Fin n)) (σ : Fin n → L.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (t.subst (Sum.elim (Language.Term.var ∘ Sum.inl) σ)).realize (Sum.elim v xs) =
      t.realize (Sum.elim v fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  induction t with
  | var x => rcases x with a | i <;> rfl
  | func f ts ih => simp [Language.Term.realize, ih]

private theorem realize_term_relabel {M : Type u'} [L.Structure M]
    (t : L.Term (α ⊕ Fin n)) (g : α → β) (v : β → M) (xs : Fin n → M) :
    (t.relabel (Sum.map g id)).realize (Sum.elim v xs) =
      t.realize (Sum.elim (v ∘ g) xs) := by
  induction t with
  | var x => rcases x with a | i <;> rfl
  | func f ts ih => simp [Language.Term.realize, ih]

private theorem realize_term_castLE {M : Type u'} [L.Structure M] {m k : ℕ} (h : m ≤ k)
    (t : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin k → M) :
    (t.relabel (Sum.map id (Fin.castLE h))).realize (Sum.elim v xs) =
      t.realize (Sum.elim v (xs ∘ Fin.castLE h)) := by
  induction t with
  | var x => rcases x with a | i <;> rfl
  | func f ts ih => simp [Language.Term.realize, ih]

theorem realize_term_congr_noFreeVars {M : Type u'} [L.Structure M]
    (t : L.Term (α ⊕ Fin n)) (ht : Term.NoFreeVars t) (v₁ v₂ : α → M) (xs : Fin n → M) :
    t.realize (Sum.elim v₁ xs) = t.realize (Sum.elim v₂ xs) := by
  induction t with
  | var x => rcases x with a | i <;> [exact False.elim ht; rfl]
  | func f ts ih =>
    simp only [Language.Term.realize]
    congr 1
    ext i
    exact ih i (ht i)

theorem abstractRealize_congr_noFreeVars {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.NoFreeVars →
      ∀ (v₁ v₂ : α → M) (I : PredInterp P M) (xs : Fin n → M),
        φ.AbstractRealize G v₁ I xs ↔ φ.AbstractRealize G v₂ I xs
  | _, _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, hφ, v₁, v₂, _, xs => by
    simp only [abstractRealize_equal, realize_term_congr_noFreeVars t₁ hφ.1 v₁ v₂ xs,
      realize_term_congr_noFreeVars t₂ hφ.2 v₁ v₂ xs]
  | _, _, .rel r ts, hφ, v₁, v₂, _, xs => by
    simp only [abstractRealize_rel]
    congr! 2
    exact realize_term_congr_noFreeVars _ (hφ _) v₁ v₂ xs
  | _, _, .predVar X ts, hφ, v₁, v₂, I, xs => by
    simp only [abstractRealize_predVar]
    have harg : (fun i ↦ (ts i).realize (Sum.elim v₁ xs)) =
        (fun i ↦ (ts i).realize (Sum.elim v₂ xs)) :=
      funext fun i ↦ realize_term_congr_noFreeVars (ts i) (hφ i) v₁ v₂ xs
    rw [harg]
  | _, _, .imp φ₁ φ₂, hφ, v₁, v₂, I, xs =>
    imp_congr (abstractRealize_congr_noFreeVars G φ₁ hφ.1 v₁ v₂ I xs)
      (abstractRealize_congr_noFreeVars G φ₂ hφ.2 v₁ v₂ I xs)
  | _, _, .all φ, hφ, v₁, v₂, I, xs =>
    forall_congr' fun a ↦ abstractRealize_congr_noFreeVars G φ hφ v₁ v₂ I (Fin.snoc xs a)
  | _, _, .allPred k φ, hφ, v₁, v₂, I, xs =>
    forall_congr' fun R ↦
      abstractRealize_congr_noFreeVars G φ hφ v₁ v₂ (PredInterp.optionExtend I k (G.γ k R)) xs
  | _, _, .lfp ks i Φ ts, hφ, v₁, v₂, I, xs => by
    simp only [abstractRealize_lfp]
    have hop : abstractSimFixedPointOpFun M G v₁ I ks Φ =
        abstractSimFixedPointOpFun M G v₂ I ks Φ := by
      funext Y j
      simp only [abstractSimFixedPointOpFun]
      congr 1
      funext ys
      exact propext (abstractRealize_congr_noFreeVars G (Φ j) (hφ.1 j) v₁ v₂ _ ys)
    have harg : (fun r ↦ (ts r).realize (Sum.elim v₁ xs)) =
        (fun r ↦ (ts r).realize (Sum.elim v₂ xs)) :=
      funext fun r ↦ realize_term_congr_noFreeVars (ts r) (hφ.2 r) v₁ v₂ xs
    rw [hop, harg]

theorem realize_congr_noFreeVars {M : Type u'} [L.Structure M]
    (φ : SOLFPFormula L α P n) (hφ : φ.NoFreeVars)
    (v₁ v₂ : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.Realize v₁ I xs ↔ φ.Realize v₂ I xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_congr_noFreeVars (ModelAbstraction.standard M) φ hφ v₁ v₂ I xs

theorem simFixedPointOpFun_eq_closed_of_noFreeVars {M : Type u'} [L.Structure M]
    (v : α → M) (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (hnfv : ∀ j : Fin m, (Φ j).NoFreeVars) :
    simFixedPointOpFun M v I ks Φ = closedSimFixedPointOpFun M I ks Φ := by
  ext X j ys
  exact ⟨fun h v' ↦ (realize_congr_noFreeVars (Φ j) (hnfv j) v v' _ ys).mp h, fun h ↦ h v⟩

@[simp]
theorem abstractRealize_relabel {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) {β : Type w} :
    ∀ {P : PredSig} {n : ℕ} (g : α → β) (φ : SOLFPFormula L α P n)
      (v : β → M) (I : PredInterp P M) (xs : Fin n → M),
      (φ.relabel g).AbstractRealize G v I xs ↔ φ.AbstractRealize G (v ∘ g) I xs
  | _, _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, g, .equal t₁ t₂, v, _, xs => by
    simp only [relabel_equal, abstractRealize_equal, realize_term_relabel]
  | _, _, g, .rel r ts, v, _, xs => by
    simp only [relabel_rel, abstractRealize_rel, realize_term_relabel]
  | _, _, g, .predVar X ts, v, I, xs => by
    simp only [relabel_predVar, abstractRealize_predVar, realize_term_relabel]
  | _, _, g, .imp φ₁ φ₂, v, I, xs =>
    imp_congr (abstractRealize_relabel G g φ₁ v I xs)
      (abstractRealize_relabel G g φ₂ v I xs)
  | _, _, g, .all φ, v, I, xs =>
    forall_congr' fun a ↦ abstractRealize_relabel G g φ v I (Fin.snoc xs a)
  | _, _, g, .allPred k φ, v, I, xs =>
    forall_congr' fun R ↦
      abstractRealize_relabel G g φ v (PredInterp.optionExtend I k (G.γ k R)) xs
  | _, _, g, .lfp ks i Φ ts, v, I, xs => by
    simp only [relabel_lfp, abstractRealize_lfp, realize_term_relabel]
    have hop : abstractSimFixedPointOpFun M G v I ks (fun j ↦ (Φ j).relabel g) =
        abstractSimFixedPointOpFun M G (v ∘ g) I ks Φ := by
      funext Y j
      simp only [abstractSimFixedPointOpFun]
      congr 1
      funext ys
      exact propext (abstractRealize_relabel G g (Φ j) v _ ys)
    rw [hop]

@[simp]
theorem realize_relabel {M : Type u'} [L.Structure M] {β : Type w} (g : α → β)
    (φ : SOLFPFormula L α P n) (v : β → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ.relabel g).Realize v I xs ↔ φ.Realize (v ∘ g) I xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_relabel (ModelAbstraction.standard M) g φ v I xs

@[simp]
theorem abstractRealize_mapPred {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M) :
    ∀ {P Q : PredSig} (f : PredHom P Q) {n : ℕ} (φ : SOLFPFormula L α P n)
      (v : α → M) (I : PredInterp Q M) (xs : Fin n → M),
      (φ.mapPred f).AbstractRealize G v I xs ↔
        φ.AbstractRealize G v (PredInterp.comap f I) xs
  | _, _, _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, _, _, .equal _ _, _, _, _ => Iff.rfl
  | _, _, _, _, .rel _ _, _, _, _ => Iff.rfl
  | _, _, _, _, .predVar _ _, _, _, _ => Iff.rfl
  | _, _, f, _, .imp φ₁ φ₂, v, I, xs =>
    imp_congr (abstractRealize_mapPred G f φ₁ v I xs)
      (abstractRealize_mapPred G f φ₂ v I xs)
  | _, _, f, _, .all φ, v, I, xs =>
    forall_congr' fun a ↦ abstractRealize_mapPred G f φ v I (Fin.snoc xs a)
  | P, _, f, _, .allPred k φ, v, I, xs => by
    refine forall_congr' fun R ↦ ?_
    rw [abstractRealize_mapPred G (PredHom.simMap f ![k]) φ v
      (PredInterp.optionExtend I k (G.γ k R)) xs]
    have hI : @Eq (PredInterp (OptionPred P k) M)
        (PredInterp.comap (PredHom.simMap f ![k]) (PredInterp.optionExtend I k (G.γ k R)))
        (PredInterp.optionExtend (PredInterp.comap f I) k (G.γ k R)) := by
      funext l x ys
      rcases x with p | ⟨⟨j, hj⟩, rfl⟩
      · rfl
      · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        rfl
    rw [hI]
  | P, _, f, _, .lfp ks i Φ ts, v, I, xs => by
    simp only [mapPred_lfp, abstractRealize_lfp]
    have hop : abstractSimFixedPointOpFun M G v I ks
          (fun j ↦ (Φ j).mapPred (PredHom.simMap f ks)) =
        abstractSimFixedPointOpFun M G v (PredInterp.comap f I) ks Φ := by
      funext Y j
      simp only [abstractSimFixedPointOpFun]
      congr 1
      funext ys
      rw [abstractRealize_mapPred G (PredHom.simMap f ks) (Φ j) v _ ys]
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (PredInterp.comap (PredHom.simMap f ks)
            (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))))
          (PredInterp.simExtend (PredInterp.comap f I) ks (fun r ↦ G.γ (ks r) (Y r))) := by
        funext l x zs
        rcases x with p | ⟨r, rfl⟩ <;> rfl
      rw [hI]
    rw [hop]

@[simp]
theorem realize_mapPred {M : Type u'} [L.Structure M] (f : PredHom P Q)
    (φ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp Q M) (xs : Fin n → M) :
    (φ.mapPred f).Realize v I xs ↔ φ.Realize v (PredInterp.comap f I) xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_mapPred (ModelAbstraction.standard M) f φ v I xs

@[simp]
theorem abstractRealize_substBound {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {P : PredSig} {n k : ℕ} (φ : SOLFPFormula L α P n)
      (σ : Fin n → L.Term (α ⊕ Fin k))
      (v : α → M) (I : PredInterp P M) (xs : Fin k → M),
      (φ.substBound σ).AbstractRealize G v I xs ↔
        φ.AbstractRealize G v I (fun i ↦ (σ i).realize (Sum.elim v xs))
  | _, _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, _, .equal t₁ t₂, σ, v, _, xs => by
    simp only [substBound_equal, abstractRealize_equal, realize_term_substBound]
  | _, _, _, .rel r ts, σ, v, _, xs => by
    simp only [substBound_rel, abstractRealize_rel, realize_term_substBound]
  | _, _, _, .predVar X ts, σ, v, I, xs => by
    simp only [substBound_predVar, abstractRealize_predVar, realize_term_substBound]
  | _, _, _, .imp φ₁ φ₂, σ, v, I, xs =>
    imp_congr (abstractRealize_substBound G φ₁ σ v I xs)
      (abstractRealize_substBound G φ₂ σ v I xs)
  | _, n, k, .all φ, σ, v, I, xs => by
    refine forall_congr' fun a ↦ ?_
    let σ' : Fin (n + 1) → L.Term (α ⊕ Fin (k + 1)) :=
      Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Language.Term.var (Sum.inr (Fin.last k)))
    rw [abstractRealize_substBound G φ σ' v I (Fin.snoc xs a)]
    have hxs : (fun i ↦ (σ' i).realize (Sum.elim v (Fin.snoc xs a))) =
        Fin.snoc (fun i ↦ (σ i).realize (Sum.elim v xs)) a := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [σ']
      · simp only [σ', Fin.snoc_castSucc, Language.Term.realize_relabel]
        congr 1
        ext x
        rcases x with _ | r <;> simp
    rw [hxs]
  | _, _, _, .allPred k φ, σ, v, I, xs =>
    forall_congr' fun R ↦
      abstractRealize_substBound G φ σ v (PredInterp.optionExtend I k (G.γ k R)) xs
  | _, _, _, .lfp ks i Φ ts, σ, v, I, xs => by
    simp only [substBound_lfp, abstractRealize_lfp, realize_term_substBound]

@[simp]
theorem realize_substBound {M : Type u'} [L.Structure M] {k : ℕ}
    (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin k))
    (v : α → M) (I : PredInterp P M) (xs : Fin k → M) :
    (φ.substBound σ).Realize v I xs ↔
      φ.Realize v I (fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_substBound (ModelAbstraction.standard M) φ σ v I xs

@[simp]
theorem abstractRealize_castLE {M : Type u'} [L.Structure M] (G : ModelAbstraction.{u', z} M)
    {m k : ℕ} (h : m ≤ k) (φ : SOLFPFormula L α P m)
    (v : α → M) (I : PredInterp P M) (xs : Fin k → M) :
    (φ.castLE h).AbstractRealize G v I xs ↔
      φ.AbstractRealize G v I (xs ∘ Fin.castLE h) := by
  rw [castLE_def, abstractRealize_substBound]
  rfl

@[simp]
theorem realize_castLE {M : Type u'} [L.Structure M] {m k : ℕ} (h : m ≤ k)
    (φ : SOLFPFormula L α P m) (v : α → M) (I : PredInterp P M) (xs : Fin k → M) :
    (φ.castLE h).Realize v I xs ↔ φ.Realize v I (xs ∘ Fin.castLE h) := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_castLE (ModelAbstraction.standard M) h φ v I xs

theorem abstractRealize_substPredHom {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n)
      (v : α → M) (I : PredInterp Q M) (xs : Fin n → M),
      (substPredHom σ φ).AbstractRealize G v I xs ↔
        φ.AbstractRealize G v (fun {_} p ys ↦ (σ p).AbstractRealize G v I ys) xs
  | _, _, _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, _, _, .equal _ _, _, _, _ => Iff.rfl
  | _, _, _, _, .rel _ _, _, _, _ => Iff.rfl
  | _, _, _, σ, .predVar X ts, v, I, xs => by
    simp only [substPredHom_predVar, abstractRealize_substBound, abstractRealize_predVar]
  | _, _, _, σ, .imp φ₁ φ₂, v, I, xs =>
    imp_congr (abstractRealize_substPredHom G σ φ₁ v I xs)
      (abstractRealize_substPredHom G σ φ₂ v I xs)
  | _, _, _, σ, .all φ, v, I, xs =>
    forall_congr' fun a ↦
      abstractRealize_substPredHom G σ φ v I (Fin.snoc xs a)
  | P, _, _, σ, .allPred k φ, v, I, xs => by
    refine forall_congr' fun R ↦ ?_
    rw [abstractRealize_substPredHom G (liftPredSubst σ ![k]) φ v
      (PredInterp.optionExtend I k (G.γ k R)) xs]
    have hI : @Eq (PredInterp (OptionPred P k) M)
        (fun {l} (p : OptionPred P k l) ys ↦
          (liftPredSubst σ ![k] p).AbstractRealize G v
            (PredInterp.optionExtend I k (G.γ k R)) ys)
        (PredInterp.optionExtend (fun {_} p ys ↦ (σ p).AbstractRealize G v I ys) k (G.γ k R)) := by
      funext l x ys
      rcases x with p | ⟨⟨j, hj⟩, rfl⟩
      · simp only [liftPredSubst_inl, abstractRealize_mapPred, PredInterp.optionExtend_inl]
        rfl
      · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        simp only [liftPredSubst_inr]
        rfl
    rw [hI]
  | P, _, _, σ, .lfp ks i Φ ts, v, I, xs => by
    simp only [substPredHom_lfp, abstractRealize_lfp]
    have hop : abstractSimFixedPointOpFun M G v I ks
          (fun j ↦ substPredHom (liftPredSubst σ ks) (Φ j)) =
        abstractSimFixedPointOpFun M G v
          (fun {_} p ys ↦ (σ p).AbstractRealize G v I ys) ks Φ := by
      funext Y j
      simp only [abstractSimFixedPointOpFun]
      congr 1
      funext ys
      rw [abstractRealize_substPredHom G (liftPredSubst σ ks) (Φ j) v _ ys]
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (fun {l} (p : SimPred P ks l) zs ↦
            (liftPredSubst σ ks p).AbstractRealize G v
              (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))) zs)
          (PredInterp.simExtend (fun {_} p ys ↦ (σ p).AbstractRealize G v I ys) ks
            (fun r ↦ G.γ (ks r) (Y r))) := by
        funext l x zs
        rcases x with p | ⟨r, rfl⟩
        · simp only [liftPredSubst_inl, abstractRealize_mapPred, PredInterp.simExtend_inl]
          rfl
        · simp only [liftPredSubst_inr]
          rfl
      rw [hI]
    rw [hop]

theorem realize_substPredHom {M : Type u'} [L.Structure M]
    (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
    (φ : SOLFPFormula L α P n) (v : α → M) (I : PredInterp Q M) (xs : Fin n → M) :
    (substPredHom σ φ).Realize v I xs ↔
      φ.Realize v (fun {_} p ys ↦ (σ p).Realize v I ys) xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_substPredHom (ModelAbstraction.standard M) σ φ v I xs

theorem abstractRealize_substPred {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ.substPred χ).AbstractRealize G v I xs ↔
      φ.AbstractRealize G v
        (PredInterp.simExtend I ks (fun j ys ↦ (χ j).AbstractRealize G v I ys)) xs := by
  rw [substPred_def, abstractRealize_substPredHom G _ φ v I xs]
  refine iff_of_eq (congrFun (congrArg (AbstractRealize G φ v) ?_) xs)
  funext l x ys
  rcases x with p | ⟨j, rfl⟩
  · simp only [abstractRealize_predVar, Language.Term.realize_var, Sum.elim_inr,
      PredInterp.simExtend_inl]
  · rfl

theorem realize_substPred {M : Type u'} [L.Structure M] {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (φ.substPred χ).Realize v I xs ↔
      φ.Realize v (PredInterp.simExtend I ks (fun j ys ↦ (χ j).Realize v I ys)) xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_substPred (ModelAbstraction.standard M) φ χ v I xs

theorem abstractRealize_dualPred_of_isSO {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) [ComplementClosed G] :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n), φ.IsSO →
      ∀ (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
        φ.dualPred.AbstractRealize G v I xs ↔ φ.AbstractRealize G v I.neg xs
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _, _, _ => Iff.rfl
  | _, _, .predVar _ _, _, _, _, _ => Iff.rfl
  | _, _, .imp φ₁ φ₂, hφ, v, I, xs =>
    imp_congr (abstractRealize_dualPred_of_isSO G φ₁ hφ.1 v I xs)
      (abstractRealize_dualPred_of_isSO G φ₂ hφ.2 v I xs)
  | _, _, .all φ, hφ, v, I, xs =>
    forall_congr' fun a ↦ abstractRealize_dualPred_of_isSO G φ hφ v I (Fin.snoc xs a)
  | P, _, .allPred k φ, hφ, v, I, xs => by
    simp only [dualPred_allPred, abstractRealize_allPred]
    have hOpt : ∀ (I₀ : PredInterp P M) (S₀ S₁ : (Fin k → M) → Prop),
        (∀ ys, S₁ ys ↔ ¬ S₀ ys) →
        @Eq (PredInterp (OptionPred P k) M)
          (PredInterp.neg (PredInterp.optionExtend I₀ k S₀))
          (PredInterp.optionExtend I₀.neg k S₁) := by
      intro I₀ S₀ S₁ hS
      funext l x ys
      rcases x with p | ⟨⟨j, hj⟩, rfl⟩
      · rfl
      · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact propext (hS ys).symm
    constructor
    · intro h R
      obtain ⟨R', hR'⟩ := ComplementClosed.exists_compl (G := G) k R
      have h' := (abstractRealize_dualPred_of_isSO G φ hφ v
        (PredInterp.optionExtend I k (G.γ k R')) xs).mp (h R')
      rwa [hOpt I (G.γ k R') (G.γ k R) (fun ys ↦ by simp [hR'])] at h'
    · intro h R'
      obtain ⟨R, hR⟩ := ComplementClosed.exists_compl (G := G) k R'
      rw [abstractRealize_dualPred_of_isSO G φ hφ v
        (PredInterp.optionExtend I k (G.γ k R')) xs,
        hOpt I (G.γ k R') (G.γ k R) hR]
      exact h R
  | _, _, .lfp _ _ _ _, hφ, _, _, _ => False.elim hφ

theorem realize_dualPred_of_isSO {M : Type u'} [L.Structure M]
    (φ : SOLFPFormula L α P n) (hφ : φ.IsSO)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    φ.dualPred.Realize v I xs ↔ φ.Realize v I.neg xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_dualPred_of_isSO (ModelAbstraction.standard M) φ hφ v I xs

theorem abstractRealize_exsPred {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {m : ℕ} (ks : Fin m → ℕ) {P : PredSig}
      (φ : SOLFPFormula L α (SimPred P ks) n)
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (exsPred ks φ).AbstractRealize G v I xs ↔
        ∃ Y : ∀ j : Fin m, G.V (ks j),
          φ.AbstractRealize G v
            (PredInterp.simExtend I ks (fun j ↦ G.γ (ks j) (Y j))) xs
  | 0, ks, P, φ, v, I, xs => by
    simp only [exsPred_zero, abstractRealize_mapPred]
    constructor
    · intro h
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (PredInterp.simExtend I ks (fun j ↦ G.γ (ks j) (Fin.elim0 j)))
          (PredInterp.comap (PredHom.simZeroElim P ks) I) := by
        funext l x ys
        rcases x with p | ⟨j, _⟩
        · rfl
        · exact Fin.elim0 j
      rwa [hI]
    · rintro ⟨Y, h⟩
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (PredInterp.simExtend I ks (fun j ↦ G.γ (ks j) (Y j)))
          (PredInterp.comap (PredHom.simZeroElim P ks) I) := by
        funext l x ys
        rcases x with p | ⟨j, _⟩
        · rfl
        · exact Fin.elim0 j
      rwa [hI] at h
  | m + 1, ks, P, φ, v, I, xs => by
    rw [exsPred_succ, abstractRealize_exsPred G (Fin.tail ks) _ v I xs]
    simp only [abstractRealize_exPred, abstractRealize_mapPred]
    constructor
    · rintro ⟨Ytail, R0, h⟩
      let Y : ∀ j : Fin (m + 1), G.V (ks j) :=
        Fin.cons (α := fun j ↦ G.V (ks j)) R0 Ytail
      refine ⟨Y, ?_⟩
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (PredInterp.simExtend I ks (fun j ↦ G.γ (ks j) (Y j)))
          (PredInterp.comap (PredHom.simSuccSplit P ks)
            (PredInterp.optionExtend
              (PredInterp.simExtend I (Fin.tail ks) (fun j ↦ G.γ (Fin.tail ks j) (Ytail j)))
              (ks 0) (G.γ (ks 0) R0))) := by
        funext l x ys
        rcases x with p | ⟨⟨j, hj⟩, rfl⟩
        · rfl
        · cases j with
          | zero => rfl
          | succ j' => rfl
      rwa [hI]
    · rintro ⟨Y, h⟩
      refine ⟨Fin.tail Y, Y 0, ?_⟩
      have hI : @Eq (PredInterp (SimPred P ks) M)
          (PredInterp.comap (PredHom.simSuccSplit P ks)
            (PredInterp.optionExtend
              (PredInterp.simExtend I (Fin.tail ks) (fun j ↦ G.γ (Fin.tail ks j) (Fin.tail Y j)))
              (ks 0) (G.γ (ks 0) (Y 0))))
          (PredInterp.simExtend I ks (fun j ↦ G.γ (ks j) (Y j))) := by
        funext l x ys
        rcases x with p | ⟨⟨j, hj⟩, rfl⟩
        · rfl
        · cases j with
          | zero => rfl
          | succ j' => rfl
      rwa [hI]

theorem realize_exsPred {M : Type u'} [L.Structure M]
    {m : ℕ} (ks : Fin m → ℕ) (φ : SOLFPFormula L α (SimPred P ks) n)
    (v : α → M) (I : PredInterp P M) (xs : Fin n → M) :
    (exsPred ks φ).Realize v I xs ↔
      ∃ R : ∀ j : Fin m, (Fin (ks j) → M) → Prop,
        φ.Realize v (PredInterp.simExtend I ks R) xs := by
  simp only [← abstractRealize_standard]
  exact abstractRealize_exsPred (ModelAbstraction.standard M) ks φ v I xs

private theorem fin_snoc_append {M : Type u'} {n k : ℕ}
    (xs : Fin n → M) (ys : Fin (k + 1) → M) :
    Fin.snoc (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) = Fin.append xs ys := by
  ext i
  refine Fin.addCases (m := n) (n := k + 1)
    (motive := fun (i : Fin (n + (k + 1))) ↦
      Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) i =
        Fin.append xs ys i) (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left]
    have hcast : Fin.castAdd (k + 1) a = (Fin.castAdd k a).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := rfl
      rw [hlast, Fin.snoc_last]
    · have hcast : Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, Fin.append_right]
      rfl

private theorem fin_append_snoc {M : Type u'} {n k : ℕ}
    (xs : Fin n → M) (ys : Fin k → M) (a : M) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  ext i
  refine Fin.addCases (m := n) (n := k + 1)
    (motive := fun (i : Fin (n + (k + 1))) ↦
      Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) a i = Fin.append xs (Fin.snoc ys a) i)
    (fun a' ↦ ?_) (fun b' ↦ ?_) i
  · rw [Fin.append_left]
    have hcast : Fin.castAdd (k + 1) a' = (Fin.castAdd k a').castSucc := rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun j ↦ ?_) b'
    · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := rfl
      rw [hlast, Fin.snoc_last, Fin.snoc_last]
    · have hcast : Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, Fin.append_right, Fin.snoc_castSucc]

private theorem fin_append_zero {M : Type u'} {n : ℕ} (xs : Fin n → M) :
    Fin.append xs (default : Fin 0 → M) = xs := by
  ext i
  exact Fin.append_left xs (default : Fin 0 → M) i

theorem abstractRealize_alls {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k))
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (alls k φ).AbstractRealize G v I xs ↔
        ∀ ys : Fin k → M, φ.AbstractRealize G v I (Fin.append xs ys)
  | n, 0, φ, v, I, xs => by
    simp only [alls_zero, Unique.forall_iff, fin_append_zero]
  | n, k + 1, φ, v, I, xs => by
    rw [alls_succ, abstractRealize_alls G k φ.all v I xs]
    simp only [abstractRealize_all]
    exact ⟨fun h ys ↦ by simpa only [fin_snoc_append] using h (Fin.init ys) (ys (Fin.last k)),
      fun h ys a ↦ by simpa only [fin_append_snoc] using h (Fin.snoc ys a)⟩

theorem realize_alls {M : Type u'} [L.Structure M] :
    ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k))
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (alls k φ).Realize v I xs ↔
        ∀ ys : Fin k → M, φ.Realize v I (Fin.append xs ys) := by
  intro n k φ v I xs
  simp only [← abstractRealize_standard]
  exact abstractRealize_alls (ModelAbstraction.standard M) k φ v I xs

theorem abstractRealize_exs {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k))
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (exs k φ).AbstractRealize G v I xs ↔
        ∃ ys : Fin k → M, φ.AbstractRealize G v I (Fin.append xs ys)
  | n, 0, φ, v, I, xs => by
    simp only [exs_zero, Unique.exists_iff, fin_append_zero]
  | n, k + 1, φ, v, I, xs => by
    rw [exs_succ, abstractRealize_exs G k φ.ex v I xs]
    simp only [abstractRealize_ex]
    exact ⟨fun ⟨ys, a, h⟩ ↦ ⟨Fin.snoc ys a, by simpa only [fin_append_snoc] using h⟩,
      fun ⟨ys, h⟩ ↦ ⟨Fin.init ys, ys (Fin.last k), by simpa only [fin_snoc_append] using h⟩⟩

theorem realize_exs {M : Type u'} [L.Structure M] :
    ∀ {n : ℕ} (k : ℕ) (φ : SOLFPFormula L α P (n + k))
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (exs k φ).Realize v I xs ↔
        ∃ ys : Fin k → M, φ.Realize v I (Fin.append xs ys) := by
  intro n k φ v I xs
  simp only [← abstractRealize_standard]
  exact abstractRealize_exs (ModelAbstraction.standard M) k φ v I xs

theorem realize_ofBoundedFormula {M : Type u'} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (ofBoundedFormula (P := P) φ).Realize v I xs ↔ φ.Realize v xs
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal _ _, _, _, _ => Iff.rfl
  | _, .rel _ _, _, _, _ => Iff.rfl
  | _, .imp φ₁ φ₂, v, I, xs =>
    imp_congr (realize_ofBoundedFormula φ₁ v I xs) (realize_ofBoundedFormula φ₂ v I xs)
  | _, .all φ, v, I, xs =>
    forall_congr' fun a ↦ realize_ofBoundedFormula φ v I (Fin.snoc xs a)

theorem realize_toBoundedFormula {M : Type u'} [L.Structure M] :
    ∀ {P : PredSig} {n : ℕ} (φ : SOLFPFormula L α P n) (h : φ.IsPureFO)
      (v : α → M) (I : PredInterp P M) (xs : Fin n → M),
      (φ.toBoundedFormula h).Realize v xs ↔ φ.Realize v I xs
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _, _, _ => Iff.rfl
  | _, _, .predVar _ _, h, _, _, _ => False.elim h
  | _, _, .imp φ₁ φ₂, h, v, I, xs =>
    imp_congr (realize_toBoundedFormula φ₁ h.1 v I xs)
      (realize_toBoundedFormula φ₂ h.2 v I xs)
  | _, _, .all φ, h, v, I, xs =>
    forall_congr' fun a ↦ realize_toBoundedFormula φ h v I (Fin.snoc xs a)
  | _, _, .allPred _ _, h, _, _, _ => False.elim h
  | _, _, .lfp _ _ _ _, h, _, _, _ => False.elim h

theorem isLFP_lfp {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n)) (hfo : ∀ j, (Φ j).IsFO) :
    (SOLFPFormula.lfp ks i Φ ts).IsLFP := hfo

theorem isWellFormed_lfp {m : ℕ} (ks : Fin m → ℕ) (i : Fin m)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (ts : Fin (ks i) → L.Term (α ⊕ Fin n))
    (hfo : ∀ j, (Φ j).IsFO) (hpos : ∀ j, OccursPos (simBoundSet P ks) (Φ j)) :
    (SOLFPFormula.lfp ks i Φ ts).IsWellFormed := ⟨hfo, hpos⟩

theorem isLFP_substBound :
    ∀ {P : PredSig} {n k : ℕ} (φ : SOLFPFormula L α P n) (σ : Fin n → L.Term (α ⊕ Fin k)),
      φ.IsLFP ↔ (φ.substBound σ).IsLFP
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, .equal _ _, _ => Iff.rfl
  | _, _, _, .rel _ _, _ => Iff.rfl
  | _, _, _, .predVar _ _, _ => Iff.rfl
  | _, _, _, .imp φ₁ φ₂, σ =>
    and_congr (isLFP_substBound φ₁ σ) (isLFP_substBound φ₂ σ)
  | _, _, _, .all φ, _ => isLFP_substBound φ _
  | _, _, _, .allPred _ _, _ => Iff.rfl
  | _, _, _, .lfp _ _ _ _, _ => Iff.rfl

theorem isLFP_substPredHom_of_isFO :
    ∀ {P Q : PredSig} {n : ℕ} (σ : ∀ {k}, P k → SOLFPFormula L α Q k)
      (φ : SOLFPFormula L α P n),
      φ.IsFO → (∀ {k} (p : P k), (σ p).IsLFP) → (substPredHom σ φ).IsLFP
  | _, _, _, _, .falsum, _, _ => trivial
  | _, _, _, _, .equal _ _, _, _ => trivial
  | _, _, _, _, .rel _ _, _, _ => trivial
  | _, _, _, σ, .predVar X ts, _, hσ => (isLFP_substBound (σ X) ts).mp (hσ X)
  | _, _, _, σ, .imp φ₁ φ₂, hφ, hσ =>
    ⟨isLFP_substPredHom_of_isFO σ φ₁ hφ.1 hσ, isLFP_substPredHom_of_isFO σ φ₂ hφ.2 hσ⟩
  | _, _, _, σ, .all φ, hφ, hσ => isLFP_substPredHom_of_isFO σ φ hφ hσ
  | _, _, _, _, .allPred _ _, hφ, _ => False.elim hφ
  | _, _, _, _, .lfp _ _ _ _, hφ, _ => False.elim hφ

theorem isLFP_substPred_of_isFO {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.IsFO) (hχ : ∀ j, (χ j).IsLFP) : (φ.substPred χ).IsLFP := by
  refine isLFP_substPredHom_of_isFO _ φ hφ fun {_} x ↦ ?_
  rcases x with _ | ⟨j, rfl⟩
  · trivial
  · exact hχ j

theorem isWellFormed_substPred_of_isFO {m : ℕ} {ks : Fin m → ℕ}
    (φ : SOLFPFormula L α (SimPred P ks) n)
    (χ : ∀ j : Fin m, SOLFPFormula L α P (ks j))
    (hφ : φ.IsFO) (hχ : ∀ j, (χ j).IsWellFormed) : (φ.substPred χ).IsWellFormed :=
  isWellFormed_substPred_of_isSO φ χ (isSO_of_isFO φ hφ) hχ

/-! ### 5. Polarity Monotonicity and Fixed-Point Operator Monotonicity -/

theorem abstractRealize_mono_of_occursPos_aux {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) :
    ∀ {P : PredSig} (S : ∀ {k}, P k → Prop) {n : ℕ} (φ : SOLFPFormula L α P n)
      (v : α → M) (I J : PredInterp P M), PredInterp.MonotoneOn S I J →
      ∀ (xs : Fin n → M),
        (OccursPos S φ → φ.AbstractRealize G v I xs → φ.AbstractRealize G v J xs) ∧
        (OccursNeg S φ → φ.AbstractRealize G v J xs → φ.AbstractRealize G v I xs)
  | _, _, _, .falsum, _, _, _, _, _ => ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | _, _, _, .equal _ _, _, _, _, _, _ => ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | _, _, _, .rel _ _, _, _, _, _, _ => ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | _, S, _, .predVar X ts, v, I, J, hIJ, xs => by
    simp only [OccursPos, OccursNeg, abstractRealize_predVar]
    refine ⟨fun _ h ↦ ?_, fun hneg h ↦ (hIJ.eq_off X hneg _).mpr h⟩
    by_cases hX : S X
    · exact hIJ.le_on X hX _ h
    · exact (hIJ.eq_off X hX _).mp h
  | _, S, _, .imp φ₁ φ₂, v, I, J, hIJ, xs => by
    obtain ⟨ih₁p, ih₁n⟩ := abstractRealize_mono_of_occursPos_aux G S φ₁ v I J hIJ xs
    obtain ⟨ih₂p, ih₂n⟩ := abstractRealize_mono_of_occursPos_aux G S φ₂ v I J hIJ xs
    simp only [OccursPos, OccursNeg, abstractRealize_imp]
    exact ⟨fun ⟨hn, hp⟩ h h1 ↦ ih₂p hp (h (ih₁n hn h1)),
      fun ⟨hp, hn⟩ h h1 ↦ ih₂n hn (h (ih₁p hp h1))⟩
  | _, S, _, .all φ, v, I, J, hIJ, xs => by
    simp only [OccursPos, OccursNeg, abstractRealize_all]
    exact ⟨fun hp h a ↦ (abstractRealize_mono_of_occursPos_aux G S φ v I J hIJ _).1 hp (h a),
      fun hn h a ↦ (abstractRealize_mono_of_occursPos_aux G S φ v I J hIJ _).2 hn (h a)⟩
  | _, S, _, .allPred k φ, v, I, J, hIJ, xs => by
    simp only [OccursPos, OccursNeg, abstractRealize_allPred]
    refine ⟨fun hp h R ↦ ?_, fun hn h R ↦ ?_⟩
    · exact (abstractRealize_mono_of_occursPos_aux G (liftPredSetSim S ![k]) φ v
        (PredInterp.optionExtend I k (G.γ k R)) (PredInterp.optionExtend J k (G.γ k R))
        (PredInterp.monotoneOn_optionExtend hIJ k (G.γ k R)) xs).1 hp (h R)
    · exact (abstractRealize_mono_of_occursPos_aux G (liftPredSetSim S ![k]) φ v
        (PredInterp.optionExtend I k (G.γ k R)) (PredInterp.optionExtend J k (G.γ k R))
        (PredInterp.monotoneOn_optionExtend hIJ k (G.γ k R)) xs).2 hn (h R)
  | _, S, _, .lfp (m := m) ks i Φ ts, v, I, J, hIJ, xs => by
    simp only [OccursPos, OccursNeg, abstractRealize_lfp]
    refine ⟨fun hp h ↦ ?_, fun hn h ↦ ?_⟩
    · have hle : rawLfp (fun Y : ∀ j : Fin m, G.V (ks j) ↦ fun j ↦ G.α (ks j) (fun ys ↦
            (Φ j).AbstractRealize G v
              (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))) ys)) ≤
          rawLfp (fun Y : ∀ j : Fin m, G.V (ks j) ↦ fun j ↦ G.α (ks j) (fun ys ↦
            (Φ j).AbstractRealize G v
              (PredInterp.simExtend J ks (fun r ↦ G.γ (ks r) (Y r))) ys)) :=
        rawLfp_mono_fun fun Y j ↦ (G.gc (ks j)).monotone_l fun ys h' ↦
          (abstractRealize_mono_of_occursPos_aux G (liftPredSetSim S ks) (Φ j) v
            (PredInterp.simExtend I ks _) (PredInterp.simExtend J ks _)
            (PredInterp.monotoneOn_simExtend hIJ ks _) ys).1 (hp j) h'
      exact (G.gc (ks i)).monotone_u (hle i) _ h
    · have hle : rawLfp (fun Y : ∀ j : Fin m, G.V (ks j) ↦ fun j ↦ G.α (ks j) (fun ys ↦
            (Φ j).AbstractRealize G v
              (PredInterp.simExtend J ks (fun r ↦ G.γ (ks r) (Y r))) ys)) ≤
          rawLfp (fun Y : ∀ j : Fin m, G.V (ks j) ↦ fun j ↦ G.α (ks j) (fun ys ↦
            (Φ j).AbstractRealize G v
              (PredInterp.simExtend I ks (fun r ↦ G.γ (ks r) (Y r))) ys)) :=
        rawLfp_mono_fun fun Y j ↦ (G.gc (ks j)).monotone_l fun ys h' ↦
          (abstractRealize_mono_of_occursPos_aux G (liftPredSetSim S ks) (Φ j) v
            (PredInterp.simExtend I ks _) (PredInterp.simExtend J ks _)
            (PredInterp.monotoneOn_simExtend hIJ ks _) ys).2 (hn j) h'
      exact (G.gc (ks i)).monotone_u (hle i) _ h

theorem abstractRealize_mono_of_occursPos {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) (S : ∀ {k}, P k → Prop)
    (φ : SOLFPFormula L α P n) (hpos : OccursPos S φ)
    (v : α → M) {I J : PredInterp P M} (hIJ : PredInterp.MonotoneOn S I J)
    (xs : Fin n → M) (h : φ.AbstractRealize G v I xs) :
    φ.AbstractRealize G v J xs :=
  (abstractRealize_mono_of_occursPos_aux G S φ v I J hIJ xs).1 hpos h

theorem abstractRealize_anti_of_occursNeg {M : Type u'} [L.Structure M]
    (G : ModelAbstraction.{u', z} M) (S : ∀ {k}, P k → Prop)
    (φ : SOLFPFormula L α P n) (hneg : OccursNeg S φ)
    (v : α → M) {I J : PredInterp P M} (hIJ : PredInterp.MonotoneOn S I J)
    (xs : Fin n → M) (h : φ.AbstractRealize G v J xs) :
    φ.AbstractRealize G v I xs :=
  (abstractRealize_mono_of_occursPos_aux G S φ v I J hIJ xs).2 hneg h

theorem realize_mono_of_occursPos {M : Type u'} [L.Structure M]
    (S : ∀ {k}, P k → Prop) (φ : SOLFPFormula L α P n) (hpos : OccursPos S φ)
    (v : α → M) {I J : PredInterp P M} (hIJ : PredInterp.MonotoneOn S I J)
    (xs : Fin n → M) (h : φ.Realize v I xs) :
    φ.Realize v J xs := by
  simp only [← abstractRealize_standard] at h ⊢
  exact abstractRealize_mono_of_occursPos (ModelAbstraction.standard M) S φ hpos v hIJ xs h

theorem realize_anti_of_occursNeg {M : Type u'} [L.Structure M]
    (S : ∀ {k}, P k → Prop) (φ : SOLFPFormula L α P n) (hneg : OccursNeg S φ)
    (v : α → M) {I J : PredInterp P M} (hIJ : PredInterp.MonotoneOn S I J)
    (xs : Fin n → M) (h : φ.Realize v J xs) :
    φ.Realize v I xs := by
  simp only [← abstractRealize_standard] at h ⊢
  exact abstractRealize_anti_of_occursNeg (ModelAbstraction.standard M) S φ hneg v hIJ xs h

theorem monotone_abstractSimFixedPointOpFun (M : Type u') [L.Structure M]
    (G : ModelAbstraction.{u', z} M) (v : α → M) (I : PredInterp P M)
    {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (hpos : ∀ j : Fin m, OccursPos (simBoundSet P ks) (Φ j)) :
    Monotone (abstractSimFixedPointOpFun M G v I ks Φ) := by
  intro Y₁ Y₂ hY j
  refine (G.gc (ks j)).monotone_l fun ys h ↦ ?_
  have hγ : (fun r ↦ G.γ (ks r) (Y₁ r)) ≤ (fun r ↦ G.γ (ks r) (Y₂ r)) :=
    fun r ↦ (G.gc (ks r)).monotone_u (hY r)
  exact abstractRealize_mono_of_occursPos G (simBoundSet P ks) (Φ j) (hpos j) v
    (PredInterp.monotoneOn_simExtend_bound I ks hγ) ys h

theorem monotone_simFixedPointOpFun (M : Type u') [L.Structure M]
    (v : α → M) (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (hpos : ∀ j : Fin m, OccursPos (simBoundSet P ks) (Φ j)) :
    Monotone (simFixedPointOpFun M v I ks Φ) := by
  intro X₁ X₂ hX j ys h
  exact realize_mono_of_occursPos (simBoundSet P ks) (Φ j) (hpos j) v
    (PredInterp.monotoneOn_simExtend_bound I ks hX) ys h

theorem monotone_closedSimFixedPointOpFun (M : Type u') [L.Structure M]
    (I : PredInterp P M) {m : ℕ} (ks : Fin m → ℕ)
    (Φ : ∀ j : Fin m, SOLFPFormula L α (SimPred P ks) (ks j))
    (hpos : ∀ j : Fin m, OccursPos (simBoundSet P ks) (Φ j)) :
    Monotone (closedSimFixedPointOpFun M I ks Φ) :=
  fun _ _ hX j ys h v' ↦
    monotone_simFixedPointOpFun M v' I ks Φ hpos hX j ys (h v')

end SOLFPFormula

end PaperLib.Logic.SecondOrder.FixedPoint
