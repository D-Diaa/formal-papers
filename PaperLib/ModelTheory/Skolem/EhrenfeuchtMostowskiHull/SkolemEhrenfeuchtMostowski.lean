module

public import Mathlib.ModelTheory.Types
public import PaperLib.ModelTheory.Classification.Basic
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Substructures
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.LanguageMap
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.WellFoundedSet

/-!
# Canonical Iterated Skolemization, Ramsey Indiscernibles, and Ehrenfeucht–Mostowski Models

This module formalizes three foundational constructions of first-order model theory under
standard Lean axioms:

1. **Canonical iterated Skolemization and Skolem hulls (Tarski–Vaught)**:
   We construct the canonical iterated Skolem hierarchy `skolemPrefix L k` and its direct limit
   `skolemLanguage L` without universe bumps, prove finite-stage pullback of every bounded
   formula, bound `(skolemLanguage L).card ≤ max ℵ₀ L.card`, equip any nonempty `L`-structure
   with a built-in Skolem expansion `skolemLanguageStructure`, and prove via the Tarski–Vaught
   test that every `skolemLanguage L`-substructure of a model of `skolemAxioms L` is elementary
   with elementary `L`-reduct and cardinality-bounded Skolem hulls.
2. **Order-indiscernible sequences via finite hypergraph Ramsey and compactness**:
   Using finite hypergraph Ramsey (`Finset.exists_isHypergraphRamsey`) and compactness
   (`Theory.isSatisfiable_iff_isFinitelySatisfiable`), we construct injective order-indiscernible
   sequences indexed by any linear order `(I, <)` in models of any theory with an infinite
   model, together with elementary-extension versions over an infinite base structure.
3. **Ehrenfeucht–Mostowski models `EM(I)`, automorphism lifting, and bounded realized types**:
   We define Ehrenfeucht–Mostowski hulls `ehrenfeuchtMostowskiHull`, construct `EM(I)` models,
   prove unique functorial lifting of order automorphisms `I ≃o I` to automorphisms of `EM(I)`,
   and bound realized `k`-types over `EM(B)` for finite `B` and for well-ordered `I` via
   Dedekind-cut profiles.

Concrete positive and negative witnesses separate Skolem hulls from arbitrary substructures
and exhibit a non-trivial shift automorphism on `EM(ℤ)`.
-/

public section

namespace ModelTheory.RobinsonBethEMAxGroth

open FirstOrder Language Structure Cardinal

universe u v w w' u₁

/-! ## Section 1: Canonical Iterated Skolemization and Skolem Hulls -/

section Skolem

variable (L : Language.{u, v})

/-- The `k`-th stage of the canonical iterated Skolem language over `L`. -/
@[expose] def skolemPrefix : ℕ → Language.{max u v, v}
  | 0 => ⟨fun n ↦ ULift.{v} (L.Functions n), L.Relations⟩
  | k + 1 =>
    ⟨fun n ↦ (skolemPrefix k).Functions n ⊕ (skolemPrefix k).BoundedFormula Empty (n + 1),
      L.Relations⟩

/-- Definitional unfolding of `skolemPrefix` at stage `0`. -/
theorem skolemPrefix_zero_def :
    skolemPrefix L 0 = ⟨fun n ↦ ULift.{v} (L.Functions n), L.Relations⟩ := rfl

/-- Definitional unfolding of `skolemPrefix` at stage `k + 1`. -/
theorem skolemPrefix_succ_def (k : ℕ) :
    skolemPrefix L (k + 1) =
      ⟨fun n ↦ (skolemPrefix L k).Functions n ⊕ (skolemPrefix L k).BoundedFormula Empty (n + 1),
        L.Relations⟩ := rfl

@[simp, grind =] theorem skolemPrefix_relations (k : ℕ) :
    (skolemPrefix L k).Relations = L.Relations := by cases k <;> rfl

/-- The canonical step inclusion `skolemPrefix L k →ᴸ skolemPrefix L (k + 1)`. -/
def skolemPrefixStep (k : ℕ) : skolemPrefix L k →ᴸ skolemPrefix L (k + 1) where
  onFunction {_} f := Sum.inl f
  onRelation {_} R := by cases k <;> exact R

/-- Function symbols of the full Skolemized language `skolemLanguage L`. -/
inductive SkolemFunc (n : ℕ) : Type (max u v)
  | base (f : ULift.{v} (L.Functions n)) : SkolemFunc n
  | skolem (k : ℕ) (φ : (skolemPrefix L k).BoundedFormula Empty (n + 1)) : SkolemFunc n

/-- The full canonical Skolemized language `skolemLanguage L` without universe bump. -/
@[expose] def skolemLanguage : Language.{max u v, v} where
  Functions := SkolemFunc L
  Relations := L.Relations

/-- Definitional equality for `skolemLanguage`. -/
theorem skolemLanguage_def : skolemLanguage L = ⟨SkolemFunc L, L.Relations⟩ := rfl

/-- The canonical language homomorphism `L →ᴸ skolemLanguage L`. -/
@[expose] def skolemBaseHom : L →ᴸ skolemLanguage L where
  onFunction {_} f := SkolemFunc.base (ULift.up f)
  onRelation {_} R := R

/-- Definitional equality for `skolemBaseHom`. -/
theorem skolemBaseHom_def :
    skolemBaseHom L = ⟨fun {_} f ↦ SkolemFunc.base (ULift.up f), fun {_} R ↦ R⟩ := rfl

/-- `skolemBaseHom L` is injective. -/
theorem skolemBaseHom_injective : (skolemBaseHom L).Injective :=
  ⟨fun {_} _ _ h ↦ ULift.up.inj (SkolemFunc.base.inj h), fun {_} _ _ h ↦ h⟩

/-- The canonical language homomorphism from stage `k` into `skolemLanguage L`. -/
@[expose] def skolemPrefixHom : ∀ k : ℕ, skolemPrefix L k →ᴸ skolemLanguage L
  | 0 => ⟨fun {_} f ↦ SkolemFunc.base f, fun {_} R ↦ R⟩
  | k + 1 =>
    ⟨fun {_} f ↦ Sum.elim (fun g ↦ (skolemPrefixHom k).onFunction g) (SkolemFunc.skolem k) f,
      fun {_} R ↦ R⟩

@[simp, grind =] theorem skolemPrefixHom_comp_step (k : ℕ) :
    (skolemPrefixHom L (k + 1)).comp (skolemPrefixStep L k) = skolemPrefixHom L k := by
  apply LHom.funext <;> [exact funext fun _ ↦ funext fun _ ↦ rfl; cases k <;> rfl]

private theorem skolemPrefixHom_stage_lt :
    ∀ (k n : ℕ) (f : (skolemPrefix L k).Functions n) (m : ℕ)
      (φ : (skolemPrefix L m).BoundedFormula Empty (n + 1)),
      (skolemPrefixHom L k).onFunction f = SkolemFunc.skolem m φ → m < k
  | 0, _, _, _, _, h => by cases h
  | k + 1, n, Sum.inl f, m, φ, h => Nat.lt_succ_of_lt (skolemPrefixHom_stage_lt k n f m φ h)
  | k + 1, _, Sum.inr _, _, _, h => by cases h; exact Nat.lt_succ_self k

/-- Each stage embedding `skolemPrefixHom L k` is injective. -/
theorem skolemPrefixHom_injective : ∀ k : ℕ, (skolemPrefixHom L k).Injective
  | 0 => ⟨fun {_} _ _ h ↦ SkolemFunc.base.inj h, fun {_} _ _ h ↦ h⟩
  | k + 1 => by
    have ih := skolemPrefixHom_injective k
    refine ⟨fun {n} f g h ↦ ?_, fun {_} _ _ h ↦ h⟩
    rcases f with f | f <;> rcases g with g | g
    · exact congrArg Sum.inl (ih.onFunction h)
    · exact absurd (skolemPrefixHom_stage_lt L k n f k g h) (Nat.lt_irrefl k)
    · exact absurd (skolemPrefixHom_stage_lt L k n g k f h.symm) (Nat.lt_irrefl k)
    · cases h; rfl

end Skolem

section StagePullback

variable {L : Language.{u, v}}

private def castPrefixRel : ∀ k {n}, (skolemLanguage L).Relations n → (skolemPrefix L k).Relations n
  | 0, _, R | _ + 1, _, R => R

private theorem skolemPrefixHom_castPrefixRel (k : ℕ) {n : ℕ} (R : (skolemLanguage L).Relations n) :
    (skolemPrefixHom L k).onRelation (castPrefixRel k R) = R := by cases k <;> rfl

private def funcStage {n : ℕ} : SkolemFunc L n → ℕ
  | .base _ => 0
  | .skolem k _ => k + 1

private def liftPrefixFunc {n j : ℕ} :
    ∀ {k}, j ≤ k → (skolemPrefix L j).Functions n → (skolemPrefix L k).Functions n
  | 0, h, f => Nat.le_zero.mp h ▸ f
  | k + 1, h, f => if hk : j = k + 1 then hk ▸ f else
      Sum.inl (liftPrefixFunc (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)) f)

private theorem skolemPrefixHom_liftPrefixFunc {n j : ℕ} :
    ∀ {k} (h : j ≤ k) (f : (skolemPrefix L j).Functions n),
      (skolemPrefixHom L k).onFunction (liftPrefixFunc h f) = (skolemPrefixHom L j).onFunction f
  | 0, h, _ => by cases Nat.le_zero.mp h; rfl
  | k + 1, h, f => by
    by_cases hk : j = k + 1
    · subst hk; simp [liftPrefixFunc]
    · simp only [liftPrefixFunc, hk, ↓reduceDIte]; exact skolemPrefixHom_liftPrefixFunc _ f

private def pullbackFunc {n : ℕ} :
    ∀ (f : SkolemFunc L n) k, funcStage f ≤ k → (skolemPrefix L k).Functions n
  | .base f, k, _ => liftPrefixFunc (Nat.zero_le k) f
  | .skolem _ φ, _, hk => liftPrefixFunc hk (Sum.inr φ)

private theorem skolemPrefixHom_pullbackFunc {n : ℕ} (f : SkolemFunc L n) (k : ℕ)
    (hk : funcStage f ≤ k) : (skolemPrefixHom L k).onFunction (pullbackFunc f k hk) = f := by
  cases f with
  | base _ => exact skolemPrefixHom_liftPrefixFunc (Nat.zero_le k) _
  | skolem _ _ => exact skolemPrefixHom_liftPrefixFunc hk _

private def termStage {α : Type*} : (skolemLanguage L).Term α → ℕ
  | .var _ => 0
  | .func f ts => max (funcStage f) (Finset.univ.sup fun i ↦ termStage (ts i))

private def pullbackTerm {α : Type*} :
    ∀ (t : (skolemLanguage L).Term α) k, termStage t ≤ k → (skolemPrefix L k).Term α
  | .var a, _, _ => .var a
  | .func f ts, k, hk => .func (pullbackFunc f k (le_trans (le_max_left _ _) hk)) fun i ↦
      pullbackTerm (ts i) k (le_trans (Finset.le_sup (f := fun j ↦ termStage (ts j))
        (Finset.mem_univ i)) (le_trans (le_max_right _ _) hk))

private theorem skolemPrefixHom_pullbackTerm {α : Type*} (t : (skolemLanguage L).Term α) (k : ℕ)
    (hk : termStage t ≤ k) : (skolemPrefixHom L k).onTerm (pullbackTerm t k hk) = t := by
  induction t with
  | var _ => rfl
  | func f _ ih =>
    exact congrArg₂ Term.func (skolemPrefixHom_pullbackFunc f k _) (funext fun i ↦ ih i _)

private def formulaStage {α : Type*} : ∀ {n : ℕ}, (skolemLanguage L).BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (termStage t₁) (termStage t₂)
  | _, .rel _ ts => Finset.univ.sup fun i ↦ termStage (ts i)
  | _, .imp φ₁ φ₂ => max (formulaStage φ₁) (formulaStage φ₂)
  | _, .all φ => formulaStage φ

private def pullbackBoundedFormula {α : Type*} :
    ∀ {n : ℕ} (φ : (skolemLanguage L).BoundedFormula α n) k,
      formulaStage φ ≤ k → (skolemPrefix L k).BoundedFormula α n
  | _, .falsum, _, _ => .falsum
  | _, .equal t₁ t₂, k, hk => .equal (pullbackTerm t₁ k (le_trans (le_max_left _ _) hk))
      (pullbackTerm t₂ k (le_trans (le_max_right _ _) hk))
  | _, .rel R ts, k, hk => .rel (castPrefixRel k R) fun i ↦ pullbackTerm (ts i) k
      (le_trans (Finset.le_sup (f := fun j ↦ termStage (ts j)) (Finset.mem_univ i)) hk)
  | _, .imp φ₁ φ₂, k, hk => .imp (pullbackBoundedFormula φ₁ k (le_trans (le_max_left _ _) hk))
      (pullbackBoundedFormula φ₂ k (le_trans (le_max_right _ _) hk))
  | _, .all φ, k, hk => .all (pullbackBoundedFormula φ k hk)

private theorem skolemPrefixHom_pullbackBoundedFormula {α : Type*} :
    ∀ {n : ℕ} (φ : (skolemLanguage L).BoundedFormula α n) k (hk : formulaStage φ ≤ k),
      (skolemPrefixHom L k).onBoundedFormula (pullbackBoundedFormula φ k hk) = φ
  | _, .falsum, _, _ => rfl
  | _, .equal _ _, _, _ =>
    congrArg₂ BoundedFormula.equal (skolemPrefixHom_pullbackTerm _ _ _)
      (skolemPrefixHom_pullbackTerm _ _ _)
  | _, .rel _ _, _, _ =>
    congrArg₂ BoundedFormula.rel (skolemPrefixHom_castPrefixRel _ _)
      (funext fun _ ↦ skolemPrefixHom_pullbackTerm _ _ _)
  | _, .imp _ _, _, _ =>
    congrArg₂ BoundedFormula.imp (skolemPrefixHom_pullbackBoundedFormula _ _ _)
      (skolemPrefixHom_pullbackBoundedFormula _ _ _)
  | _, .all φ, k, hk => congrArg BoundedFormula.all (skolemPrefixHom_pullbackBoundedFormula φ k hk)

/-- **Finite-stage pullback**: every bounded formula in `skolemLanguage L` pulls back along
`skolemPrefixHom L k` to some finite stage `k`. -/
theorem exists_skolemPrefix_pullback {α : Type*} {n : ℕ}
    (φ : (skolemLanguage L).BoundedFormula α n) :
    ∃ (k : ℕ) (ψ : (skolemPrefix L k).BoundedFormula α n),
      (skolemPrefixHom L k).onBoundedFormula ψ = φ :=
  ⟨formulaStage φ, pullbackBoundedFormula φ (formulaStage φ) le_rfl,
    skolemPrefixHom_pullbackBoundedFormula φ (formulaStage φ) le_rfl⟩

end StagePullback

/-- Canonical `n`-ary Skolem function symbol associated to `φ`. -/
def skolemFunc (L : Language.{u, v}) {n : ℕ}
    (φ : (skolemLanguage L).BoundedFormula Empty (n + 1)) : (skolemLanguage L).Functions n :=
  SkolemFunc.skolem (formulaStage φ) (pullbackBoundedFormula φ (formulaStage φ) le_rfl)

/-- Skolem axiom sentence `∀ x y, (∃ z, φ(x, z)) → y = f_φ(x) → φ(x, y)`. -/
def skolemAxiom (L : Language.{u, v}) {n : ℕ}
    (φ : (skolemLanguage L).BoundedFormula Empty (n + 1)) : (skolemLanguage L).Sentence :=
  ((φ.ex.liftAt 1 n) ⟹ ((Term.var (Sum.inr (Fin.last n))).bdEqual
    (Term.func (skolemFunc L φ) fun i : Fin n ↦ Term.var (Sum.inr i.castSucc)) ⟹ φ)).alls

/-- The theory of all canonical Skolem axioms in `skolemLanguage L`. -/
def skolemAxioms (L : Language.{u, v}) : (skolemLanguage L).Theory :=
  Set.range fun p : (Σ n : ℕ, (skolemLanguage L).BoundedFormula Empty (n + 1)) ↦ skolemAxiom L p.2

/-- Definitional equality for `skolemAxioms`. -/
theorem skolemAxioms_def (L : Language.{u, v}) :
    skolemAxioms L = Set.range fun p :
      (Σ n : ℕ, (skolemLanguage L).BoundedFormula Empty (n + 1)) ↦ skolemAxiom L p.2 := by rfl

/-- The canonical Skolemization of an `L`-theory `T`. -/
def skolemTheory (L : Language.{u, v}) (T : L.Theory) : (skolemLanguage L).Theory :=
  (skolemBaseHom L).onTheory T ∪ skolemAxioms L

/-- Definitional equality for `skolemTheory`. -/
theorem skolemTheory_def (L : Language.{u, v}) (T : L.Theory) :
    skolemTheory L T = (skolemBaseHom L).onTheory T ∪ skolemAxioms L := by rfl

/-- Semantic characterization of a single Skolem axiom `skolemAxiom L φ`. -/
theorem realize_skolemAxiom_iff {L : Language.{u, v}} {M : Type w} [(skolemLanguage L).Structure M]
    {n : ℕ} (φ : (skolemLanguage L).BoundedFormula Empty (n + 1)) :
    M ⊨ skolemAxiom L φ ↔
      ∀ (x : Fin n → M), (∃ a : M, φ.Realize default (Fin.snoc x a)) →
        φ.Realize default (Fin.snoc x (funMap (skolemFunc L φ) x)) := by
  rw [Sentence.Realize, skolemAxiom, BoundedFormula.realize_alls]
  have hlift : ∀ xs : Fin (n + 1) → M, (φ.ex.liftAt 1 n).Realize default xs ↔
      ∃ a : M, φ.Realize default (Fin.snoc (fun i : Fin n ↦ xs i.castSucc) a) := fun xs ↦ by
    rw [BoundedFormula.realize_liftAt (le_refl n), BoundedFormula.realize_ex,
      (show (xs ∘ fun i : Fin n ↦ if (i : ℕ) < n then Fin.castAdd 1 i else i.addNat 1) =
        fun i : Fin n ↦ xs i.castSucc by ext i; simp; congr 1)]
  refine ⟨fun h x hex ↦ ?_, fun h xs ↦ ?_⟩
  · have hx := h (Fin.snoc x (funMap (skolemFunc L φ) x))
    simp only [BoundedFormula.realize_imp, hlift, BoundedFormula.realize_bdEqual, Term.realize_var,
      Term.realize_func, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hx
    exact hx hex trivial
  · simp only [BoundedFormula.realize_imp, hlift, BoundedFormula.realize_bdEqual, Term.realize_var,
      Term.realize_func, Sum.elim_inr]
    intro hex heq
    rw [(show xs = Fin.snoc (fun i : Fin n ↦ xs i.castSucc) (xs (Fin.last n)) by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i), heq]; exact h _ hex

/-- Semantic characterization of `M ⊨ skolemAxioms L`. -/
theorem models_skolemAxioms_iff {L : Language.{u, v}} {M : Type w}
    [(skolemLanguage L).Structure M] :
    M ⊨ skolemAxioms L ↔
      ∀ (n : ℕ) (φ : (skolemLanguage L).BoundedFormula Empty (n + 1)) (x : Fin n → M),
        (∃ a : M, φ.Realize default (Fin.snoc x a)) →
          φ.Realize default (Fin.snoc x (funMap (skolemFunc L φ) x)) := by
  rw [Theory.model_iff]
  exact ⟨fun h n φ ↦ (realize_skolemAxiom_iff φ).mp (h _ (Set.mem_range.mpr ⟨⟨n, φ⟩, rfl⟩)),
    fun h _ hψ ↦ by rcases Set.mem_range.mp hψ with ⟨⟨n, φ⟩, rfl⟩
                    exact (realize_skolemAxiom_iff φ).mpr (h n φ)⟩

private theorem lift_max_rel_eq (a : Cardinal.{v}) :
    Cardinal.lift.{max u v, v} a = Cardinal.lift.{u, v} a :=
  (show Cardinal.lift.{v, max u v} (Cardinal.lift.{u, v} a) = Cardinal.lift.{max u v, v} a by
    simp).symm.trans (Cardinal.lift_id'.{v, max u v} _)

private theorem mk_sigma_uLift_functions (L : Language.{u, v}) :
    #(Σ n, ULift.{v} (L.Functions n)) = Cardinal.lift.{v, u} #(Σ n, L.Functions n) := by
  rw [← Cardinal.mk_uLift]
  exact Cardinal.mk_congr ⟨fun ⟨n, f⟩ ↦ ULift.up ⟨n, f.down⟩, fun x ↦ ⟨x.down.1, ULift.up x.down.2⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩⟩ ↦ rfl⟩

private theorem card_boundedFormula_succ_le (L' : Language.{max u v, v}) :
    #(Σ n, L'.BoundedFormula Empty (n + 1)) ≤ max ℵ₀ L'.card := by
  have h : #(Σ n, L'.BoundedFormula Empty (n + 1)) ≤ #(Σ n, L'.BoundedFormula Empty n) :=
    ⟨⟨Sigma.map Nat.succ fun _ ↦ id, Nat.succ_injective.sigma_map fun _ ↦ Function.injective_id⟩⟩
  refine h.trans (BoundedFormula.card_le.trans ?_)
  simp only [mk_empty, lift_zero, zero_add, lift_id'.{0, max u v}]; exact le_rfl

private theorem card_skolemPrefix_le (L : Language.{u, v}) :
    ∀ k : ℕ, (skolemPrefix L k).card ≤ max ℵ₀ L.card
  | 0 => (show (skolemPrefix L 0).card = L.card by
      rw [Language.card, Language.card, mk_sum, mk_sum, skolemPrefix_zero_def,
        mk_sigma_uLift_functions, lift_id'.{v, max u v}, lift_max_rel_eq.{u, v}]).le.trans
      (le_max_right _ _)
  | k + 1 => by
    have ih := card_skolemPrefix_le L k
    rw [Language.card, mk_sum, lift_id'.{v, max u v}]
    have hrel : Cardinal.lift.{max u v, v} #(Σ n, (skolemPrefix L (k + 1)).Relations n) ≤
      L.card := by
      rw [Language.card, mk_sum, skolemPrefix_relations, lift_max_rel_eq.{u, v}]; exact le_add_self
    refine add_le_of_le (le_max_left _ _) ?_ (hrel.trans (le_max_right _ _))
    have hsum := mk_sum (Σ n, (skolemPrefix L k).Functions n)
      (Σ n, (skolemPrefix L k).BoundedFormula Empty (n + 1))
    rw [lift_id'.{max u v, max u v}, lift_id'.{max u v, max u v}] at hsum
    rw [(Cardinal.mk_congr
      ⟨fun ⟨n, f⟩ ↦ Sum.elim (fun g ↦ Sum.inl ⟨n, g⟩) (fun φ ↦ Sum.inr ⟨n, φ⟩) f,
        Sum.elim (fun ⟨n, g⟩ ↦ ⟨n, Sum.inl g⟩) (fun ⟨n, φ⟩ ↦ ⟨n, Sum.inr φ⟩),
        fun ⟨_, f⟩ ↦ by cases f <;> rfl, fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl⟩).trans
      hsum]
    exact add_le_of_le (le_max_left _ _)
      ((by rw [Language.card, mk_sum, lift_id'.{v, max u v}]; exact le_self_add :
        _ ≤ (skolemPrefix L k).card).trans ih)
      ((card_boundedFormula_succ_le _).trans (max_le (le_max_left _ _) ih))

/-- Cardinality bound `(skolemLanguage L).card ≤ max ℵ₀ L.card`. -/
theorem card_skolemLanguage_le (L : Language.{u, v}) :
    (skolemLanguage L).card ≤ max ℵ₀ L.card := by
  rw [Language.card, mk_sum, lift_id'.{v, max u v}]
  have hrel : Cardinal.lift.{max u v, v} #(Σ n, (skolemLanguage L).Relations n) ≤ L.card := by
    rw [Language.card, mk_sum, skolemLanguage_def, lift_max_rel_eq.{u, v}]; exact le_add_self
  refine add_le_of_le (le_max_left _ _) ?_ (hrel.trans (le_max_right _ _))
  let e : (Σ n, SkolemFunc L n) ↪ (Σ n, ULift.{v} (L.Functions n)) ⊕
      (Σ k : ℕ, Σ n : ℕ, (skolemPrefix L k).BoundedFormula Empty (n + 1)) :=
    ⟨fun ⟨n, f⟩ ↦ match f with | .base g => .inl ⟨n, g⟩ | .skolem k φ => .inr ⟨k, n, φ⟩,
      fun ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h ↦ by
        cases f₁ <;> cases f₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          Sigma.mk.injEq] at h
        · rcases h with ⟨rfl, hg⟩; cases eq_of_heq hg; rfl
        · rcases h with ⟨rfl, hr⟩
          have hr' : (⟨n₁, _⟩ : Σ n, (skolemPrefix L _).BoundedFormula Empty (n + 1)) =
              ⟨n₂, _⟩ := eq_of_heq hr
          cases hr'; rfl⟩
  refine (Cardinal.mk_le_of_injective e.injective).trans ?_
  rw [mk_sum, lift_id'.{max u v, max u v}, lift_id'.{max u v, max u v}]
  refine add_le_of_le (le_max_left _ _)
    (le_trans (by rw [Language.card, mk_sum, mk_sigma_uLift_functions]; exact le_self_add)
      (le_max_right ℵ₀ L.card)) ?_
  rw [mk_sigma]
  refine (Cardinal.sum_le_sum _ _ fun k ↦ (card_boundedFormula_succ_le _).trans
    (max_le (le_max_left _ _) (card_skolemPrefix_le L k))).trans ?_
  rw [Cardinal.sum_const, mk_nat, lift_aleph0, lift_id'.{0, max u v}]
  exact mul_le_of_le (le_max_left _ _) (le_max_left _ _) le_rfl

section BuiltInSkolem

variable (L : Language.{u, v}) (M : Type w) [Nonempty M] [L.Structure M]

@[instance_reducible]
private noncomputable def skolemPrefixStructure : ∀ k : ℕ, (skolemPrefix L k).Structure M
  | 0 => ⟨fun {_} f x ↦ funMap (L := L) f.down x, fun {_} R x ↦ RelMap (L := L) R x⟩
  | k + 1 =>
    let _ := skolemPrefixStructure k
    ⟨fun {_} f x ↦ Sum.elim (fun g ↦ funMap (L := skolemPrefix L k) g x)
      (fun φ ↦ Classical.epsilon fun a : M ↦
        BoundedFormula.Realize (L := skolemPrefix L k) φ default (Fin.snoc x a)) f,
      fun {_} R x ↦ RelMap (L := L) R x⟩

/-- Built-in Skolem expansion of any nonempty `L`-structure `M` to `skolemLanguage L`. -/
@[instance_reducible]
noncomputable def skolemLanguageStructure : (skolemLanguage L).Structure M where
  funMap {_} f x := match f with
    | .base g => funMap (L := L) g.down x
    | .skolem k φ =>
      let _ := skolemPrefixStructure L M k
      Classical.epsilon fun a : M ↦
        BoundedFormula.Realize (L := skolemPrefix L k) φ default (Fin.snoc x a)
  RelMap {_} R x := RelMap (L := L) R x

/-- `skolemLanguageStructure L M` expands `M` along `skolemBaseHom L`. -/
theorem skolemBaseHom_isExpansionOn_skolemLanguageStructure :
    @LHom.IsExpansionOn L (skolemLanguage L) (skolemBaseHom L) M _ (skolemLanguageStructure L M) :=
  let _ := skolemLanguageStructure L M; ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem skolemPrefixHom_isExpansionOn_skolemLanguageStructure :
    ∀ k : ℕ, @LHom.IsExpansionOn (skolemPrefix L k) (skolemLanguage L) (skolemPrefixHom L k) M
        (skolemPrefixStructure L M k) (skolemLanguageStructure L M)
  | 0 => let _ := skolemPrefixStructure L M 0; let _ := skolemLanguageStructure L M
         ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | k + 1 => by
    have ih := skolemPrefixHom_isExpansionOn_skolemLanguageStructure k
    let _ := skolemPrefixStructure L M (k + 1); let _ := skolemLanguageStructure L M
    exact ⟨fun {_} f x ↦ by cases f with | inl g => exact ih.map_onFunction g x | inr _ => rfl,
      fun _ _ ↦ rfl⟩

/-- `skolemLanguageStructure L M` models `skolemAxioms L`. -/
theorem models_skolemAxioms_skolemLanguageStructure :
    @Theory.Model (skolemLanguage L) M (skolemLanguageStructure L M) (skolemAxioms L) := by
  let _ := skolemLanguageStructure L M
  rw [models_skolemAxioms_iff]; intro n φ x ⟨a, ha⟩
  let k := formulaStage φ; let ψ := pullbackBoundedFormula φ k le_rfl
  let _ := skolemPrefixStructure L M k
  have _ := skolemPrefixHom_isExpansionOn_skolemLanguageStructure L M k
  have hpull := skolemPrefixHom_pullbackBoundedFormula φ k le_rfl
  have hexψ : ∃ b : M, ψ.Realize default (Fin.snoc x b) :=
    ⟨a, by rwa [← LHom.realize_onBoundedFormula (skolemPrefixHom L k) ψ, hpull]⟩
  have hiff := LHom.realize_onBoundedFormula (M := M) (skolemPrefixHom L k) ψ
    (v := default) (xs := Fin.snoc x (funMap (skolemFunc L φ) x))
  rw [hpull] at hiff; exact hiff.mpr (Classical.epsilon_spec hexψ)

/-- If `M ⊨ T`, then `skolemLanguageStructure L M` models `skolemTheory L T`. -/
theorem models_skolemTheory_skolemLanguageStructure (T : L.Theory) [M ⊨ T] :
    @Theory.Model (skolemLanguage L) M (skolemLanguageStructure L M) (skolemTheory L T) := by
  let _ := skolemLanguageStructure L M
  have _ := skolemBaseHom_isExpansionOn_skolemLanguageStructure L M
  rw [skolemTheory_def, Theory.model_union_iff]
  exact ⟨(LHom.onTheory_model (skolemBaseHom L) T).mpr inferInstance,
    models_skolemAxioms_skolemLanguageStructure L M⟩

end BuiltInSkolem

section SkolemHull

variable (L : Language.{u, v}) (N : Type w) [(skolemLanguage L).Structure N]

/-- The canonical Skolem hull of `A : Set N` in a `skolemLanguage L`-structure `N`. -/
@[expose] def skolemHull (A : Set N) : (skolemLanguage L).Substructure N :=
  Substructure.closure (skolemLanguage L) A

/-- Definitional equality for `skolemHull`. -/
theorem skolemHull_def (A : Set N) :
    skolemHull L N A = Substructure.closure (skolemLanguage L) A := rfl

@[simp] theorem subset_skolemHull (A : Set N) : A ⊆ (skolemHull L N A : Set N) :=
  Substructure.subset_closure

variable {L N}

/-- Every `skolemLanguage L`-substructure of a model of `skolemAxioms L` is elementary. -/
theorem substructure_isElementary_of_models_skolemAxioms [N ⊨ skolemAxioms L]
    (S : (skolemLanguage L).Substructure N) : S.IsElementary :=
  S.isElementary_of_exists fun n φ x a ha ↦
    ⟨⟨funMap (skolemFunc L φ) (Subtype.val ∘ x),
      S.fun_mem (skolemFunc L φ) (Subtype.val ∘ x) fun i ↦ (x i).2⟩,
      (models_skolemAxioms_iff.mp (inferInstance : N ⊨ skolemAxioms L)) n φ (Subtype.val ∘ x)
        ⟨a, ha⟩⟩

/-- In a model of `skolemAxioms L` expanding `N`, the `L`-reduct of every `skolemLanguage L`-
substructure is `L`-elementary. -/
theorem substructureReduct_isElementary_of_models_skolemAxioms [L.Structure N]
    [(skolemBaseHom L).IsExpansionOn N] [N ⊨ skolemAxioms L]
    (S : (skolemLanguage L).Substructure N) :
    ((skolemBaseHom L).substructureReduct S).IsElementary :=
  ((skolemBaseHom L).substructureReduct S).isElementary_of_exists fun n φ x a ha ↦
    let φ' := (skolemBaseHom L).onBoundedFormula φ
    ⟨⟨funMap (skolemFunc L φ') (Subtype.val ∘ x),
      (LHom.mem_substructureReduct (φ := skolemBaseHom L)).mpr
        (S.fun_mem (skolemFunc L φ') (Subtype.val ∘ x) fun i ↦
          (LHom.mem_substructureReduct (φ := skolemBaseHom L) (S := S)).mp (x i).2)⟩,
      (LHom.realize_onBoundedFormula (skolemBaseHom L) φ).mp
        ((models_skolemAxioms_iff.mp (inferInstance : N ⊨ skolemAxioms L)) n φ' (Subtype.val ∘ x)
          ⟨a, (LHom.realize_onBoundedFormula (skolemBaseHom L) φ).mpr ha⟩)⟩

/-- **Skolem Hull Tarski–Vaught Theorem**: in any model `N` of `skolemAxioms L` expanding an
`L`-structure, `skolemHull L N A` is elementary in `skolemLanguage L`, its `L`-reduct is an
`L`-elementary substructure of `N` containing `A`, and its cardinality is at most
`max (#A) (max ℵ₀ L.card)` (up to universe lifts). -/
theorem skolemExpansion_elementaryHull_tarskiVaught [L.Structure N]
    [(skolemBaseHom L).IsExpansionOn N] [N ⊨ skolemAxioms L] (A : Set N) :
    (skolemHull L N A).IsElementary ∧
      ((skolemBaseHom L).substructureReduct (skolemHull L N A)).IsElementary ∧
      A ⊆ ((skolemBaseHom L).substructureReduct (skolemHull L N A) : Set N) ∧
      Cardinal.lift.{max u v, w} #(skolemHull L N A) ≤
        max (Cardinal.lift.{max u v, w} #A) (Cardinal.lift.{w, max u v} (max ℵ₀ L.card)) := by
  refine ⟨substructure_isElementary_of_models_skolemAxioms _,
    substructureReduct_isElementary_of_models_skolemAxioms _,
    by rw [LHom.coe_substructureReduct]; exact subset_skolemHull L N A, ?_⟩
  refine (Substructure.lift_card_closure_le (L := skolemLanguage L) (s := A)).trans ?_
  have hfun : #(Σ i, (skolemLanguage L).Functions i) ≤ max ℵ₀ L.card :=
    (by rw [Language.card, mk_sum, lift_id'.{v, max u v}]; exact le_self_add :
      _ ≤ (skolemLanguage L).card).trans (card_skolemLanguage_le L)
  have hinf : ℵ₀ ≤ Cardinal.lift.{w, max u v} (max ℵ₀ L.card) := by
    rw [lift_max, lift_aleph0]; exact le_max_left _ _
  exact max_le (hinf.trans (le_max_right _ _)) (add_le_of_le (hinf.trans (le_max_right _ _))
    (le_max_left _ _) ((Cardinal.lift_le.mpr hfun).trans (le_max_right _ _)))

/-- The `L`-elementary substructure determined by `skolemHull L N A`. -/
@[expose] def skolemHullElementarySubstructure (L : Language.{u, v}) (N : Type w)
    [L.Structure N] [(skolemLanguage L).Structure N] [(skolemBaseHom L).IsExpansionOn N]
    [N ⊨ skolemAxioms L] (A : Set N) : L.ElementarySubstructure N :=
  ⟨(skolemBaseHom L).substructureReduct (skolemHull L N A),
    substructureReduct_isElementary_of_models_skolemAxioms (skolemHull L N A)⟩

@[simp, grind =] theorem coe_skolemHullElementarySubstructure (L : Language.{u, v}) (N : Type w)
    [L.Structure N] [(skolemLanguage L).Structure N] [(skolemBaseHom L).IsExpansionOn N]
    [N ⊨ skolemAxioms L] (A : Set N) :
    ((skolemHullElementarySubstructure L N A : L.Substructure N) : Set N) =
      (skolemHull L N A : Set N) := LHom.coe_substructureReduct (skolemBaseHom L)

end SkolemHull

/-! ## Section 2: Order-Indiscernible Sequences via Finite Ramsey and Compactness -/

private theorem exists_finset_homog_of_list (L : Language.{u, v}) {M₀ : Type w} [L.Structure M₀]
    (b : ℕ → M₀) (α : Type u₁) :
    ∀ (m : ℕ) (l : List (Σ n : ℕ, L.Formula (Fin n × α))),
      ∃ e : Fin m → ℕ, StrictMono e ∧
        ∀ p ∈ l, ∀ (f g : Fin p.1 → Fin m), StrictMono f → StrictMono g →
          (p.2.Realize (fun q ↦ b (e (f q.1))) ↔ p.2.Realize (fun q ↦ b (e (g q.1))))
  | _, [] => ⟨fun i ↦ i, fun _ _ h ↦ h, by simp⟩
  | m, ⟨n, ψ⟩ :: l' => by
    classical
    obtain ⟨N, hRamsey⟩ := Finset.exists_isHypergraphRamsey n (fun _ : Bool ↦ m)
    obtain ⟨e', he', hhom'⟩ := exists_finset_homog_of_list L b α N l'
    let col : {s : Finset (Fin N) // s.card = n} → Bool :=
      fun s ↦ decide (ψ.Realize fun q ↦ b (e' (s.1.orderEmbOfFin s.2 q.1)))
    obtain ⟨c, A, hA, hmono⟩ := Finset.isHypergraphRamsey_iff.mp hRamsey col
    let emb : Fin m → Fin N := A.orderEmbOfFin hA
    have hemb : StrictMono emb := (A.orderEmbOfFin hA).strictMono
    refine ⟨e' ∘ emb, he'.comp hemb, fun p hp f g hf hg ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hval : ∀ (u : Fin n → Fin m), StrictMono u →
          decide (ψ.Realize fun q ↦ b (e' (emb (u q.1)))) = c := fun u hu ↦ by
        have hu' := hemb.comp hu; let s : Finset (Fin N) := Finset.univ.image (emb ∘ u)
        have hs : s.card = n := by
          rw [Finset.card_image_of_injective _ hu'.injective, Finset.card_fin]
        have hsub : s ⊆ A := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem A hA (u i)
        have huniq := Finset.orderEmbOfFin_unique hs
          (fun i ↦ Finset.mem_image_of_mem (emb ∘ u) (Finset.mem_univ i)) hu'
        simpa [col, ← huniq] using Finset.isUniformMono_iff.mp hmono s hs hsub
      simpa [decide_eq_decide] using (hval f hf).trans (hval g hg).symm
    · exact hhom' p hp' (emb ∘ f) (emb ∘ g) (hemb.comp hf) (hemb.comp hg)

private def indNeq (L : Language.{u, v}) (I : Type w') [LinearOrder I] (α : Type u₁) :
    L[[I × α]].Theory :=
  {φ | ∃ d : I × I × α, d.1 < d.2.1 ∧
    φ = ∼(Formula.equivSentence ((Term.var (d.1, d.2.2)).equal (Term.var (d.2.1, d.2.2))))}

private def indForm (L : Language.{u, v}) (I : Type w') [LinearOrder I] (α : Type u₁) :
    L[[I × α]].Theory :=
  {φ | ∃ d : (Σ n : ℕ, (Fin n → I) × (Fin n → I) × L.Formula (Fin n × α)),
    StrictMono d.2.1 ∧ StrictMono d.2.2.1 ∧ φ = Formula.equivSentence
      ((d.2.2.2.relabel fun p ↦ (d.2.1 p.1, p.2)).iff (d.2.2.2.relabel fun p ↦ (d.2.2.1 p.1, p.2)))}

private def indTheory (L : Language.{u, v}) (T : L.Theory) (I : Type w') [LinearOrder I]
    (α : Type u₁) : L[[I × α]].Theory :=
  (L.lhomWithConstants (I × α)).onTheory T ∪ indNeq L I α ∪ indForm L I α

private theorem isSatisfiable_indTheory (L : Language.{u, v}) (T : L.Theory) {M₀ : Type w}
    [L.Structure M₀] [Infinite M₀] [M₀ ⊨ T] (I : Type w') [LinearOrder I] (α : Type u₁) :
    (indTheory L T I α).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Γ₀ hΓ₀
  let idxOf : L[[I × α]].Sentence → Finset I := fun φ ↦
    if h1 : φ ∈ indNeq L I α then {h1.choose.1, h1.choose.2.1}
    else if h2 : φ ∈ indForm L I α then
      Finset.univ.image h2.choose.2.1 ∪ Finset.univ.image h2.choose.2.2.1 else ∅
  let formsOf : L[[I × α]].Sentence → List (Σ n : ℕ, L.Formula (Fin n × α)) := fun φ ↦
    if _ : φ ∈ indNeq L I α then []
    else if h2 : φ ∈ indForm L I α then [⟨h2.choose.1, h2.choose.2.2.2⟩] else []
  let S : Finset I := Γ₀.biUnion idxOf
  let l : List (Σ n : ℕ, L.Formula (Fin n × α)) := Γ₀.toList.flatMap formsOf
  let b : ℕ ↪ M₀ := Infinite.natEmbedding M₀
  obtain ⟨e, he, hhom⟩ := exists_finset_homog_of_list L b α S.card l
  let ordS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let interp : I × α → M₀ := fun p ↦ if h : p.1 ∈ S then b (e (ordS.symm ⟨p.1, h⟩)) else b 0
  let _ : (constantsOn (I × α)).Structure M₀ := constantsOn.structure interp
  let _ : L[[I × α]].Structure M₀ := Language.withConstantsStructure L (I × α)
  have hcon : ∀ p : I × α, (L.con p : M₀) = interp p := fun _ ↦ rfl
  have _ : M₀ ⊨ (Γ₀ : L[[I × α]].Theory) := by
    rw [Theory.model_iff]; intro φ hφ
    have hmem := hΓ₀ hφ; have hmemΓ₀ : φ ∈ Γ₀ := Finset.mem_coe.mp hφ
    by_cases h1 : φ ∈ indNeq L I α
    · have hd := h1.choose_spec
      have hiS : h1.choose.1 ∈ S := Finset.mem_biUnion.mpr ⟨φ, hmemΓ₀, by simp [idxOf, h1]⟩
      have hjS : h1.choose.2.1 ∈ S := Finset.mem_biUnion.mpr ⟨φ, hmemΓ₀, by simp [idxOf, h1]⟩
      rw [hd.2, Sentence.realize_not, Formula.realize_equivSentence, Formula.realize_equal,
        Term.realize_var, Term.realize_var, hcon, hcon]
      simp only [interp, hiS, hjS, ↓reduceDIte]
      exact fun h ↦
        hd.1.ne (congrArg Subtype.val (ordS.symm.injective (he.injective (b.injective h))))
    · by_cases h2 : φ ∈ indForm L I α
      · let d := h2.choose; have hd := h2.choose_spec
        have hS_of : ∀ (u : Fin d.1 → I), (∀ k, u k ∈ idxOf φ) → ∀ k, u k ∈ S :=
          fun _ hu k ↦ Finset.mem_biUnion.mpr ⟨φ, hmemΓ₀, hu k⟩
        have hfS : ∀ k, d.2.1 k ∈ S := hS_of d.2.1 fun k ↦ by simp [idxOf, h1, h2, d]
        have hgS : ∀ k, d.2.2.1 k ∈ S := hS_of d.2.2.1 fun k ↦ by simp [idxOf, h1, h2, d]
        have hmeml : ⟨d.1, d.2.2.2⟩ ∈ l := List.mem_flatMap.mpr ⟨φ, Finset.mem_toList.mpr hmemΓ₀,
          by simp only [formsOf, h1, h2, ↓reduceDIte, List.mem_singleton]; rfl⟩
        have hiff := hhom ⟨d.1, d.2.2.2⟩ hmeml
          (fun k ↦ ordS.symm ⟨d.2.1 k, hfS k⟩) (fun k ↦ ordS.symm ⟨d.2.2.1 k, hgS k⟩)
          (fun _ _ ha ↦ ordS.symm.strictMono (hd.1 ha))
          (fun _ _ ha ↦ ordS.symm.strictMono (hd.2.1 ha))
        rw [hd.2.2, Formula.realize_equivSentence, Formula.Realize, BoundedFormula.realize_iff]
        change (d.2.2.2.relabel _).Realize _ ↔ (d.2.2.2.relabel _).Realize _
        rw [Formula.realize_relabel, Formula.realize_relabel]
        have hval : ∀ (u : Fin d.1 → I) (hu : ∀ k, u k ∈ S),
            ((fun p ↦ (L.con p : M₀)) ∘ fun p : Fin d.1 × α ↦ (u p.1, p.2)) =
              fun q ↦ b (e (ordS.symm ⟨u q.1, hu q.1⟩)) := fun u hu ↦ by
          ext ⟨k, _⟩; simp [hcon, interp, hu k]
        rw [hval d.2.1 hfS, hval d.2.2.1 hgS]; exact hiff
      · exact ((LHom.onTheory_model (L.lhomWithConstants (I × α)) T).mpr
          inferInstance).realize_of_mem φ
          (hmem.elim (fun h ↦ h.elim id (absurd · h1)) (absurd · h2))
  exact Theory.Model.isSatisfiable M₀

/-- **Ramsey–Compactness Existence of Order-Indiscernibles**: for any theory `T` admitting an
infinite model `M₀`, any linear order `(I, <)`, and any nonempty `α`, there exists `N ⊨ T` with
an `I`-indexed sequence `a : I → α → N` that is order-indiscernible over `∅`, injective, and
pairwise coordinatewise distinct. -/
theorem ramseyCompactness_orderIndiscernibles_exists (L : Language.{u, v}) (T : L.Theory)
    {M₀ : Type w} [L.Structure M₀] [Infinite M₀] [M₀ ⊨ T]
    (I : Type w') [LinearOrder I] (α : Type u₁) [Nonempty α] :
    ∃ (N : Type (max u v w' u₁)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (a : I → α → N),
      L.IsIndiscernibleSeq (∅ : Set N) a ∧ Function.Injective a ∧
        ∀ i j : I, i ≠ j → ∀ x : α, a i x ≠ a j x := by
  obtain ⟨M⟩ := isSatisfiable_indTheory L T (M₀ := M₀) I α
  let N : Type (max u v w' u₁) := M
  let _ : L[[I × α]].Structure N := M.struc; let _ : Nonempty N := M.nonempty'
  have hmod : N ⊨ indTheory L T I α := M.is_model
  let _ : L.Structure N := (L.lhomWithConstants (I × α)).reduct N
  have _ := LHom.isExpansionOn_reduct (L.lhomWithConstants (I × α)) N
  have hT : N ⊨ T := (LHom.onTheory_model (M := N) (L.lhomWithConstants (I × α)) T).mp
    (hmod.mono (Set.subset_union_left.trans Set.subset_union_left))
  let a : I → α → N := fun i x ↦ (L.con (i, x) : N)
  have hneq : ∀ i j : I, i ≠ j → ∀ x : α, a i x ≠ a j x := fun i j hij x ↦ by
    have hlt : ∀ u v : I, u < v → a u x ≠ a v x := fun u v huv ↦ by
      have hreal := hmod.realize_of_mem _ (Or.inl (Or.inr ⟨⟨u, v, x⟩, huv, rfl⟩))
      rwa [Sentence.realize_not, Formula.realize_equivSentence, Formula.realize_equal,
        Term.realize_var, Term.realize_var] at hreal
    exact (lt_or_gt_of_ne hij).elim (hlt i j) fun h ↦ (hlt j i h).symm
  have hinj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    exact (inferInstance : Nonempty α).elim fun x₀ ↦ hneq i j hne x₀ (congrFun hij x₀)
  have hind : L.IsIndiscernibleSeq (∅ : Set N) a := by
    rw [isIndiscernibleSeq_iff]; intro n f g hf hg ψ
    let e0 := LEquiv.addEmptyConstants L (∅ : Set N)
    let ψ₀ : L.Formula (Fin n × α) := e0.symm.onFormula ψ
    have hreal := hmod.realize_of_mem _ (Or.inr ⟨⟨n, f, g, ψ₀⟩, hf, hg, rfl⟩)
    rw [Formula.realize_equivSentence, Formula.Realize, BoundedFormula.realize_iff] at hreal
    change (ψ₀.relabel _).Realize _ ↔ (ψ₀.relabel _).Realize _ at hreal
    rw [Formula.realize_relabel, Formula.realize_relabel] at hreal
    have htr : ∀ w : Fin n × α → N, ψ.Realize w ↔ ψ₀.Realize w := fun w ↦ by
      simpa [ψ₀] using (LHom.realize_onFormula (M := N) e0.symm.toLHom ψ (v := w)).symm
    rw [htr, htr]; exact hreal
  exact ⟨N, inferInstance, inferInstance, hT, a, hind, hinj, hneq⟩

/-- Variant taking an existential infinite `ModelType` witness. -/
theorem ramseyCompactness_orderIndiscernibles_of_exists_infinite_model (L : Language.{u, v})
    (T : L.Theory) (hInf : ∃ M₀ : Theory.ModelType.{u, v, w} T, Infinite M₀)
    (I : Type w') [LinearOrder I] (α : Type u₁) [Nonempty α] :
    ∃ (N : Type (max u v w' u₁)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (a : I → α → N),
      L.IsIndiscernibleSeq (∅ : Set N) a ∧ Function.Injective a ∧
        ∀ i j : I, i ≠ j → ∀ x : α, a i x ≠ a j x := by
  rcases hInf with ⟨M₀, _⟩; let _ := M₀.struc; have _ := M₀.is_model
  exact ramseyCompactness_orderIndiscernibles_exists L T (M₀ := M₀) I α

/-- Specialized `Unit`-tuple version of `ramseyCompactness_orderIndiscernibles_exists`. -/
theorem ramseyCompactness_orderIndiscernibles_unit (L : Language.{u, v}) (T : L.Theory)
    {M₀ : Type w} [L.Structure M₀] [Infinite M₀] [M₀ ⊨ T] (I : Type w') [LinearOrder I] :
    ∃ (N : Type (max u v w')) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (c : I → N),
      L.IsIndiscernibleSeq (∅ : Set N) (fun i (_ : Unit) ↦ c i) ∧ Function.Injective c := by
  obtain ⟨N, hS, hne, hT, a, hind, _, hneq⟩ :=
    ramseyCompactness_orderIndiscernibles_exists L T (M₀ := M₀) I PUnit.{1}
  exact ⟨N, hS, hne, hT, fun i ↦ a i PUnit.unit, hind,
    fun i j hij ↦ by by_contra h; exact hneq i j h PUnit.unit hij⟩

/-- **Elementary-Extension Indiscernibles**: over any infinite `L`-structure `M₀`, there exist
`e : M₀ ↪ₑ[L] N` and an injective `I`-indexed sequence `a : I → α → N` order-indiscernible over
`Set.range e`. -/
theorem ramseyCompactness_orderIndiscernibles_elementaryExtension (L : Language.{u, v})
    (M₀ : Type w) [L.Structure M₀] [Infinite M₀]
    (I : Type w') [LinearOrder I] (α : Type u₁) [Nonempty α] :
    ∃ (N : Type (max u v w w' u₁)) (_ : L.Structure N) (_ : Nonempty N) (e : M₀ ↪ₑ[L] N)
      (a : I → α → N),
      L.IsIndiscernibleSeq (Set.range e) a ∧ Function.Injective a ∧
        ∀ i j : I, i ≠ j → ∀ x : α, a i x ≠ a j x := by
  obtain ⟨N, hS, hne, hDiag, a, hind, hinj, hneq⟩ :=
    ramseyCompactness_orderIndiscernibles_exists (L[[M₀]]) (L.elementaryDiagram M₀) (M₀ := M₀) I α
  let _ : L[[M₀]].Structure N := hS; let _ : Nonempty N := hne
  have _ : N ⊨ L.elementaryDiagram M₀ := hDiag
  let _ : L.Structure N := (L.lhomWithConstants M₀).reduct N
  have _ := LHom.isExpansionOn_reduct (L.lhomWithConstants M₀) N
  let e : M₀ ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M₀ N
  have hindRange : L.IsIndiscernibleSeq (Set.range e) a := by
    rw [isIndiscernibleSeq_iff]; intro n f g hf hg ψ; classical
    let pick : Set.range e → M₀ := fun y ↦ y.2.choose
    have _ : @LHom.IsExpansionOn L[[Set.range e]] L[[M₀]] (L.lhomWithConstantsMap pick) N _ _ :=
      ⟨fun {m} fn xs ↦ by
        cases fn with
        | inl _ => rfl
        | inr c₀ => cases m with
          | zero => rw [Subsingleton.elim xs default]; exact c₀.2.choose_spec
          | succ _ => exact PEmpty.elim c₀,
       fun {_} R _ ↦ by cases R with | inl _ => rfl | inr R₀ => exact Empty.elim R₀⟩
    let ψ₁ := (L.lhomWithConstantsMap pick).onFormula ψ
    let ψ₂ := (LEquiv.addEmptyConstants (L[[M₀]]) (∅ : Set N)).onFormula ψ₁
    have htr : ∀ w : Fin n × α → N, ψ.Realize w ↔ ψ₂.Realize w := fun w ↦
      ((LHom.realize_onFormula (M := N)
        (LEquiv.addEmptyConstants (L[[M₀]]) (∅ : Set N)).toLHom ψ₁ (v := w)).trans
        (LHom.realize_onFormula (M := N) (L.lhomWithConstantsMap pick) ψ (v := w))).symm
    rw [htr, htr]; exact (isIndiscernibleSeq_iff.mp hind) n f g hf hg ψ₂
  exact ⟨N, inferInstance, inferInstance, e, a, hindRange, hinj, hneq⟩

/-! ## Section 3: Ehrenfeucht–Mostowski Models, Automorphism Lifting, and Bounded Types -/

section EMDefs

variable (L : Language.{u, v}) {M : Type w} [(skolemLanguage L).Structure M] {I : Type w'}

/-- The Ehrenfeucht–Mostowski hull `EM(I)` generated by `c : I → M`. -/
@[expose] def ehrenfeuchtMostowskiHull (c : I → M) : (skolemLanguage L).Substructure M :=
  skolemHull L M (Set.range c)

/-- Definitional equality for `ehrenfeuchtMostowskiHull`. -/
theorem ehrenfeuchtMostowskiHull_def (c : I → M) :
    ehrenfeuchtMostowskiHull L c = skolemHull L M (Set.range c) := rfl

/-- The `i`-th canonical generator `c i` as an element of `ehrenfeuchtMostowskiHull L c`. -/
@[expose] def emGen (c : I → M) (i : I) : ehrenfeuchtMostowskiHull L c :=
  ⟨c i, subset_skolemHull L M (Set.range c) ⟨i, rfl⟩⟩

@[simp, grind =] theorem coe_emGen (c : I → M) (i : I) : (emGen L c i : M) = c i := rfl

variable [L.Structure M] [(skolemBaseHom L).IsExpansionOn M]

/-- The `L`-reduct of `ehrenfeuchtMostowskiHull L c`. -/
@[expose] def emReduct (c : I → M) : L.Substructure M :=
  (skolemBaseHom L).substructureReduct (ehrenfeuchtMostowskiHull L c)

/-- The `L`-elementary substructure `EM(I)` of `M` generated by `c : I → M`. -/
@[expose] def emElementarySubstructure [M ⊨ skolemAxioms L] (c : I → M) :
    L.ElementarySubstructure M := skolemHullElementarySubstructure L M (Set.range c)

/-- Nonemptiness of `emReduct L c` whenever `M` is nonempty and models `skolemAxioms L`. -/
theorem emReduct_nonempty [M ⊨ skolemAxioms L] [Nonempty M] (c : I → M) :
    Nonempty (emReduct L c) := by
  obtain ⟨x⟩ := (emElementarySubstructure L c).instNonempty; exact ⟨⟨x.1, x.2⟩⟩

/-- The subhull `EM(B) ⊆ EM(I)` generated by `B : Set I`, viewed as a subset of `emReduct L c`. -/
def emSubhull (c : I → M) (B : Set I) : Set (emReduct L c) :=
  {x | (x : M) ∈ skolemHull L M (c '' B)}

/-- Definitional equality for `emSubhull`. -/
theorem emSubhull_def (c : I → M) (B : Set I) :
    emSubhull L c B = {x : emReduct L c | (x : M) ∈ skolemHull L M (c '' B)} := by rfl

@[simp, grind =] theorem mem_emSubhull_iff (c : I → M) (B : Set I) (x : emReduct L c) :
    x ∈ emSubhull L c B ↔ (x : M) ∈ skolemHull L M (c '' B) := by rfl

end EMDefs

/-- **Existence of Ehrenfeucht–Mostowski Models `EM(I)`**: for any theory `T` with an infinite
model and any linear order `(I, <)`, there exist a Skolemized model `M ⊨ skolemTheory L T` and
an injective `(skolemLanguage L)`-indiscernible sequence `c : I → M` whose hull
`emElementarySubstructure L c` models `T` and has cardinality at most
`max (#I) (max ℵ₀ L.card)`. -/
theorem exists_ehrenfeuchtMostowskiModel (L : Language.{u, v}) (T : L.Theory) {M₀ : Type w}
    [L.Structure M₀] [Infinite M₀] [M₀ ⊨ T] (I : Type w') [LinearOrder I] :
    ∃ (M : Type (max u v w')) (_ : L.Structure M) (_ : (skolemLanguage L).Structure M)
      (_ : (skolemBaseHom L).IsExpansionOn M) (_ : Nonempty M) (_ : M ⊨ skolemTheory L T)
      (_ : M ⊨ skolemAxioms L) (c : I → M),
      (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i) ∧
        Function.Injective c ∧ ((emElementarySubstructure L c : L.ElementarySubstructure M) ⊨ T) ∧
        #(ehrenfeuchtMostowskiHull L c) ≤
          max (Cardinal.lift.{max u v, w'} #I) (Cardinal.lift.{w', max u v} (max ℵ₀ L.card)) := by
  let _ := skolemLanguageStructure L M₀
  have _ := models_skolemTheory_skolemLanguageStructure L M₀ T
  obtain ⟨M, hSk, hne, hSkT, c, hc, hinj⟩ :=
    ramseyCompactness_orderIndiscernibles_unit (skolemLanguage L) (skolemTheory L T) (M₀ := M₀) I
  let _ : (skolemLanguage L).Structure M := hSk; let _ : Nonempty M := hne
  have _ : M ⊨ skolemTheory L T := hSkT
  have hAx : M ⊨ skolemAxioms L := hSkT.mono Set.subset_union_right
  let _ : L.Structure M := (skolemBaseHom L).reduct M
  have _ := LHom.isExpansionOn_reduct (skolemBaseHom L) M
  have hEMT : (emElementarySubstructure L c : L.ElementarySubstructure M) ⊨ T :=
    (ElementarySubstructure.theory_model_iff _ T).mpr
      ((LHom.onTheory_model (M := M) (skolemBaseHom L) T).mp (hSkT.mono Set.subset_union_left))
  have hcard := (skolemExpansion_elementaryHull_tarskiVaught (L := L) (N := M) (Set.range c)).2.2.2
  rw [lift_id'.{max u v, max u v w'}, lift_id'.{max u v, max u v w'}] at hcard
  have hrange : #(Set.range c) ≤ Cardinal.lift.{max u v, w'} #I := by
    have h1 := Cardinal.mk_range_le_lift (f := c); rw [Cardinal.lift_id'.{w', max u v w'}] at h1
    rwa [← Cardinal.lift_id'.{w', max u v w'} (Cardinal.lift.{max u v, w'} #I), Cardinal.lift_lift]
  have hlift : Cardinal.lift.{max u v w', max u v} (max ℵ₀ L.card) =
      Cardinal.lift.{w', max u v} (max ℵ₀ L.card) := by
    rw [← Cardinal.lift_id'.{max u v, max u v w'} (Cardinal.lift.{w', max u v} _)]; simp
  exact ⟨M, inferInstance, hSk, inferInstance, hne, hSkT, hAx, c, hc, hinj, hEMT,
    hcard.trans (max_le (hrange.trans (le_max_left _ _)) (by rw [hlift]; exact le_max_right _ _))⟩

private theorem realize_formula_of_indiscernible_unit {L' : Language.{u, v}} {M : Type w}
    [L'.Structure M] {I : Type w'} [LinearOrder I] {c : I → M}
    (hc : L'.IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))
    {n : ℕ} {f g : Fin n → I} (hf : StrictMono f) (hg : StrictMono g) (ψ : L'.Formula (Fin n)) :
    ψ.Realize (c ∘ f) ↔ ψ.Realize (c ∘ g) := by
  let ψ' : L'[[(∅ : Set M)]].Formula (Fin n × Unit) :=
    (LEquiv.addEmptyConstants L' (∅ : Set M)).toLHom.onFormula (ψ.relabel fun i ↦ (i, ()))
  have htr : ∀ u : Fin n → I, ψ'.Realize (fun p ↦ c (u p.1)) ↔ ψ.Realize (c ∘ u) := fun u ↦ by
    simp only [ψ', LHom.realize_onFormula, Formula.realize_relabel]; rfl
  rw [← htr f, ← htr g]; exact (isIndiscernibleSeq_iff.mp hc) n f g hf hg ψ'

section AutLiftHelpers

variable {L : Language.{u, v}} {M : Type w} [(skolemLanguage L).Structure M]
  {I : Type w'} [LinearOrder I]

private theorem merge_term_family (c : I → M) {m : ℕ} {xs : Fin m → M}
    (hxs : ∀ r : Fin m, ∃ (n : ℕ) (t : (skolemLanguage L).Term (Fin n)) (f : Fin n → I),
      StrictMono f ∧ t.realize (c ∘ f) = xs r) :
    ∃ (n : ℕ) (f : Fin n → I) (ts : Fin m → (skolemLanguage L).Term (Fin n)),
      StrictMono f ∧ ∀ r : Fin m, (ts r).realize (c ∘ f) = xs r := by
  classical
  let n_r : Fin m → ℕ := fun r ↦ (hxs r).choose
  let t_r : ∀ r, (skolemLanguage L).Term (Fin (n_r r)) := fun r ↦ (hxs r).choose_spec.choose
  let f_r : ∀ r, Fin (n_r r) → I := fun r ↦ (hxs r).choose_spec.choose_spec.choose
  let J : Finset I := Finset.univ.biUnion fun r : Fin m ↦ Finset.univ.image (f_r r)
  let ordJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let f : Fin J.card → I := fun j ↦ (ordJ j).1
  let ι : ∀ r : Fin m, Fin (n_r r) → Fin J.card := fun r j ↦
    ordJ.symm ⟨f_r r j, Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem (f_r r) (Finset.mem_univ j)⟩⟩
  refine ⟨J.card, f, fun r ↦ (t_r r).relabel (ι r), fun _ _ hab ↦ ordJ.strictMono hab, fun r ↦ ?_⟩
  rw [Term.realize_relabel, (show (c ∘ f) ∘ ι r = c ∘ f_r r by ext j; simp [f, ι])]
  exact (hxs r).choose_spec.choose_spec.choose_spec.2

private theorem mem_skolemHull_range_iff_exists_term (c : I → M) (x : M) :
    x ∈ skolemHull L M (Set.range c) ↔
      ∃ (n : ℕ) (t : (skolemLanguage L).Term (Fin n)) (f : Fin n → I),
        StrictMono f ∧ t.realize (c ∘ f) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let S : (skolemLanguage L).Substructure M :=
      { carrier := {y : M | ∃ (n : ℕ) (t : (skolemLanguage L).Term (Fin n)) (f : Fin n → I),
          StrictMono f ∧ t.realize (c ∘ f) = y}
        fun_mem := fun {_} g _ hxs ↦ by
          obtain ⟨n, f, ts, hf, hts⟩ := merge_term_family c hxs
          exact ⟨n, Term.func g ts, f, hf, by simp [Term.realize_func, hts]⟩ }
    exact (Substructure.closure_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨1, Term.var 0, fun _ ↦ i, fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne, rfl⟩) :
        skolemHull L M (Set.range c) ≤ S) hx
  · rintro ⟨_, t, f, -, rfl⟩
    induction t with
    | var i => exact subset_skolemHull L M (Set.range c) ⟨f i, rfl⟩
    | func g _ ih => exact (skolemHull L M (Set.range c)).fun_mem g _ ih

private theorem exists_common_term_tuple (c : I → M) {k : ℕ} (xs : Fin k → M)
    (hxs : ∀ r : Fin k, xs r ∈ skolemHull L M (Set.range c)) :
    ∃ (n : ℕ) (f : Fin n → I) (ts : Fin k → (skolemLanguage L).Term (Fin n)),
      StrictMono f ∧ ∀ r : Fin k, (ts r).realize (c ∘ f) = xs r :=
  merge_term_family c fun r ↦ (mem_skolemHull_range_iff_exists_term c (xs r)).mp (hxs r)

private theorem realize_eq_of_indiscernible_orderIso {c : I → M}
    (hc : (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))
    (π : I ≃o I) {n₁ n₂ : ℕ} {f₁ : Fin n₁ → I} {f₂ : Fin n₂ → I}
    (t₁ : (skolemLanguage L).Term (Fin n₁)) (t₂ : (skolemLanguage L).Term (Fin n₂)) :
    t₁.realize (c ∘ f₁) = t₂.realize (c ∘ f₂) ↔
      t₁.realize (c ∘ π ∘ f₁) = t₂.realize (c ∘ π ∘ f₂) := by
  classical
  let J : Finset I := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  let ordJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let f : Fin J.card → I := fun j ↦ (ordJ j).1
  have hf : StrictMono f := fun _ _ hab ↦ ordJ.strictMono hab
  let ι₁ : Fin n₁ → Fin J.card := fun j ↦
    ordJ.symm ⟨f₁ j, Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ j))⟩
  let ι₂ : Fin n₂ → Fin J.card := fun j ↦
    ordJ.symm ⟨f₂ j, Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ j))⟩
  have hrel : ∀ {m} (t : (skolemLanguage L).Term (Fin m)) (g : Fin m → I) (ι : Fin m → Fin J.card)
      (_ : ∀ j, f (ι j) = g j) (ψ : I → M), (t.relabel ι).realize (ψ ∘ f) = t.realize (ψ ∘ g) :=
    fun _ _ _ hι _ ↦ by rw [Term.realize_relabel]; congr 1; ext j; simp [hι j]
  have hiff := realize_formula_of_indiscernible_unit hc hf (π.strictMono.comp hf)
    ((t₁.relabel ι₁).equal (t₂.relabel ι₂))
  rw [Formula.realize_equal, Formula.realize_equal,
    hrel t₁ f₁ ι₁ (fun j ↦ by simp [f, ι₁]) c, hrel t₂ f₂ ι₂ (fun j ↦ by simp [f, ι₂]) c,
    ← Function.comp_assoc c π f,
    hrel t₁ f₁ ι₁ (fun j ↦ by simp [f, ι₁]) (c ∘ π),
    hrel t₂ f₂ ι₂ (fun j ↦ by simp [f, ι₂]) (c ∘ π)] at hiff
  exact hiff

private noncomputable def emSkolemAutFun (c : I → M) (π : I ≃o I)
    (x : ehrenfeuchtMostowskiHull L c) : ehrenfeuchtMostowskiHull L c :=
  let h := (mem_skolemHull_range_iff_exists_term c x.1).mp x.2
  ⟨h.choose_spec.choose.realize (c ∘ π ∘ h.choose_spec.choose_spec.choose),
    (mem_skolemHull_range_iff_exists_term c _).mpr
      ⟨h.choose, h.choose_spec.choose, π ∘ h.choose_spec.choose_spec.choose,
        π.strictMono.comp h.choose_spec.choose_spec.choose_spec.1, rfl⟩⟩

private theorem emSkolemAutFun_realize {c : I → M}
    (hc : (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))
    (π : I ≃o I) {n : ℕ} (t : (skolemLanguage L).Term (Fin n)) (f : Fin n → I)
    (x : ehrenfeuchtMostowskiHull L c) (hx : t.realize (c ∘ f) = x.1) :
    (emSkolemAutFun c π x : M) = t.realize (c ∘ π ∘ f) :=
  let h := (mem_skolemHull_range_iff_exists_term c x.1).mp x.2
  (realize_eq_of_indiscernible_orderIso hc π _ t).mp (h.choose_spec.choose_spec.choose_spec.2.trans
    hx.symm)

private theorem emSkolemAutFun_comp_inv {c : I → M}
    (hc : (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))
    (π₁ π₂ : I ≃o I) (hinv : ∀ i, π₁ (π₂ i) = i) (x : ehrenfeuchtMostowskiHull L c) :
    emSkolemAutFun c π₁ (emSkolemAutFun c π₂ x) = x := by
  obtain ⟨_, t, f, -, hx⟩ := (mem_skolemHull_range_iff_exists_term c x.1).mp x.2
  refine Subtype.ext ((emSkolemAutFun_realize hc π₁ t (π₂ ∘ f) _
    (emSkolemAutFun_realize hc π₂ t f x hx).symm).trans ?_)
  rw [show c ∘ π₁ ∘ π₂ ∘ f = c ∘ f by ext j; simp [hinv], hx]

end AutLiftHelpers

section AutLift

variable (L : Language.{u, v}) {M : Type w} [(skolemLanguage L).Structure M]
  {I : Type w'} [LinearOrder I] (c : I → M)
  (hc : (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))

/-- Canonical lift of `π : I ≃o I` to a `(skolemLanguage L)`-automorphism of `EM(I)`. -/
noncomputable def emSkolemAutLift (π : I ≃o I) :
    ehrenfeuchtMostowskiHull L c ≃[skolemLanguage L] ehrenfeuchtMostowskiHull L c where
  toFun := emSkolemAutFun c π
  invFun := emSkolemAutFun c π.symm
  left_inv := emSkolemAutFun_comp_inv hc π.symm π π.symm_apply_apply
  right_inv := emSkolemAutFun_comp_inv hc π π.symm π.apply_symm_apply
  map_fun' {_} g xs := by
    obtain ⟨_, f, ts, -, hts⟩ := exists_common_term_tuple c (fun r ↦ (xs r : M)) fun r ↦ (xs r).2
    apply Subtype.ext
    have hfx : (Term.func g ts).realize (c ∘ f) =
        ((funMap g xs : ehrenfeuchtMostowskiHull L c) : M) := by
      simp only [Term.realize_func]; exact congrArg (funMap g) (funext hts)
    rw [emSkolemAutFun_realize hc π (Term.func g ts) f (funMap g xs) hfx, Term.realize_func]
    exact congrArg (funMap g) (funext fun r ↦
      (emSkolemAutFun_realize hc π (ts r) f (xs r) (hts r)).symm)
  map_rel' {_} R xs := by
    obtain ⟨_, f, ts, hf, hts⟩ := exists_common_term_tuple c (fun r ↦ (xs r : M)) fun r ↦ (xs r).2
    let ψ : (skolemLanguage L).Formula (Fin _) :=
      BoundedFormula.rel R fun r ↦ (ts r).relabel Sum.inl
    have hiff := realize_formula_of_indiscernible_unit hc hf (π.strictMono.comp hf) ψ
    have hlhs : ψ.Realize (c ∘ f) ↔ RelMap R xs :=
      iff_of_eq (congrArg (RelMap R) (funext fun r ↦ by simpa [Term.realize_relabel] using hts r))
    have hrhs : ψ.Realize (c ∘ π ∘ f) ↔ RelMap R (emSkolemAutFun c π ∘ xs) :=
      iff_of_eq (congrArg (RelMap R) (funext fun r ↦ by
        simpa [Term.realize_relabel] using
          (emSkolemAutFun_realize hc π (ts r) f (xs r) (hts r)).symm))
    exact hrhs.symm.trans (hiff.symm.trans hlhs)

@[simp, grind =] theorem emSkolemAutLift_emGen (π : I ≃o I) (i : I) :
    emSkolemAutLift L c hc π (emGen L c i) = emGen L c (π i) :=
  Subtype.ext (emSkolemAutFun_realize hc π (Term.var (0 : Fin 1)) (fun _ ↦ i) (emGen L c i) rfl)

/-- Uniqueness of the `(skolemLanguage L)`-automorphism lifting `π : I ≃o I` on `EM(I)`. -/
theorem emSkolemAutLift_unique (π : I ≃o I)
    (σ : ehrenfeuchtMostowskiHull L c ≃[skolemLanguage L] ehrenfeuchtMostowskiHull L c)
    (hσ : ∀ i : I, σ (emGen L c i) = emGen L c (π i)) : σ = emSkolemAutLift L c hc π := by
  apply DFunLike.ext; intro x
  obtain ⟨_, t, f, -, hx⟩ := (mem_skolemHull_range_iff_exists_term c x.1).mp x.2
  have hsub : x = t.realize (emGen L c ∘ f) :=
    Subtype.ext (by rw [← hx, ← realize_term_substructure (S := ehrenfeuchtMostowskiHull L c)]; rfl)
  rw [hsub, ← HomClass.realize_term σ, ← HomClass.realize_term (emSkolemAutLift L c hc π)]
  congr 1; funext j; simp [hσ (f j)]

@[simp, grind =] theorem emSkolemAutLift_refl :
    emSkolemAutLift L c hc (OrderIso.refl I) = Language.Equiv.refl (skolemLanguage L) _ :=
  (emSkolemAutLift_unique L c hc (OrderIso.refl I) (Language.Equiv.refl _ _) fun _ ↦ rfl).symm

@[simp, grind =] theorem emSkolemAutLift_trans (π₁ π₂ : I ≃o I) :
    emSkolemAutLift L c hc (π₁.trans π₂) =
      (emSkolemAutLift L c hc π₂).comp (emSkolemAutLift L c hc π₁) :=
  (emSkolemAutLift_unique L c hc (π₁.trans π₂)
    ((emSkolemAutLift L c hc π₂).comp (emSkolemAutLift L c hc π₁)) fun i ↦ by
      simp [Language.Equiv.comp_apply, OrderIso.trans_apply]).symm

@[simp, grind =] theorem emSkolemAutLift_symm (π : I ≃o I) :
    emSkolemAutLift L c hc π.symm = (emSkolemAutLift L c hc π).symm :=
  (emSkolemAutLift_unique L c hc π.symm (emSkolemAutLift L c hc π).symm fun i ↦
    (emSkolemAutLift L c hc π).injective (by simp)).symm

variable [L.Structure M] [(skolemBaseHom L).IsExpansionOn M]

/-- The `L`-automorphism of `emReduct L c` induced by lifting `π : I ≃o I`. -/
noncomputable def emAutLift (π : I ≃o I) : emReduct L c ≃[L] emReduct L c where
  toEquiv := (emSkolemAutLift L c hc π).toEquiv
  map_fun' {_} f xs := Subtype.ext (by
    let xs' : Fin _ → ehrenfeuchtMostowskiHull L c := xs
    let y : emReduct L c := funMap (L := L) f xs; let y' : ehrenfeuchtMostowskiHull L c := y
    have harg : y' = funMap (L := skolemLanguage L) ((skolemBaseHom L).onFunction f) xs' :=
      Subtype.ext (LHom.map_onFunction (skolemBaseHom L) f (Subtype.val ∘ xs)).symm
    have hsk := congrArg Subtype.val
      ((emSkolemAutLift L c hc π).map_fun ((skolemBaseHom L).onFunction f) xs')
    change ((emSkolemAutLift L c hc π) y' : M) =
      funMap (L := L) f (Subtype.val ∘ (emSkolemAutLift L c hc π ∘ xs'))
    rw [harg, hsk]; exact LHom.map_onFunction (skolemBaseHom L) f _)
  map_rel' {_} R xs := by
    have hsk := (emSkolemAutLift L c hc π).map_rel ((skolemBaseHom L).onRelation R) xs
    change RelMap R (Subtype.val ∘ (emSkolemAutLift L c hc π ∘ xs)) ↔ RelMap R (Subtype.val ∘ xs)
    rwa [← LHom.map_onRelation (skolemBaseHom L) R, ← LHom.map_onRelation (skolemBaseHom L) R]

@[simp, grind =] theorem emAutLift_emGen (π : I ≃o I) (i : I) :
    emAutLift L c hc π (emGen L c i) = emGen L c (π i) := emSkolemAutLift_emGen L c hc π i

@[simp, grind =] theorem emAutLift_refl :
    emAutLift L c hc (OrderIso.refl I) = Language.Equiv.refl L (emReduct L c) := by
  ext x; exact congrArg Subtype.val (DFunLike.congr_fun (emSkolemAutLift_refl L c hc) x)

@[simp, grind =] theorem emAutLift_trans (π₁ π₂ : I ≃o I) :
    emAutLift L c hc (π₁.trans π₂) = (emAutLift L c hc π₂).comp (emAutLift L c hc π₁) := by
  ext x; exact congrArg Subtype.val (DFunLike.congr_fun (emSkolemAutLift_trans L c hc π₁ π₂) x)

@[simp, grind =] theorem emAutLift_symm (π : I ≃o I) :
    emAutLift L c hc π.symm = (emAutLift L c hc π).symm := by
  ext x; exact congrArg Subtype.val (DFunLike.congr_fun (emSkolemAutLift_symm L c hc π) x)

/-- **Ehrenfeucht–Mostowski Automorphism Lifting Theorem**: every `π : I ≃o I` lifts uniquely to
a `(skolemLanguage L)`-automorphism of `EM(I)` and induces a functorial `L`-automorphism
`emAutLift L c hc π` moving generators by `emGen L c i ↦ emGen L c (π i)`. -/
theorem ehrenfeuchtMostowski_linearOrderAut_lift (π : I ≃o I) :
    (∃! σ : ehrenfeuchtMostowskiHull L c ≃[skolemLanguage L] ehrenfeuchtMostowskiHull L c,
      ∀ i : I, σ (emGen L c i) = emGen L c (π i)) ∧
    (∀ i : I, emAutLift L c hc π (emGen L c i) = emGen L c (π i)) ∧
    emAutLift L c hc (OrderIso.refl I) = Language.Equiv.refl L (emReduct L c) ∧
    emAutLift L c hc π.symm = (emAutLift L c hc π).symm :=
  ⟨⟨emSkolemAutLift L c hc π, emSkolemAutLift_emGen L c hc π,
      fun σ hσ ↦ emSkolemAutLift_unique L c hc π σ hσ⟩,
    emAutLift_emGen L c hc π, emAutLift_refl L c hc, emAutLift_symm L c hc π⟩

end AutLift

/-! ### Dedekind-Cut Profiles and Bounded Realized Types over `EM(B)` -/

/-- The Dedekind-cut profile of `f : Fin n → I` over `B : Set I`. -/
@[expose] def cutProfile {I : Type w'} [LinearOrder I] (B : Set I) {n : ℕ} (f : Fin n → I) :
    Fin n → B → Ordering := fun j b ↦ compare (f j) b.1

/-- Definitional equality for `cutProfile`. -/
theorem cutProfile_def {I : Type w'} [LinearOrder I] (B : Set I) {n : ℕ} (f : Fin n → I) :
    cutProfile B f = fun j b ↦ compare (f j) b.1 := rfl

@[simp, grind =] theorem cutProfile_apply {I : Type w'} [LinearOrder I] (B : Set I) {n : ℕ}
    (f : Fin n → I) (j : Fin n) (b : B) : cutProfile B f j b = compare (f j) b.1 := rfl

private theorem exists_aligned_strictMono_of_cutProfile_eq {I : Type w'} [LinearOrder I]
    {B : Set I} {n m : ℕ} {f g : Fin n → I} (hf : StrictMono f) (hg : StrictMono g)
    (hcut : cutProfile B f = cutProfile B g) (h : Fin m → B) :
    ∃ (N : ℕ) (F G : Fin N → I) (ιx : Fin n → Fin N) (ιh : Fin m → Fin N),
      StrictMono F ∧ StrictMono G ∧
      (∀ j : Fin n, F (ιx j) = f j ∧ G (ιx j) = g j) ∧
      (∀ l : Fin m, F (ιh l) = (h l).1 ∧ G (ιh l) = (h l).1) := by
  classical
  have hcmp : ∀ (j : Fin n) (b : B), compare (f j) b.1 = compare (g j) b.1 :=
    fun j b ↦ congrFun (congrFun hcut j) b
  let Jf : Finset I := Finset.univ.image f ∪ Finset.univ.image fun l : Fin m ↦ (h l).1
  let mapFg : I → I := fun u ↦ if hu : ∃ j : Fin n, f j = u then g hu.choose else u
  have hmap_f : ∀ j : Fin n, mapFg (f j) = g j := fun j ↦ by
    have hex : ∃ j' : Fin n, f j' = f j := ⟨j, rfl⟩
    simp only [mapFg, hex, ↓reduceDIte]; exact congrArg g (hf.injective hex.choose_spec)
  have hmap_h : ∀ l : Fin m, mapFg (h l).1 = (h l).1 := fun l ↦ by
    simp only [mapFg]; split_ifs with hex
    · exact compare_eq_iff_eq.mp
        ((hcmp hex.choose (h l)).symm.trans (compare_eq_iff_eq.mpr hex.choose_spec))
    · rfl
  have hmap_mono : ∀ u ∈ Jf, ∀ v ∈ Jf, u < v → mapFg u < mapFg v := fun u hu v hv huv ↦ by
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv <;>
      rcases Finset.mem_image.mp hu with ⟨a, -, rfl⟩ <;>
      rcases Finset.mem_image.mp hv with ⟨b, -, rfl⟩
    · rw [hmap_f, hmap_f]; exact hg (hf.lt_iff_lt.mp huv)
    · rw [hmap_f, hmap_h]
      exact compare_lt_iff_lt.mp ((hcmp a (h b)).symm.trans (compare_lt_iff_lt.mpr huv))
    · rw [hmap_h, hmap_f]
      exact compare_gt_iff_gt.mp ((hcmp b (h a)).symm.trans (compare_gt_iff_gt.mpr huv))
    · rw [hmap_h, hmap_h]; exact huv
  let ordF : Fin Jf.card ≃o Jf := Jf.orderIsoOfFin rfl
  let F : Fin Jf.card → I := fun i ↦ (ordF i).1
  let ιx : Fin n → Fin Jf.card := fun j ↦
    ordF.symm ⟨f j, Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ j))⟩
  let ιh : Fin m → Fin Jf.card := fun l ↦ ordF.symm ⟨(h l).1,
    Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun l' : Fin m ↦ (h l').1) (Finset.mem_univ l))⟩
  exact ⟨Jf.card, F, fun i ↦ mapFg (F i), ιx, ιh, fun _ _ h ↦ ordF.strictMono h,
    fun a b hab ↦ hmap_mono (F a) (ordF a).2 (F b) (ordF b).2 (ordF.strictMono hab),
    fun j ↦ ⟨by simp [F, ιx], by simp [F, ιx, hmap_f]⟩,
    fun l ↦ ⟨by simp [F, ιh], by simp [F, ιh, hmap_h]⟩⟩

private noncomputable def wellOrderCutCode {I : Type w'} [LinearOrder I] [WellFoundedLT I]
    (B : Set I) (i : I) : Option (B × Bool) := by
  classical
  exact if h : ({b : B | i ≤ b.1}).Nonempty then
    let b₀ : B := wellFounded_lt.min {b : B | i ≤ b.1} h; some (b₀, decide (i = b₀.1))
  else none

private theorem compare_eq_of_wellOrderCutCode_eq {I : Type w'} [LinearOrder I] [WellFoundedLT I]
    (B : Set I) {i₁ i₂ : I} (heq : wellOrderCutCode B i₁ = wellOrderCutCode B i₂) (b : B) :
    compare i₁ b.1 = compare i₂ b.1 := by
  classical
  by_cases h₁ : ({x : B | i₁ ≤ x.1}).Nonempty <;> by_cases h₂ : ({x : B | i₂ ≤ x.1}).Nonempty
  · simp only [wellOrderCutCode, h₁, h₂, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at heq
    set b₀ : B := wellFounded_lt.min {x : B | i₁ ≤ x.1} h₁
    rcases heq with ⟨hb01, hdec⟩
    have hge₁ : i₁ ≤ b₀.1 := wellFounded_lt.min_mem {x : B | i₁ ≤ x.1} h₁
    have hge₂ : i₂ ≤ b₀.1 := by rw [hb01]; exact wellFounded_lt.min_mem {x : B | i₂ ≤ x.1} h₂
    have hlt₁ : ∀ x : B, x < b₀ → x.1 < i₁ := fun x hx ↦
      by_contra fun hle ↦ wellFounded_lt.not_lt_min {x : B | i₁ ≤ x.1} (not_lt.mp hle) hx
    have hlt₂ : ∀ x : B, x < b₀ → x.1 < i₂ := fun x hx ↦
      by_contra fun hle ↦ wellFounded_lt.not_lt_min {x : B | i₂ ≤ x.1} (not_lt.mp hle) (hb01 ▸ hx)
    rcases lt_trichotomy b b₀ with hlt | rfl | hgt
    · rw [compare_gt_iff_gt.mpr (hlt₁ b hlt), compare_gt_iff_gt.mpr (hlt₂ b hlt)]
    · have hd : decide (i₁ = b₀.1) = decide (i₂ = b₀.1) := by simpa [← hb01] using hdec
      by_cases heq₁ : i₁ = b₀.1
      · rw [heq₁, of_decide_eq_true (hd.symm.trans (decide_eq_true heq₁))]
      · have heq₂ : i₂ ≠ b₀.1 := fun h2 ↦ heq₁ (of_decide_eq_true (hd.trans (decide_eq_true h2)))
        rw [compare_lt_iff_lt.mpr (lt_of_le_of_ne hge₁ heq₁),
          compare_lt_iff_lt.mpr (lt_of_le_of_ne hge₂ heq₂)]
    · rw [compare_lt_iff_lt.mpr (lt_of_le_of_lt hge₁ hgt),
        compare_lt_iff_lt.mpr (lt_of_le_of_lt hge₂ hgt)]
  · simp only [wellOrderCutCode, h₁, h₂, ↓reduceDIte] at heq; cases heq
  · simp only [wellOrderCutCode, h₁, h₂, ↓reduceDIte] at heq; cases heq
  · rw [compare_gt_iff_gt.mpr (not_le.mp fun hle ↦ h₁ ⟨b, hle⟩),
      compare_gt_iff_gt.mpr (not_le.mp fun hle ↦ h₂ ⟨b, hle⟩)]

private theorem card_skolemTerm_fin_le (L : Language.{u, v}) (n : ℕ) :
    #((skolemLanguage L).Term (Fin n)) ≤ max ℵ₀ L.card := by
  refine (Term.card_le (L := skolemLanguage L) (α := Fin n)).trans ?_
  rw [mk_sum, lift_id'.{0, max u v}]
  exact max_le (le_max_left _ _) (add_le_of_le (le_max_left _ _)
    (by rw [mk_fin, lift_natCast]; exact Cardinal.natCast_lt_aleph0.le.trans (le_max_left _ _))
    ((by rw [Language.card, mk_sum, lift_id'.{v, max u v}]; exact le_self_add :
      _ ≤ (skolemLanguage L).card).trans (card_skolemLanguage_le L)))

private theorem card_fun_fin_le {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ)
    (k : ℕ) : #(Fin k → α) ≤ κ := by
  induction k with
  | zero => rw [mk_eq_one]; exact one_le_aleph0.trans hκ
  | succ k ih =>
    have hprod := mk_prod α (Fin k → α); rw [lift_id'.{u, u}, lift_id'.{u, u}] at hprod
    have e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      ⟨fun f ↦ (f 0, fun i ↦ f i.succ), fun p ↦ Fin.cases p.1 p.2,
        fun f ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ rfl⟩
    rw [(Cardinal.mk_congr e).trans hprod]; exact mul_le_of_le hκ hα ih

section EMTypes

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [(skolemLanguage L).Structure M]
  [(skolemBaseHom L).IsExpansionOn M] [M ⊨ skolemAxioms L] [Nonempty M]
  {I : Type w'} [LinearOrder I] {c : I → M}
  (hc : (skolemLanguage L).IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ c i))

include hc

/-- **Same-Cut Same-Type Theorem**: two `k`-tuples in `EM(I)` defined by the same Skolem terms on
strictly increasing index tuples with the same Dedekind-cut profile over `B` realize the exact
same `L[[EM(B)]]`-complete type in `EM(I)`. -/
theorem same_typeOf_of_cutProfile_eq (B : Set I) {k n : ℕ}
    (ts : Fin k → (skolemLanguage L).Term (Fin n)) {f g : Fin n → I} (hf : StrictMono f)
    (hg : StrictMono g) (hcut : cutProfile B f = cutProfile B g) {x y : Fin k → emReduct L c}
    (hx : ∀ r : Fin k, (x r : M) = (ts r).realize (c ∘ f))
    (hy : ∀ r : Fin k, (y r : M) = (ts r).realize (c ∘ g)) :
    let _ : Nonempty (emReduct L c) := emReduct_nonempty L c
    (L[[emSubhull L c B]].completeTheory (emReduct L c)).typeOf x =
      (L[[emSubhull L c B]].completeTheory (emReduct L c)).typeOf y := by
  classical
  let EM := emReduct L c; let _ : Nonempty EM := emReduct_nonempty L c
  apply SetLike.ext; intro σ; rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  let φ : L[[emSubhull L c B]].Formula (Fin k) := Formula.equivSentence.symm σ
  let φ' : L.Formula (emSubhull L c B ⊕ Fin k) := BoundedFormula.constantsVarsEquiv φ
  let S : Finset (emSubhull L c B ⊕ Fin k) := φ'.freeVarFinset
  let φ₀ : L.Formula S := φ'.restrictFreeVar id
  let S_B : Finset (emSubhull L c B) := S.biUnion fun s ↦ match s with | .inl a => {a} | _ => ∅
  let eB : Fin S_B.card ≃ S_B := (Fintype.equivFinOfCardEq (Fintype.card_coe S_B)).symm
  have hrg : (Set.range fun b : B ↦ c b.1) = c '' B := by ext y; simp
  obtain ⟨m, h, us, -, hus⟩ := exists_common_term_tuple (fun b : B ↦ c b.1)
    (fun q : Fin S_B.card ↦ ((eB q).1.1 : M))
    (fun q ↦ hrg ▸ (mem_emSubhull_iff L c B (eB q).1.1).mp (eB q).1.2)
  obtain ⟨N, F, G, ιx, ιh, hF, hG, hFGx, hFGh⟩ :=
    exists_aligned_strictMono_of_cutProfile_eq hf hg hcut h
  let subF : S → (skolemLanguage L).Term (Fin N) := fun s ↦ match hs : s.1 with
    | .inl a => (us (eB.symm ⟨a, Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp [hs]⟩⟩)).relabel ιh
    | .inr r => (ts r).relabel ιx
  let Ψ : (skolemLanguage L).Formula (Fin N) := ((skolemBaseHom L).onFormula φ₀).subst subF
  have hEval : ∀ (z : Fin k → EM) (U : Fin N → I),
      (∀ r : Fin k, (z r : M) = (ts r).realize (c ∘ U ∘ ιx)) →
      (∀ l : Fin m, U (ιh l) = (h l).1) → (φ.Realize z ↔ Ψ.Realize (c ∘ U)) := fun z U hz hU ↦ by
    let v : emSubhull L c B ⊕ Fin k → EM := Sum.elim (fun a : emSubhull L c B ↦ a.1) z
    have h1 : φ.Realize z ↔ φ'.Realize v := by
      simpa [φ', v, Formula.Realize] using
        (BoundedFormula.realize_constantsVarsEquiv (L := L) (M := EM) (φ := φ) (v := z)
          (xs := default)).symm
    have h2 : φ'.Realize v ↔ φ₀.Realize (v ∘ Subtype.val) :=
      (BoundedFormula.realize_restrictFreeVar (φ := φ') (f := id) (v := v ∘ Subtype.val) v
        fun _ ↦ rfl).symm
    have h3 := ((emElementarySubstructure L c).subtype.map_formula φ₀ (v ∘ Subtype.val)).symm
    have h4 := (LHom.realize_onFormula (M := M) (skolemBaseHom L) φ₀
      (v := fun s : S ↦ (v s.1 : M))).symm
    have h5 : Ψ.Realize (c ∘ U) ↔
        ((skolemBaseHom L).onFormula φ₀).Realize (fun s : S ↦ (subF s).realize (c ∘ U)) := by
      simp [Ψ, Formula.Realize]
    have harg : (fun s : S ↦ (subF s).realize (c ∘ U)) = fun s : S ↦ (v s.1 : M) := by
      ext ⟨w, _⟩; cases w with
      | inl a =>
        simp only [subF, v, Sum.elim_inl, Term.realize_relabel]
        rw [show (c ∘ U) ∘ ιh = (fun b : B ↦ c b.1) ∘ h by ext l; simp [hU l], hus]; simp
      | inr r => simp only [subF, v, Sum.elim_inr, Term.realize_relabel, hz r]; rfl
    exact h1.trans (h2.trans (h3.trans (h4.trans (harg ▸ h5.symm))))
  rw [hEval x F (fun r ↦ by rw [hx r]; congr 1; ext j; simp [(hFGx j).1]) (fun l ↦ (hFGh l).1),
    hEval y G (fun r ↦ by rw [hy r]; congr 1; ext j; simp [(hFGx j).2]) (fun l ↦ (hFGh l).2)]
  exact realize_formula_of_indiscernible_unit hc hF hG Ψ

private theorem card_realizedTypes_emSubhull_of_cutCode (B : Set I) (k : ℕ) {γ : Type w'}
    (code : I → γ)
    (hcode : ∀ i₁ i₂ : I, code i₁ = code i₂ → ∀ b : B, compare i₁ b.1 = compare i₂ b.1)
    {κ : Cardinal.{max u v w'}} (hκ_inf : ℵ₀ ≤ κ)
    (hκ_L : Cardinal.lift.{w', max u v} (max ℵ₀ L.card) ≤ κ)
    (hκ_γ : Cardinal.lift.{max u v, w'} #γ ≤ κ) :
    let _ : Nonempty (emReduct L c) := emReduct_nonempty L c
    Cardinal.lift.{max u v w', max u v w}
      #((L[[emSubhull L c B]].completeTheory (emReduct L c)).realizedTypes (emReduct L c) (Fin k)) ≤
      Cardinal.lift.{max u v w, max u v w'} κ := by
  classical
  let EM := emReduct L c; let _ : Nonempty EM := emReduct_nonempty L c
  let T_B := L[[emSubhull L c B]].completeTheory EM
  let Code := Σ n : ℕ, (Fin k → (skolemLanguage L).Term (Fin n)) × (Fin n → γ)
  let encode : T_B.realizedTypes EM (Fin k) → Code := fun p ↦
    let h := exists_common_term_tuple c (fun r ↦ (p.2.choose r : M)) fun r ↦ (p.2.choose r).2
    ⟨h.choose, h.choose_spec.choose_spec.choose, fun j ↦ code (h.choose_spec.choose j)⟩
  have hstep : ∀ {n₁ n₂ : ℕ} {f₁ : Fin n₁ → I} {f₂ : Fin n₂ → I}
      {ts₁ : Fin k → (skolemLanguage L).Term (Fin n₁)}
      {ts₂ : Fin k → (skolemLanguage L).Term (Fin n₂)} {c₁ : Fin n₁ → γ} {c₂ : Fin n₂ → γ}
      (_ : c₁ = fun j ↦ code (f₁ j)) (_ : c₂ = fun j ↦ code (f₂ j))
      (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) {x₁ x₂ : Fin k → EM}
      (_ : ∀ r, (x₁ r : M) = (ts₁ r).realize (c ∘ f₁))
      (_ : ∀ r, (x₂ r : M) = (ts₂ r).realize (c ∘ f₂)),
      (⟨n₁, ts₁, c₁⟩ : Code) = ⟨n₂, ts₂, c₂⟩ → T_B.typeOf x₁ = T_B.typeOf x₂ := by
    intro _ _ f₁ f₂ ts₁ _ _ _ hc₁ hc₂ hf₁ hf₂ _ _ hx₁ hx₂ heq; cases heq
    exact same_typeOf_of_cutProfile_eq hc B ts₁ hf₁ hf₂
      (funext fun j ↦ funext fun b ↦ hcode (f₁ j) (f₂ j) (congrFun (hc₁.symm.trans hc₂) j) b)
      hx₁ hx₂
  have hinj : Function.Injective encode := fun p₁ p₂ heq ↦ by
    let h₁ := exists_common_term_tuple c (fun r ↦ (p₁.2.choose r : M)) fun r ↦ (p₁.2.choose r).2
    let h₂ := exists_common_term_tuple c (fun r ↦ (p₂.2.choose r : M)) fun r ↦ (p₂.2.choose r).2
    apply Subtype.ext; rw [← p₁.2.choose_spec, ← p₂.2.choose_spec]
    exact hstep rfl rfl h₁.choose_spec.choose_spec.choose_spec.1
      h₂.choose_spec.choose_spec.choose_spec.1
      (fun r ↦ (h₁.choose_spec.choose_spec.choose_spec.2 r).symm)
      (fun r ↦ (h₂.choose_spec.choose_spec.choose_spec.2 r).symm) heq
  have hCode : #Code ≤ κ := by
    rw [mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ ↦ κ) fun n ↦ by
      rw [mk_prod]
      have h1 := (Cardinal.lift_le.{w', max u v}.mpr
        (card_fun_fin_le (le_max_left _ _) (card_skolemTerm_fin_le L n) k)).trans hκ_L
      have h2 : Cardinal.lift.{max u v, w'} #(Fin n → γ) ≤ κ := by
        have heq : #(Fin n → ULift.{max u v} γ) = Cardinal.lift.{max u v, w'} #(Fin n → γ) :=
          (Cardinal.mk_congr ⟨fun g ↦ ULift.up fun i ↦ (g i).down, fun g i ↦ ULift.up (g.down i),
            fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Cardinal.mk_uLift _)
        exact heq ▸ card_fun_fin_le hκ_inf (by simpa [Cardinal.mk_uLift] using hκ_γ) n
      exact mul_le_of_le hκ_inf h1 h2).trans ?_
    rw [Cardinal.sum_const, mk_nat, lift_aleph0, lift_id'.{0, max u v w'}]
    exact mul_le_of_le hκ_inf hκ_inf le_rfl
  exact (Cardinal.lift_mk_le_lift_mk_of_injective hinj).trans (Cardinal.lift_le.mpr hCode)

/-- **Bounded Realized Types over Finite Suborders**: for any finite `B : Set I`, the number of
`k`-types over `EM(B)` realized in `EM(I)` is at most `max ℵ₀ L.card` (up to universe lifts). -/
theorem card_realizedTypes_emSubhull_finite {B : Set I} (hB : B.Finite) (k : ℕ) :
    let _ : Nonempty (emReduct L c) := emReduct_nonempty L c
    Cardinal.lift.{max u v, max u v w}
      #((L[[emSubhull L c B]].completeTheory (emReduct L c)).realizedTypes (emReduct L c) (Fin k)) ≤
      Cardinal.lift.{max u v w, max u v} (max ℵ₀ L.card) := by
  have _ : Finite B := hB.to_subtype
  have hinf : ℵ₀ ≤ Cardinal.lift.{w', max u v} (max ℵ₀ L.card) := by
    rw [lift_max, lift_aleph0]; exact le_max_left _ _
  have hγ0 : Cardinal.lift.{max u v, w'} #(B → Ordering) ≤ ℵ₀ := by
    rw [← lift_aleph0.{max u v, w'}]
    exact (Cardinal.lift_lt.mpr (Cardinal.lt_aleph0_of_finite _)).le
  have hmain := card_realizedTypes_emSubhull_of_cutCode hc B k (γ := B → Ordering)
    (fun i b ↦ compare i b.1) (fun _ _ heq b ↦ congrFun heq b) hinf le_rfl (hγ0.trans hinf)
  rw [← Cardinal.lift_le.{w', max u v w}]
  simpa [Cardinal.lift_lift, max_assoc, max_left_comm, max_comm] using hmain

/-- **Bounded Realized Types over Well-Ordered Index Sets**: when `(I, <)` is well-ordered
(`[WellFoundedLT I]`), the number of `k`-types over `EM(B)` realized in `EM(I)` is at most
`max (max ℵ₀ L.card) #B` (up to universe lifts). -/
theorem card_realizedTypes_emSubhull_wellFoundedLT [WellFoundedLT I] (B : Set I) (k : ℕ) :
    let _ : Nonempty (emReduct L c) := emReduct_nonempty L c
    Cardinal.lift.{max u v w', max u v w}
      #((L[[emSubhull L c B]].completeTheory (emReduct L c)).realizedTypes (emReduct L c) (Fin k)) ≤
      Cardinal.lift.{max u v w, max u v w'}
        (max (Cardinal.lift.{w', max u v} (max ℵ₀ L.card)) (Cardinal.lift.{max u v, w'} #B)) := by
  let κ : Cardinal.{max u v w'} :=
    max (Cardinal.lift.{w', max u v} (max ℵ₀ L.card)) (Cardinal.lift.{max u v, w'} #B)
  have hκ_inf : ℵ₀ ≤ κ := (by rw [lift_max, lift_aleph0]; exact le_max_left _ _ :
    ℵ₀ ≤ Cardinal.lift.{w', max u v} (max ℵ₀ L.card)).trans (le_max_left _ _)
  have hopt : #(Option (B × Bool)) ≤ max ℵ₀ #B := by
    rw [mk_option, mk_prod, mk_bool, lift_id'.{0, w'}]
    exact add_le_of_le (le_max_left _ _) (mul_le_of_le (le_max_left _ _) (le_max_right _ _)
      (by rw [lift_ofNat]; exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (le_max_left _ _)))
      (one_le_aleph0.trans (le_max_left _ _))
  exact card_realizedTypes_emSubhull_of_cutCode hc B k (wellOrderCutCode B)
    (fun _ _ heq ↦ compare_eq_of_wellOrderCutCode_eq B heq) hκ_inf (le_max_left _ _)
    ((by simpa [lift_max, lift_aleph0] using Cardinal.lift_le.{max u v, w'}.mpr hopt :
      _ ≤ max ℵ₀ (Cardinal.lift.{max u v, w'} #B)).trans (max_le hκ_inf (le_max_right _ _)))

end EMTypes

/-! ## Section 4: Concrete Positive and Negative Witnesses -/

/-- **Positive witness 1**: in `Language.empty` on `ℕ → Bool` equipped with its canonical
Skolem expansion, the `L`-reduct of the Skolem hull of `∅` is an elementary substructure that is
nonempty yet strictly smaller than `Set.univ`. -/
theorem witness_proper_elementary_skolemHull :
    ∃ (inst : Language.empty.Structure (ℕ → Bool))
      (S : @Language.Substructure Language.empty (ℕ → Bool) inst),
      S.IsElementary ∧ (S : Set (ℕ → Bool)).Nonempty ∧ (S : Set (ℕ → Bool)) ≠ Set.univ := by
  let _ : Language.empty.Structure (ℕ → Bool) := Language.emptyStructure
  let _ := skolemLanguageStructure Language.empty (ℕ → Bool)
  have _ := skolemBaseHom_isExpansionOn_skolemLanguageStructure Language.empty (ℕ → Bool)
  have _ := models_skolemAxioms_skolemLanguageStructure Language.empty (ℕ → Bool)
  let S := (skolemBaseHom Language.empty).substructureReduct
    (skolemHull Language.empty (ℕ → Bool) ∅)
  have htv := skolemExpansion_elementaryHull_tarskiVaught (L := Language.empty) (N := ℕ → Bool) ∅
  obtain ⟨x⟩ := (⟨S, htv.2.1⟩ : Language.empty.ElementarySubstructure (ℕ → Bool)).instNonempty
  refine ⟨inferInstance, S, htv.2.1, ⟨x.1, x.2⟩, fun huniv ↦ ?_⟩
  have hcardS : #S ≤ ℵ₀ := by
    have hcard := htv.2.2.2; have h0 : (0 : Cardinal.{0}) ≤ ℵ₀ := zero_le
    simp only [lift_id'.{0, 0}, Language.card_empty, Cardinal.mk_eq_zero, max_eq_left h0,
      max_eq_right h0] at hcard
    simpa [S, LHom.coe_substructureReduct] using hcard
  have hgt : ℵ₀ < #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, lift_id'.{0, 0}, lift_id'.{0, 0}]
    exact Cardinal.cantor ℵ₀
  exact not_lt_of_ge (by rw [← Cardinal.mk_univ, ← huniv]; exact hcardS) hgt

/-- **Positive witness 2**: lifting the integer shift `z ↦ z + 1` (`OrderIso.addRight 1`) on
`EM(ℤ)` yields a non-trivial `Language.empty`-automorphism moving every generator `c z`
(`σ (c z) = c (z + 1) ≠ c z`). -/
theorem witness_emInt_shift_automorphism :
    ∃ (E : Type) (_ : Language.empty.Structure E) (c : ℤ → E) (σ : E ≃[Language.empty] E),
      Function.Injective c ∧ (∀ z : ℤ, σ (c z) = c (z + 1)) ∧
      (∀ z : ℤ, σ (c z) ≠ c z) ∧ σ ≠ Language.Equiv.refl Language.empty E := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have _ : ℕ ⊨ (∅ : Language.empty.Theory) := by rw [Theory.model_iff]; rintro _ ⟨⟩
  obtain ⟨M, hL, hSk, hExp, _, _, hAx, c, hc, hinj, _, _⟩ :=
    exists_ehrenfeuchtMostowskiModel Language.empty (∅ : Language.empty.Theory) (M₀ := ℕ) ℤ
  let _ := hL; let _ := hSk; have _ := hExp; have _ := hAx
  let σ := emAutLift Language.empty c hc (OrderIso.addRight (1 : ℤ))
  have hgen : Function.Injective (emGen Language.empty c) :=
    fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hshift : ∀ z : ℤ, σ (emGen Language.empty c z) = emGen Language.empty c (z + 1) :=
    emAutLift_emGen Language.empty c hc (OrderIso.addRight (1 : ℤ))
  have hmove : ∀ z : ℤ, σ (emGen Language.empty c z) ≠ emGen Language.empty c z := fun z hfix ↦ by
    have hz := hgen ((hshift z).symm.trans hfix); omega
  exact ⟨emReduct Language.empty c, inferInstance, emGen Language.empty c, σ,
    hgen, hshift, hmove, fun hrefl ↦ hmove 0 (by rw [hrefl]; rfl)⟩

/-- **Negative witness**: without Skolem closure, a nonempty substructure need not be elementary
— in `Language.empty` on `ℤ`, the singleton substructure `{0}` fails elementarity. -/
theorem witness_nonSkolem_substructure_not_elementary :
    ∃ (inst : Language.empty.Structure ℤ) (S : @Language.Substructure Language.empty ℤ inst),
      (S : Set ℤ).Nonempty ∧ ¬ S.IsElementary := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let S : Language.empty.Substructure ℤ :=
    { carrier := {(0 : ℤ)}, fun_mem := fun {_} f _ _ ↦ Empty.elim f }
  refine ⟨inferInstance, S, ⟨0, rfl⟩, fun hel ↦ ?_⟩
  let E : Language.empty.ElementarySubstructure ℤ := ⟨S, hel⟩
  let φ : Language.empty.Sentence :=
    (∼((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr (1 : Fin 2))))).ex.ex
  have hE : E ⊨ φ := (E.realize_sentence φ).mpr (by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    exact ⟨(0 : ℤ), (1 : ℤ), by decide⟩)
  simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr] at hE
  rcases hE with ⟨a, b, hab⟩; exact hab (Subtype.ext (a.2.trans b.2.symm))

end ModelTheory.RobinsonBethEMAxGroth
