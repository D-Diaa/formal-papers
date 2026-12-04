module

public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import PaperLib.ModelTheory.UniversalAlgebra.TermRetraction

import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Transfers, Finite Witnesses, and Term Interpretations

Universal-algebraic transfer theorems for equational theories, generated varieties, and finite
basability over first-order languages:

1. **Separating families of homomorphisms**: mutual separating families induce identical finitary
   equational theories (`finEqTheory_eq_of_separating`) and identical generated varieties
   (`classHSP_singleton_eq_of_separating`, `classHSP_singleton_eq_of_separating_ulift`); a
   separating family of surjective homomorphisms decomposes `Id(A) = ⋂ i, Id(Q i)` and
   `HSP(A) = HSP({Q i})` (`finEqTheory_eq_iInter_of_separating`,
   `classHSP_singleton_eq_of_separating_surj`, `classHSP_singleton_eq_of_separating_surj_ulift`).
2. **Finite membership criterion**: the `k`-generated substructure `freeGenProd L C k` of the
   product over all `k`-tuples in a family `C`, its explicit evaluation homomorphism
   `evalHom_freeGenProd`, and the equivalence `mem_classHSP_iff_eval_wellDefined`.
3. **Finite witnesses for variety membership**: closure of a tabulated subuniverse of a power
   `I → B` equipped with a compatible surjection onto `A` yields `Id(B) ⊆ Id(A)`
   (`finEqTheory_subset_of_finite_witness`), `A ∈ HSP(B)` (`mem_classHSP_of_finite_witness`), and
   identification with the `k`-generated free subalgebra (`range_eq_freeGenProd_of_finite_witness`).
4. **Mutual term interpretations and binary term expansions**: syntactic term translation
   `Term.translate`, equation translation `FinEquation.translate`, derivation transfer
   `Derives.translate`, finite-basis transfer across mutual term interpretations
   (`isFinitelyBased_of_term_interpretation`, `isFinitelyBased_iff_of_mutual_interpretations`),
   and term-definable expansions in the two-binary-operation language `twoBinLanguage`
   (`isFinitelyBased_of_twoBin_left_term`, `isFinitelyBased_of_twoBin_right_term`).
5. **Absorbing constant binary operations**: expanding a finitely based binary algebra by an
   absorbing constant binary operation preserves finite basability
   (`isFinitelyBased_of_absorbing_const_binOp`).
6. **Domain-authentic witnesses**: positive separating and absorbing-constant witnesses on
   `BoolAnd`, and a negative non-separating surjective homomorphism counterexample.

## Main declarations

- `FirstOrder.Language.finEqTheory_eq_of_separating`,
  `FirstOrder.Language.classHSP_singleton_eq_of_separating`,
  `FirstOrder.Language.classHSP_singleton_eq_of_separating_ulift`,
  `FirstOrder.Language.finEqTheory_eq_iInter_of_separating`,
  `FirstOrder.Language.classHSP_singleton_eq_of_separating_surj`,
  `FirstOrder.Language.classHSP_singleton_eq_of_separating_surj_ulift`: separating families of
  homomorphisms.
- `FirstOrder.Language.FinTupleIdx`, `FirstOrder.Language.projTuple`,
  `FirstOrder.Language.freeGenProd`, `FirstOrder.Language.evalHom_freeGenProd`,
  `FirstOrder.Language.evalHom_freeGenProd_surjective`,
  `FirstOrder.Language.mem_classHSP_iff_eval_wellDefined`: finite membership criterion.
- `FirstOrder.Language.finEqTheory_subset_of_finite_witness`,
  `FirstOrder.Language.mem_classHSP_of_finite_witness`,
  `FirstOrder.Language.range_eq_freeGenProd_of_finite_witness`: finite witnesses for variety
  membership.
- `FirstOrder.Language.Term.translate`, `FirstOrder.Language.FinEquation.translate`,
  `FirstOrder.Language.Derives.translate`,
  `FirstOrder.Language.isFinitelyBased_of_term_interpretation`,
  `FirstOrder.Language.isFinitelyBased_iff_of_mutual_interpretations`,
  `FirstOrder.Language.TwoBinOpFunc`, `FirstOrder.Language.twoBinLanguage`,
  `FirstOrder.Language.twoBinLeftOp`, `FirstOrder.Language.twoBinRightOp`,
  `FirstOrder.Language.leftOpTerm`, `FirstOrder.Language.rightOpTerm`,
  `FirstOrder.Language.twoBinLeftStructure`, `FirstOrder.Language.twoBinRightStructure`,
  `FirstOrder.Language.isFinitelyBased_of_twoBin_left_term`,
  `FirstOrder.Language.isFinitelyBased_of_twoBin_right_term`: mutual term interpretations and
  two-binary-operation term expansions.
- `FirstOrder.Language.isFinitelyBased_of_absorbing_const_binOp`: finite basability under
  adjoining an absorbing constant binary operation.
- `FirstOrder.Language.finEqTheory_boolAnd_eq_prod`,
  `FirstOrder.Language.boolAndAbsorbingStructure`,
  `FirstOrder.Language.isFinitelyBased_boolAnd_absorbing_const`,
  `FirstOrder.Language.exists_surjective_hom_finEqTheory_ne`: positive and negative witnesses.
-/

public section

universe u u' v v' w w' w₁ w₂ w₃

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Separating Families of Homomorphisms -/

section SeparatingFamilies

variable {L : Language.{u, v}}

private lemma finEqTheory_subset_of_separating_pi {ι : Type*} {A : Type w} {Q : ι → Type*}
    [L.Structure A] [∀ i, L.Structure (Q i)] (q : ∀ i, A →[L] Q i)
    (hsep : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, q i a₁ ≠ q i a₂) :
    (⋂ i : ι, finEqTheory L (Q i)) ⊆ finEqTheory L A := by
  have hinj : Function.Injective (Hom.pi q) := by
    intro a₁ a₂ h
    by_contra hne
    obtain ⟨i, hi⟩ := hsep a₁ a₂ hne
    exact hi (congrFun h i)
  intro e he
  have hpi : e ∈ finEqTheory L (∀ i, Q i) := by
    rw [mem_finEqTheory_iff]
    exact SatisfiesEquation.pi fun i ↦
      (mem_finEqTheory_iff.mp (Set.mem_iInter.mp he i))
  exact finEqTheory_subset_of_injective (Hom.pi q) hinj hpi

private lemma finEquationalTheory_range_eq_iInter {ι : Type*} (Q : ι → Type w)
    [∀ i, L.Structure (Q i)] :
    finEquationalTheory (Set.range fun i ↦ Bundled.of (c := L.Structure) (Q i)) =
      ⋂ i : ι, finEqTheory L (Q i) := by
  ext e
  simp only [finEquationalTheory_eq_iInter_finEqTheory, Set.mem_iInter, Set.mem_range]
  exact ⟨fun h i ↦ h _ ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- If `f : ι → (A →[L] B)` separates points of `A` and `g : κ → (B →[L] A)` separates points of
`B`, then `A` and `B` have the same finitary equational theory: `Id(A) = Id(B)`. -/
theorem finEqTheory_eq_of_separating {ι κ : Type*} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B]
    (f : ι → (A →[L] B)) (hf : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, f i a₁ ≠ f i a₂)
    (g : κ → (B →[L] A)) (hg : ∀ b₁ b₂ : B, b₁ ≠ b₂ → ∃ j, g j b₁ ≠ g j b₂) :
    finEqTheory L A = finEqTheory L B := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (Set.subset_iInter fun _ ↦ Set.Subset.rfl).trans
      (finEqTheory_subset_of_separating_pi g hg)
  · exact (Set.subset_iInter fun _ ↦ Set.Subset.rfl).trans
      (finEqTheory_subset_of_separating_pi f hf)

/-- Mutual separating families of homomorphisms between `A` and `B` over an algebraic language `L`
generate the same variety: `HSP(A) = HSP(B)`. -/
theorem classHSP_singleton_eq_of_separating [L.IsAlgebraic] {ι κ : Type*}
    {A B : Type (max u w)} [L.Structure A] [L.Structure B]
    (f : ι → (A →[L] B)) (hf : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, f i a₁ ≠ f i a₂)
    (g : κ → (B →[L] A)) (hg : ∀ b₁ b₂ : B, b₁ ≠ b₂ → ∃ j, g j b₁ ≠ g j b₂) :
    classHSP ({Bundled.of (c := L.Structure) A} : Set (Bundled.{max u w} L.Structure)) =
      classHSP ({Bundled.of (c := L.Structure) B} : Set (Bundled.{max u w} L.Structure)) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← finEqTheory_eq_finEquationalTheory_singleton A,
    ← finEqTheory_eq_finEquationalTheory_singleton B,
    finEqTheory_eq_of_separating f hf g hg]

/-- Universe-lifted variety equality from mutual separating families of homomorphisms between
structures `A : Type w` and `B : Type w'` in arbitrary universes. -/
theorem classHSP_singleton_eq_of_separating_ulift [L.IsAlgebraic] {ι κ : Type*}
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (f : ι → (A →[L] B)) (hf : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, f i a₁ ≠ f i a₂)
    (g : κ → (B →[L] A)) (hg : ∀ b₁ b₂ : B, b₁ ≠ b₂ → ∃ j, g j b₁ ≠ g j b₂) :
    classHSP ({Bundled.of (c := L.Structure) (ULift.{max u w'} A)} :
        Set (Bundled.{max u w w'} L.Structure)) =
      classHSP ({Bundled.of (c := L.Structure) (ULift.{max u w} B)} :
        Set (Bundled.{max u w w'} L.Structure)) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w w'},
    ← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w w'},
    ← finEqTheory_eq_finEquationalTheory_singleton (ULift.{max u w'} A),
    ← finEqTheory_eq_finEquationalTheory_singleton (ULift.{max u w} B),
    finEqTheory_ulift, finEqTheory_ulift,
    finEqTheory_eq_of_separating f hf g hg]

/-- A separating family of surjective homomorphisms `q : ∀ i, A →[L] Q i` decomposes the finitary
equational theory of `A` as the intersection `Id(A) = ⋂ i, Id(Q i)`. -/
theorem finEqTheory_eq_iInter_of_separating {ι : Type*} {A : Type w} {Q : ι → Type*}
    [L.Structure A] [∀ i, L.Structure (Q i)] (q : ∀ i : ι, A →[L] Q i)
    (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, q i a₁ ≠ q i a₂) :
    finEqTheory L A = ⋂ i : ι, finEqTheory L (Q i) :=
  Set.Subset.antisymm
    (Set.subset_iInter fun i ↦ finEqTheory_subset_of_surjective (q i) (hsurj i))
    (finEqTheory_subset_of_separating_pi q hsep)

/-- A separating family of surjective homomorphisms `q : ∀ i, A →[L] Q i` over an algebraic language
gives `HSP(A) = HSP({Q i | i : ι})`. -/
theorem classHSP_singleton_eq_of_separating_surj [L.IsAlgebraic] {ι : Type*}
    {A : Type (max u w)} {Q : ι → Type (max u w)} [L.Structure A] [∀ i, L.Structure (Q i)]
    (q : ∀ i : ι, A →[L] Q i) (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, q i a₁ ≠ q i a₂) :
    classHSP ({Bundled.of (c := L.Structure) A} : Set (Bundled.{max u w} L.Structure)) =
      classHSP (Set.range fun i ↦ Bundled.of (c := L.Structure) (Q i)) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← finEqTheory_eq_finEquationalTheory_singleton A,
    finEquationalTheory_range_eq_iInter Q,
    finEqTheory_eq_iInter_of_separating q hsurj hsep]

/-- Universe-lifted variety decomposition from a separating family of surjective homomorphisms
`q : ∀ i, A →[L] Q i` for structures in arbitrary universes. -/
theorem classHSP_singleton_eq_of_separating_surj_ulift [L.IsAlgebraic] {ι : Type*}
    {A : Type w} {Q : ι → Type w'} [L.Structure A] [∀ i, L.Structure (Q i)]
    (q : ∀ i : ι, A →[L] Q i) (hsurj : ∀ i, Function.Surjective (q i))
    (hsep : ∀ a₁ a₂ : A, a₁ ≠ a₂ → ∃ i, q i a₁ ≠ q i a₂) :
    classHSP ({Bundled.of (c := L.Structure) (ULift.{max u w'} A)} :
        Set (Bundled.{max u w w'} L.Structure)) =
      classHSP (Set.range fun i ↦ Bundled.of (c := L.Structure) (ULift.{max u w} (Q i))) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w w'},
    ← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w w'},
    ← finEqTheory_eq_finEquationalTheory_singleton (ULift.{max u w'} A),
    finEquationalTheory_range_eq_iInter (fun i ↦ ULift.{max u w} (Q i)),
    finEqTheory_ulift, finEqTheory_eq_iInter_of_separating q hsurj hsep]
  congr 1; ext e
  simp only [Set.mem_iInter, finEqTheory_ulift]

end SeparatingFamilies

/-! ### Finite Membership Criterion -/

section FiniteMembership

variable {L : Language.{u, v}}

/-- Index type `Σ i : ι, Fin k → C i` of all `k`-tuples in a family of structures `C`. -/
@[expose] def FinTupleIdx {ι : Type w₁} (C : ι → Type w₂) (k : ℕ) : Type (max w₁ w₂) :=
  Σ i : ι, Fin k → C i

/-- Definitional equality for `FinTupleIdx`. -/
theorem FinTupleIdx_def {ι : Type w₁} (C : ι → Type w₂) (k : ℕ) :
    FinTupleIdx C k = (Σ i : ι, Fin k → C i) := rfl

/-- The `j`-th coordinate projection on `FinTupleIdx C k`, viewed as an element of the product
`∀ p : FinTupleIdx C k, C p.1`. -/
@[expose] def projTuple {ι : Type w₁} (C : ι → Type w₂) (k : ℕ) (j : Fin k)
    (p : FinTupleIdx C k) : C p.1 :=
  p.2 j

/-- Definitional equality for `projTuple`. -/
theorem projTuple_def {ι : Type w₁} (C : ι → Type w₂) (k : ℕ) (j : Fin k) :
    projTuple C k j = fun p : FinTupleIdx C k ↦ p.2 j := rfl

/-- Evaluation of `projTuple` at a tagged `k`-tuple `p`. -/
@[simp, grind =] theorem projTuple_apply {ι : Type w₁} (C : ι → Type w₂) (k : ℕ) (j : Fin k)
    (p : FinTupleIdx C k) : projTuple C k j p = p.2 j := rfl

/-- The `k`-generated substructure of `∀ p : FinTupleIdx C k, C p.1` generated by the coordinate
projections `projTuple C k`. -/
@[expose] def freeGenProd (L : Language.{u, v}) {ι : Type w₁} (C : ι → Type w₂)
    [∀ i, L.Structure (C i)] (k : ℕ) : L.Substructure (∀ p : FinTupleIdx C k, C p.1) :=
  Substructure.closure L (Set.range (projTuple C k))

/-- Definitional equality for `freeGenProd`. -/
theorem freeGenProd_def (L : Language.{u, v}) {ι : Type w₁} (C : ι → Type w₂)
    [∀ i, L.Structure (C i)] (k : ℕ) :
    freeGenProd L C k = Substructure.closure L (Set.range (projTuple C k)) := rfl

/-- Membership in `freeGenProd L C k` is equivalent to realizability by an `L`-term in `Fin k`. -/
theorem mem_freeGenProd_iff {ι : Type w₁} {C : ι → Type w₂} [∀ i, L.Structure (C i)] {k : ℕ}
    {x : ∀ p : FinTupleIdx C k, C p.1} :
    x ∈ freeGenProd L C k ↔ ∃ t : L.Term (Fin k), t.realize (projTuple C k) = x := by
  rw [freeGenProd_def, Substructure.mem_closure_range_iff_exists_term_realize]

/-- Evaluating a `k`-ary term `t` on `projTuple C k` at coordinate `p = ⟨i, v⟩` yields
`t.realize v` in `C i`. -/
@[grind =] theorem term_realize_projTuple {ι : Type w₁} {C : ι → Type w₂}
    [∀ i, L.Structure (C i)] {k : ℕ} (t : L.Term (Fin k)) (p : FinTupleIdx C k) :
    t.realize (projTuple C k) p = t.realize p.2 := by
  induction t with
  | var j => rfl
  | func f ts ih =>
    rw [Term.realize_func, pi_funMap_apply, Term.realize_func]
    congr 1; funext m; exact ih m

private lemma realize_projTuple_eq_iff {ι : Type w₁} {C : ι → Type w₂} [∀ i, L.Structure (C i)]
    {k : ℕ} {t₁ t₂ : L.Term (Fin k)} :
    t₁.realize (projTuple C k) = t₂.realize (projTuple C k) ↔
      ∀ i, SatisfiesEquation (C i) t₁ t₂ := by
  constructor
  · intro h i v
    let p : FinTupleIdx C k := ⟨i, v⟩
    exact (term_realize_projTuple (C := C) t₁ p).symm.trans
      ((congrFun h p).trans (term_realize_projTuple (C := C) t₂ p))
  · intro h; funext p
    exact (term_realize_projTuple (C := C) t₁ p).trans
      ((h p.1 p.2).trans (term_realize_projTuple (C := C) t₂ p).symm)

/-- Explicit evaluation homomorphism `freeGenProd L C k →[L] A` induced by a `k`-tuple `a` when
every identity in `Fin k` satisfied across `C` also holds at `a`. -/
noncomputable def evalHomFreeGenProd [L.IsAlgebraic] {ι : Type w₁} {C : ι → Type w₂}
    [∀ i, L.Structure (C i)] {A : Type w₃} [L.Structure A] {k : ℕ} (a : Fin k → A)
    (hwell : ∀ t₁ t₂ : L.Term (Fin k), (∀ i, SatisfiesEquation (C i) t₁ t₂) →
      t₁.realize a = t₂.realize a) :
    freeGenProd L C k →[L] A where
  toFun x := (Classical.choose (mem_freeGenProd_iff.mp x.2)).realize a
  map_fun' {n} ω xs := by
    let ts : Fin n → L.Term (Fin k) := fun m ↦ Classical.choose (mem_freeGenProd_iff.mp (xs m).2)
    have hts : ∀ m, (ts m).realize (projTuple C k) = (xs m).1 :=
      fun m ↦ Classical.choose_spec (mem_freeGenProd_iff.mp (xs m).2)
    let y : freeGenProd L C k := Structure.funMap ω xs
    let t := Classical.choose (mem_freeGenProd_iff.mp y.2)
    have ht : t.realize (projTuple C k) = (y : ∀ p : FinTupleIdx C k, C p.1) :=
      Classical.choose_spec (mem_freeGenProd_iff.mp y.2)
    have heq : t.realize (projTuple C k) = (Term.func ω ts).realize (projTuple C k) := by
      rw [ht, Term.realize_func]
      change Structure.funMap ω (fun m ↦ (xs m).1) =
        Structure.funMap ω (fun m ↦ (ts m).realize (projTuple C k))
      congr 1; funext m; exact (hts m).symm
    change t.realize a = Structure.funMap ω (fun m ↦ (ts m).realize a)
    rw [hwell t (Term.func ω ts) (realize_projTuple_eq_iff.mp heq), Term.realize_func]
  map_rel' r := isEmptyElim r

/-- Action of `evalHomFreeGenProd` on a term evaluation `t.realize (projTuple C k)`. -/
@[simp, grind =] theorem evalHomFreeGenProd_apply [L.IsAlgebraic] {ι : Type w₁}
    {C : ι → Type w₂} [∀ i, L.Structure (C i)] {A : Type w₃} [L.Structure A] {k : ℕ}
    (a : Fin k → A)
    (hwell : ∀ t₁ t₂ : L.Term (Fin k), (∀ i, SatisfiesEquation (C i) t₁ t₂) →
      t₁.realize a = t₂.realize a)
    (t : L.Term (Fin k)) (ht : t.realize (projTuple C k) ∈ freeGenProd L C k) :
    evalHomFreeGenProd a hwell ⟨t.realize (projTuple C k), ht⟩ = t.realize a := by
  let t' := Classical.choose (mem_freeGenProd_iff.mp ht)
  have ht' : t'.realize (projTuple C k) = t.realize (projTuple C k) :=
    Classical.choose_spec (mem_freeGenProd_iff.mp ht)
  exact hwell t' t (realize_projTuple_eq_iff.mp ht')

/-- If `a : Fin k → A` generates `A`, then `evalHomFreeGenProd a hwell` is surjective. -/
theorem evalHomFreeGenProd_surjective [L.IsAlgebraic] {ι : Type w₁} {C : ι → Type w₂}
    [∀ i, L.Structure (C i)] {A : Type w₃} [L.Structure A] {k : ℕ} {a : Fin k → A}
    (ha : Substructure.closure L (Set.range a) = ⊤)
    (hwell : ∀ t₁ t₂ : L.Term (Fin k), (∀ i, SatisfiesEquation (C i) t₁ t₂) →
      t₁.realize a = t₂.realize a) :
    Function.Surjective (evalHomFreeGenProd a hwell) := by
  intro y
  have hy : y ∈ Substructure.closure L (Set.range a) := ha.symm ▸ trivial
  obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize a).mp hy
  exact ⟨⟨t.realize (projTuple C k), mem_freeGenProd_iff.mpr ⟨t, rfl⟩⟩,
    evalHomFreeGenProd_apply a hwell t _⟩

/-- **Finite Membership Criterion**: a `k`-generated algebra `A` (generated by `a : Fin k → A`) lies
in `HSP(C)` (after universe lifting) if and only if every `k`-variable identity valid in every
`C i` holds at the generating tuple `a`. -/
theorem mem_classHSP_iff_eval_wellDefined [L.IsAlgebraic] {ι : Type w₁} {C : ι → Type w₂}
    [∀ i, L.Structure (C i)] {A : Type w₃} [L.Structure A] {k : ℕ} {a : Fin k → A}
    (ha : Substructure.closure L (Set.range a) = ⊤) :
    Bundled.of (c := L.Structure) (ULift.{max u w₁ w₂ w₃} A) ∈
        classHSP (Set.range fun i ↦
          Bundled.of (c := L.Structure) (ULift.{max u w₁ w₂ w₃} (C i))) ↔
      ∀ t₁ t₂ : L.Term (Fin k), (∀ i, SatisfiesEquation (C i) t₁ t₂) →
        t₁.realize a = t₂.realize a := by
  let K : Set (Bundled.{max u w₁ w₂ w₃} L.Structure) :=
    Set.range fun i ↦ Bundled.of (c := L.Structure) (ULift.{max u w₁ w₂ w₃} (C i))
  change Bundled.of (c := L.Structure) (ULift.{max u w₁ w₂ w₃} A) ∈ classHSP K ↔ _
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w₁ w₂ w₃} (K := K),
    mem_modelsFinEquations_iff]
  have hK : finEquationalTheory K = ⋂ i : ι, finEqTheory L (C i) := by
    rw [finEquationalTheory_range_eq_iInter]
    ext e; simp only [Set.mem_iInter, finEqTheory_ulift]
  constructor
  · intro hA t₁ t₂ ht
    have hmem : (⟨k, t₁, t₂⟩ : L.FinEquation) ∈ finEquationalTheory K := by
      rw [hK, Set.mem_iInter]
      exact fun i ↦ mem_finEqTheory_iff.mpr (ht i)
    have hsat : SatisfiesEquation A t₁ t₂ :=
      (Equiv.ulift L A).satisfiesEquation_iff.mp (hA ⟨k, t₁, t₂⟩ hmem)
    exact hsat a
  · intro hwell e he
    rw [hK, Set.mem_iInter] at he
    have hprod : e ∈ finEqTheory L (∀ p : FinTupleIdx C k, C p.1) := by
      rw [mem_finEqTheory_iff]
      exact SatisfiesEquation.pi fun p ↦ mem_finEqTheory_iff.mp (he p.1)
    have hsub : e ∈ finEqTheory L (freeGenProd L C k) :=
      finEqTheory_subset_of_embedding (freeGenProd L C k).subtype hprod
    have hA : e ∈ finEqTheory L A :=
      finEqTheory_subset_of_surjective (evalHomFreeGenProd a hwell)
        (evalHomFreeGenProd_surjective ha hwell) hsub
    exact (Equiv.ulift L A).satisfiesEquation_iff.mpr (mem_finEqTheory_iff.mp hA)

end FiniteMembership

/-! ### Finite Witnesses for Variety Membership -/

section FiniteWitness

variable {L : Language.{u, v}}

/-- **Tabulated Subuniverse Witness for Equational Inclusion**: if an injective family
`f : ι → (I → B)` into a power of `B` and a surjection `q : ι → A` are jointly closed under all
fundamental operations of an algebraic language `L`, then `Id(B) ⊆ Id(A)`. -/
theorem finEqTheory_subset_of_finite_witness [L.IsAlgebraic] {I : Type*} {A : Type w₃}
    {B : Type w₂} {ι : Type w₁} [L.Structure A] [L.Structure B]
    (f : ι → (I → B)) (hf : Function.Injective f)
    (q : ι → A) (hq : Function.Surjective q)
    (hclosed : ∀ {n : ℕ} (ω : L.Functions n) (is : Fin n → ι),
      ∃ h : ι, (∀ v : I, f h v = Structure.funMap ω (fun m ↦ f (is m) v)) ∧
        q h = Structure.funMap ω (fun m ↦ q (is m))) :
    finEqTheory L B ⊆ finEqTheory L A := by
  let S : L.Substructure (I → B) :=
    { carrier := Set.range f
      fun_mem := fun {n} ω xs hxs ↦ by
        let is : Fin n → ι := fun m ↦ Classical.choose (hxs m)
        have his : ∀ m, f (is m) = xs m := fun m ↦ Classical.choose_spec (hxs m)
        obtain ⟨h, hfh, _⟩ := hclosed ω is
        refine ⟨h, funext fun v ↦ ?_⟩
        rw [hfh v, pi_funMap_apply]
        congr 1; funext m; exact congrFun (his m) v }
  let φ : S →[L] A :=
    { toFun := fun x ↦ q (Classical.choose x.2)
      map_fun' := fun {n} ω xs ↦ by
        let is : Fin n → ι := fun m ↦ Classical.choose (xs m).2
        have his : ∀ m, f (is m) = (xs m).1 := fun m ↦ Classical.choose_spec (xs m).2
        obtain ⟨h, hfh, hqh⟩ := hclosed ω is
        let y : S := Structure.funMap ω xs
        let h' := Classical.choose y.2
        have hh' : f h' = (y : I → B) := Classical.choose_spec y.2
        have hcoe : (y : I → B) = Structure.funMap ω (fun m ↦ (xs m).1) := rfl
        have heq : f h' = f h := by
          funext v
          rw [congrFun hh' v, hcoe, pi_funMap_apply, hfh v]
          congr 1; funext m; exact (congrFun (his m) v).symm
        change q h' = Structure.funMap ω (fun m ↦ q (is m))
        rw [hf heq, hqh]
      map_rel' := fun r ↦ isEmptyElim r }
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨i, rfl⟩ := hq y
    refine ⟨⟨f i, i, rfl⟩, ?_⟩
    change q (Classical.choose (⟨i, rfl⟩ : f i ∈ Set.range f)) = q i
    exact congrArg q (hf (Classical.choose_spec (⟨i, rfl⟩ : f i ∈ Set.range f)))
  intro e he
  have hpow : e ∈ finEqTheory L (I → B) := by
    rw [mem_finEqTheory_iff]
    exact SatisfiesEquation.pi fun _ ↦ mem_finEqTheory_iff.mp he
  exact finEqTheory_subset_of_surjective φ hφ (finEqTheory_subset_of_embedding S.subtype hpow)

/-- **Finite Witness for Variety Membership**: under the hypotheses of
`finEqTheory_subset_of_finite_witness`, the universe-lifted structure `A` lies in `HSP(B)`. -/
theorem mem_classHSP_of_finite_witness [L.IsAlgebraic] {I : Type*} {A : Type w₃} {B : Type w₂}
    {ι : Type w₁} [L.Structure A] [L.Structure B]
    (f : ι → (I → B)) (hf : Function.Injective f)
    (q : ι → A) (hq : Function.Surjective q)
    (hclosed : ∀ {n : ℕ} (ω : L.Functions n) (is : Fin n → ι),
      ∃ h : ι, (∀ v : I, f h v = Structure.funMap ω (fun m ↦ f (is m) v)) ∧
        q h = Structure.funMap ω (fun m ↦ q (is m))) :
    Bundled.of (c := L.Structure) (ULift.{max u w₂ w₃} A) ∈
      classHSP ({Bundled.of (c := L.Structure) (ULift.{max u w₂ w₃} B)} :
        Set (Bundled.{max u w₂ w₃} L.Structure)) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{u, v, max w₂ w₃},
    mem_modelsFinEquations_iff, ← finEqTheory_eq_finEquationalTheory_singleton,
    finEqTheory_ulift]
  intro e he
  exact (Equiv.ulift L A).satisfiesEquation_iff.mpr
    (mem_finEqTheory_iff.mp (finEqTheory_subset_of_finite_witness f hf q hq hclosed he))

/-- If every entry of a closed injective witness table `f : ι → ((Fin k → B) → B)` is realized by a
`k`-ary term and the table contains the projections with matching `q`-values `a : Fin k → A`, then
`Set.range f` equals the `k`-generated substructure of `(Fin k → B) → B` and `q i = t.realize a`
whenever `f i` realizes `t`. -/
theorem range_eq_freeGenProd_of_finite_witness {A : Type w₃} {B : Type w₂} {ι : Type w₁}
    [L.Structure A] [L.Structure B] {k : ℕ} (a : Fin k → A)
    (f : ι → ((Fin k → B) → B)) (hf : Function.Injective f) (q : ι → A)
    (hgen : ∀ j : Fin k, ∃ i, f i = (fun v ↦ v j) ∧ q i = a j)
    (hclosed : ∀ {n : ℕ} (ω : L.Functions n) (is : Fin n → ι),
      ∃ h : ι, (∀ v : Fin k → B, f h v = Structure.funMap ω (fun m ↦ f (is m) v)) ∧
        q h = Structure.funMap ω (fun m ↦ q (is m)))
    (hterm : ∀ i : ι, ∃ t : L.Term (Fin k), f i = fun v ↦ t.realize v) :
    (Set.range f : Set ((Fin k → B) → B)) =
        (Substructure.closure L (Set.range fun (j : Fin k) (v : Fin k → B) ↦ v j) :
          Set ((Fin k → B) → B)) ∧
      ∀ (i : ι) (t : L.Term (Fin k)), f i = (fun v ↦ t.realize v) → q i = t.realize a := by
  have hreal : ∀ (t : L.Term (Fin k)) (v : Fin k → B),
      t.realize (fun (j : Fin k) (w : Fin k → B) ↦ w j) v = t.realize v := by
    intro t v
    induction t with
    | var j => rfl
    | func ω ts ih =>
      rw [Term.realize_func, pi_funMap_apply, Term.realize_func]
      congr 1; funext m; exact ih m
  have hex : ∀ t : L.Term (Fin k), ∃ i : ι, f i = (fun v ↦ t.realize v) ∧ q i = t.realize a := by
    intro t
    induction t with
    | var j => exact hgen j
    | func ω ts ih =>
      choose is hfis hqis using ih
      obtain ⟨h, hfh, hqh⟩ := hclosed ω is
      refine ⟨h, funext fun v ↦ ?_, ?_⟩
      · rw [hfh v, Term.realize_func]; congr 1; funext m; exact congrFun (hfis m) v
      · rw [hqh, Term.realize_func]; congr 1; funext m; exact hqis m
  refine ⟨Set.Subset.antisymm ?_ ?_, fun i t hfit ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := hterm i
    rw [SetLike.mem_coe, Substructure.mem_closure_range_iff_exists_term_realize]
    exact ⟨t, funext fun v ↦ by rw [hreal t v, ← congrFun ht v]⟩
  · intro g hg
    rw [SetLike.mem_coe, Substructure.mem_closure_range_iff_exists_term_realize] at hg
    obtain ⟨t, rfl⟩ := hg
    obtain ⟨i, hfi, _⟩ := hex t
    exact ⟨i, funext fun v ↦ by rw [congrFun hfi v, hreal t v]⟩
  · obtain ⟨i', hfi', hqi'⟩ := hex t
    have : i = i' := hf (hfit.trans hfi'.symm)
    exact this ▸ hqi'

end FiniteWitness

/-! ### Mutual Term Interpretations and Binary Term Expansions -/

section TermInterpretation

private lemma Term.subst_func_eq {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) (ρ : α → L.Term β) :
    (Term.func f ts).subst ρ = Term.func f (fun j ↦ (ts j).subst ρ) := rfl

/-- Syntactic translation of `L₁`-terms into `L₂`-terms along a family of defining `L₂`-terms
`σ : ∀ {n}, L₁.Functions n → L₂.Term (Fin n)`. -/
@[expose] def Term.translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α : Type*} :
    L₁.Term α → L₂.Term α
  | .var a => .var a
  | .func f ts => (σ f).subst fun j ↦ (ts j).translate σ

/-- Definitional equality for `Term.translate`. -/
theorem Term.translate_def {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α : Type*} (t : L₁.Term α) :
    t.translate σ = match t with
      | .var a => .var a
      | .func f ts => (σ f).subst fun j ↦ (ts j).translate σ := by
  cases t <;> rfl

/-- Translation of a variable term is the same variable. -/
@[simp, grind =] theorem Term.translate_var {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α : Type*} (a : α) :
    (Term.var a : L₁.Term α).translate σ = Term.var a := rfl

/-- Translation of a function application substitutes the translated arguments into `σ f`. -/
@[simp, grind =] theorem Term.translate_func {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α : Type*} {n : ℕ}
    (f : L₁.Functions n) (ts : Fin n → L₁.Term α) :
    (Term.func f ts).translate σ = (σ f).subst fun j ↦ (ts j).translate σ := rfl

/-- Semantic soundness of `Term.translate`: if each `σ f` realizes `funMap f` on `M`, then
`(t.translate σ).realize v = t.realize v` for every term `t` and valuation `v`. -/
theorem Term.realize_translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    {M : Type w} [L₁.Structure M] {s₂ : L₂.Structure M}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n))
    (hσ : ∀ {n : ℕ} (f : L₁.Functions n) (x : Fin n → M),
      @Term.realize L₂ M s₂ (Fin n) x (σ f) = Structure.funMap f x)
    {α : Type*} (t : L₁.Term α) (v : α → M) :
    @Term.realize L₂ M s₂ α v (t.translate σ) = t.realize v := by
  let _ := s₂
  induction t with
  | var a => rfl
  | func f ts ih =>
    rw [Term.translate_func, Term.realize_subst, hσ, Term.realize_func]
    congr 1; funext j; exact ih j

/-- Term translation commutes with simultaneous term substitution. -/
theorem Term.subst_translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α β : Type*}
    (t : L₁.Term α) (ρ : α → L₁.Term β) :
    (t.subst ρ).translate σ = (t.translate σ).subst fun a ↦ (ρ a).translate σ := by
  induction t with
  | var a => simp
  | func f ts ih =>
    simp only [Term.subst_func_eq, Term.translate_func, Term.subst_subst]
    congr 1; funext j; exact ih j

/-- Term translation commutes with variable relabelling. -/
theorem Term.relabel_translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) {α β : Type*}
    (t : L₁.Term α) (g : α → β) :
    (t.relabel g).translate σ = (t.translate σ).relabel g := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst, Term.subst_translate]
  rfl

/-- Translation of a finitary `L₁`-equation into an `L₂`-equation along `σ`. -/
@[expose] def FinEquation.translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) (e : L₁.FinEquation) :
    L₂.FinEquation :=
  ⟨e.1, e.2.1.translate σ, e.2.2.translate σ⟩

/-- Definitional equality for `FinEquation.translate`. -/
theorem FinEquation.translate_def {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) (e : L₁.FinEquation) :
    FinEquation.translate σ e = ⟨e.1, e.2.1.translate σ, e.2.2.translate σ⟩ := rfl

/-- Arity of a translated finitary equation. -/
@[simp, grind =] theorem FinEquation.translate_fst {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) (e : L₁.FinEquation) :
    (FinEquation.translate σ e).1 = e.1 := rfl

/-- Term pair of a translated finitary equation. -/
@[simp, grind =] theorem FinEquation.translate_snd {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n)) (e : L₁.FinEquation) :
    (FinEquation.translate σ e).2 = (e.2.1.translate σ, e.2.2.translate σ) := rfl

/-- **Derivation Transfer**: equational derivations in `L₁` translate to equational derivations in
`L₂` whenever `E₂` derives the `σ`-translation of every axiom in `E₁`. -/
theorem Derives.translate {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n))
    {E₁ : Set L₁.FinEquation} {E₂ : Set L₂.FinEquation}
    (hE : ∀ e ∈ E₁, Derives E₂ (e.2.1.translate σ) (e.2.2.translate σ))
    {α : Type*} {t₁ t₂ : L₁.Term α} (h : Derives E₁ t₁ t₂) :
    Derives E₂ (t₁.translate σ) (t₂.translate σ) := by
  induction h with
  | of_mem he ρ =>
    rw [Term.subst_translate, Term.subst_translate]
    exact (hE _ he).subst fun j ↦ (ρ j).translate σ
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih =>
    simp only [Term.translate_func]
    exact Derives.subst_congr ih (σ f)

/-- **Finite-Basis Transfer Along Mutual Term Interpretations**: if `L₁` has finitely many
function symbols and two structures on the same carrier `M` are mutually term-definable via `σ`
and `τ`, then finite basability of `M` in `L₂` implies finite basability of `M` in `L₁`. -/
theorem isFinitelyBased_of_term_interpretation {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    [Finite (Σ n, L₁.Functions n)] {M : Type w} [L₁.Structure M] (s₂ : L₂.Structure M)
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n))
    (hσ : ∀ {n : ℕ} (f : L₁.Functions n) (x : Fin n → M),
      @Term.realize L₂ M s₂ (Fin n) x (σ f) = Structure.funMap f x)
    (τ : ∀ {n : ℕ}, L₂.Functions n → L₁.Term (Fin n))
    (hτ : ∀ {n : ℕ} (g : L₂.Functions n) (x : Fin n → M),
      (τ g).realize x = @Structure.funMap L₂ M s₂ n g x)
    (hfb : @IsFinitelyBased L₂ M s₂) :
    IsFinitelyBased L₁ M := by
  let _ := s₂
  obtain ⟨F₂, hF₂⟩ := isFinitelyBasedTheory_iff.mp (isFinitelyBased_iff.mp hfb)
  let roundTrip : Set L₁.FinEquation :=
    Set.range fun p : Σ n, L₁.Functions n ↦
      (⟨p.1, (σ p.2).translate τ, Term.func p.2 Term.var⟩ : L₁.FinEquation)
  let E₁ : Set L₁.FinEquation := (FinEquation.translate τ '' (F₂ : Set L₂.FinEquation)) ∪ roundTrip
  have hE₁fin : E₁.Finite :=
    ((F₂.finite_toSet.image (FinEquation.translate τ)).union (Set.finite_range _))
  have hsub : E₁ ⊆ finEqTheory L₁ M := by
    rintro e (⟨e₂, he₂, rfl⟩ | ⟨⟨n, f⟩, rfl⟩)
    · rw [FinEquation.translate_def, mem_finEqTheory_iff]
      intro v
      rw [Term.realize_translate τ hτ, Term.realize_translate τ hτ]
      exact (mem_finEqTheory_iff.mp (hF₂.1 he₂)) v
    · intro v
      change ((σ f).translate τ).realize v = (Term.func f Term.var).realize v
      rw [Term.realize_translate τ hτ, hσ, Term.realize_func]
      rfl
  have hrt : ∀ {n : ℕ} (t : L₁.Term (Fin n)), Derives E₁ ((t.translate σ).translate τ) t := by
    intro n t
    induction t with
    | var a => exact .refl _
    | func f ts ih =>
      rw [Term.translate_func, Term.subst_translate]
      have hmem : (⟨_, (σ f).translate τ, Term.func f Term.var⟩ : L₁.FinEquation) ∈ E₁ :=
        Or.inr ⟨⟨_, f⟩, rfl⟩
      have h1 : Derives E₁ (((σ f).translate τ).subst fun j ↦ ((ts j).translate σ).translate τ)
          ((Term.func f Term.var).subst fun j ↦ ((ts j).translate σ).translate τ) :=
        Derives.of_mem hmem _
      have h2 : (Term.func f Term.var).subst (fun j ↦ ((ts j).translate σ).translate τ) =
          Term.func f (fun j ↦ ((ts j).translate σ).translate τ) := by
        simp
      rw [h2] at h1
      exact h1.trans (Derives.func f ih)
  have hbasis : IsBasisFor E₁ (finEqTheory L₁ M) := by
    refine ⟨hsub, fun ⟨n, s, t⟩ hst ↦ ?_⟩
    have hst₂ : (⟨n, s.translate σ, t.translate σ⟩ : L₂.FinEquation) ∈ finEqTheory L₂ M := by
      intro v
      rw [Term.realize_translate σ hσ, Term.realize_translate σ hσ]
      exact (mem_finEqTheory_iff.mp hst) v
    have hd₂ : Derives (F₂ : Set L₂.FinEquation) (s.translate σ) (t.translate σ) :=
      hF₂.2 _ hst₂
    have hd₁ : Derives E₁ ((s.translate σ).translate τ) ((t.translate σ).translate τ) :=
      hd₂.translate τ fun e₂ he₂ ↦ by
        have hmem :
            (⟨e₂.1, e₂.2.1.translate τ, e₂.2.2.translate τ⟩ : L₁.FinEquation) ∈ E₁ :=
          Or.inl ⟨e₂, he₂, rfl⟩
        exact Derives.of_mem_self hmem
    exact (hrt s).symm.trans (hd₁.trans (hrt t))
  exact isFinitelyBased_iff.mpr (hbasis.isFinitelyBasedTheory hE₁fin)

/-- **Equivalence of Finite Basability Under Mutual Term Interpretations**: if both `L₁` and `L₂`
have finitely many function symbols and are mutually term-interpretable on `M`, then `M` is
finitely based in `L₁` if and only if it is finitely based in `L₂`. -/
theorem isFinitelyBased_iff_of_mutual_interpretations {L₁ : Language.{u, v}}
    {L₂ : Language.{u', v'}} [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₂.Functions n)]
    {M : Type w} [s₁ : L₁.Structure M] (s₂ : L₂.Structure M)
    (σ : ∀ {n : ℕ}, L₁.Functions n → L₂.Term (Fin n))
    (hσ : ∀ {n : ℕ} (f : L₁.Functions n) (x : Fin n → M),
      @Term.realize L₂ M s₂ (Fin n) x (σ f) = Structure.funMap f x)
    (τ : ∀ {n : ℕ}, L₂.Functions n → L₁.Term (Fin n))
    (hτ : ∀ {n : ℕ} (g : L₂.Functions n) (x : Fin n → M),
      (τ g).realize x = @Structure.funMap L₂ M s₂ n g x) :
    IsFinitelyBased L₁ M ↔ @IsFinitelyBased L₂ M s₂ :=
  ⟨fun h ↦ @isFinitelyBased_of_term_interpretation L₂ L₁ _ M s₂ s₁ τ hτ σ hσ h,
   isFinitelyBased_of_term_interpretation s₂ σ hσ τ hτ⟩

/-- Function symbols of the purely algebraic language with two binary operations. -/
inductive TwoBinOpFunc : ℕ → Type
  /-- First binary operation symbol. -/
  | leftOp : TwoBinOpFunc 2
  /-- Second binary operation symbol. -/
  | rightOp : TwoBinOpFunc 2
  deriving DecidableEq

/-- Algebraic first-order language with two binary function symbols `leftOp` and `rightOp`. -/
@[expose] def twoBinLanguage : Language.{0, 0} where
  Functions := TwoBinOpFunc
  Relations _ := Empty

/-- `twoBinLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicTwoBinLanguage : twoBinLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- `twoBinLanguage` has finitely many function symbols across all arities. -/
instance instFiniteTwoBinLanguageFunctions : Finite (Σ n, twoBinLanguage.Functions n) := by
  refine Finite.of_injective
    (f := fun p : Σ n, twoBinLanguage.Functions n ↦ match p with
      | ⟨2, .leftOp⟩ => false
      | ⟨2, .rightOp⟩ => true) ?_
  rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ h <;> simp_all

/-- Definitional equality for the function symbols of `twoBinLanguage`. -/
theorem twoBinLanguage_functions_def (n : ℕ) :
    twoBinLanguage.Functions n = TwoBinOpFunc n := rfl

/-- Left binary function symbol of `twoBinLanguage`. -/
@[expose] def twoBinLeftOp : twoBinLanguage.Functions 2 := TwoBinOpFunc.leftOp

/-- Right binary function symbol of `twoBinLanguage`. -/
@[expose] def twoBinRightOp : twoBinLanguage.Functions 2 := TwoBinOpFunc.rightOp

/-- Binary term `leftOp(t₁, t₂)` in `twoBinLanguage`. -/
@[expose] def leftOpTerm {α : Type*}
    (t₁ t₂ : twoBinLanguage.Term α) : twoBinLanguage.Term α :=
  Term.func twoBinLeftOp ![t₁, t₂]

/-- Definitional equality for `leftOpTerm`. -/
theorem leftOpTerm_def {α : Type*} (t₁ t₂ : twoBinLanguage.Term α) :
    leftOpTerm t₁ t₂ = Term.func twoBinLeftOp ![t₁, t₂] := rfl

/-- Realization of `leftOpTerm t₁ t₂`. -/
@[simp, grind =] theorem leftOpTerm_realize {M : Type w} [twoBinLanguage.Structure M]
    {α : Type*} (t₁ t₂ : twoBinLanguage.Term α) (v : α → M) :
    (leftOpTerm t₁ t₂).realize v =
      Structure.funMap twoBinLeftOp ![t₁.realize v, t₂.realize v] := by
  rw [leftOpTerm_def, Term.realize_func]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- Substitution into `leftOpTerm t₁ t₂`. -/
@[simp, grind =] theorem leftOpTerm_subst {α β : Type*} (t₁ t₂ : twoBinLanguage.Term α)
    (ρ : α → twoBinLanguage.Term β) :
    (leftOpTerm t₁ t₂).subst ρ = leftOpTerm (t₁.subst ρ) (t₂.subst ρ) := by
  rw [leftOpTerm_def, leftOpTerm_def, Term.subst_func_eq]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- Binary term `rightOp(t₁, t₂)` in `twoBinLanguage`. -/
@[expose] def rightOpTerm {α : Type*}
    (t₁ t₂ : twoBinLanguage.Term α) : twoBinLanguage.Term α :=
  Term.func twoBinRightOp ![t₁, t₂]

/-- Definitional equality for `rightOpTerm`. -/
theorem rightOpTerm_def {α : Type*} (t₁ t₂ : twoBinLanguage.Term α) :
    rightOpTerm t₁ t₂ = Term.func twoBinRightOp ![t₁, t₂] := rfl

/-- Realization of `rightOpTerm t₁ t₂`. -/
@[simp, grind =] theorem rightOpTerm_realize {M : Type w} [twoBinLanguage.Structure M]
    {α : Type*} (t₁ t₂ : twoBinLanguage.Term α) (v : α → M) :
    (rightOpTerm t₁ t₂).realize v =
      Structure.funMap twoBinRightOp ![t₁.realize v, t₂.realize v] := by
  rw [rightOpTerm_def, Term.realize_func]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- Substitution into `rightOpTerm t₁ t₂`. -/
@[simp, grind =] theorem rightOpTerm_subst {α β : Type*} (t₁ t₂ : twoBinLanguage.Term α)
    (ρ : α → twoBinLanguage.Term β) :
    (rightOpTerm t₁ t₂).subst ρ = rightOpTerm (t₁.subst ρ) (t₂.subst ρ) := by
  rw [rightOpTerm_def, rightOpTerm_def, Term.subst_func_eq]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- The `binLanguage`-reduct of a `twoBinLanguage`-structure along `twoBinLeftOp`. -/
@[expose, instance_reducible] def twoBinLeftStructure (M : Type w) [twoBinLanguage.Structure M] :
    binLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => Structure.funMap twoBinLeftOp x
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of `binOp` in `twoBinLeftStructure M`. -/
@[simp, grind =] theorem twoBinLeftStructure_funMap_binOp {M : Type w}
    [twoBinLanguage.Structure M] (x : Fin 2 → M) :
    @Structure.funMap binLanguage M (twoBinLeftStructure M) 2 binOp x =
      Structure.funMap twoBinLeftOp x := rfl

/-- The `binLanguage`-reduct of a `twoBinLanguage`-structure along `twoBinRightOp`. -/
@[expose, instance_reducible] def twoBinRightStructure (M : Type w) [twoBinLanguage.Structure M] :
    binLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => Structure.funMap twoBinRightOp x
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of `binOp` in `twoBinRightStructure M`. -/
@[simp, grind =] theorem twoBinRightStructure_funMap_binOp {M : Type w}
    [twoBinLanguage.Structure M] (x : Fin 2 → M) :
    @Structure.funMap binLanguage M (twoBinRightStructure M) 2 binOp x =
      Structure.funMap twoBinRightOp x := rfl

private lemma binLanguage_ne_two_empty : ∀ n : ℕ, n ≠ 2 → IsEmpty (binLanguage.Functions n) := by
  intro n hn
  match n with
  | 0 | 1 | _ + 3 => exact inferInstanceAs (IsEmpty Empty)
  | 2 => exact absurd rfl hn

private def binToLeftTerm : ∀ {n : ℕ}, binLanguage.Functions n → twoBinLanguage.Term (Fin n)
  | 2, _ => leftOpTerm (.var 0) (.var 1)
  | 0, f | 1, f | _ + 3, f => Empty.elim f

private def binToRightTerm : ∀ {n : ℕ}, binLanguage.Functions n → twoBinLanguage.Term (Fin n)
  | 2, _ => rightOpTerm (.var 0) (.var 1)
  | 0, f | 1, f | _ + 3, f => Empty.elim f

private lemma binToLeftTerm_realize {M : Type w} [twoBinLanguage.Structure M]
    (sBin : binLanguage.Structure M)
    (hleft : ∀ x : Fin 2 → M,
      @Structure.funMap binLanguage M sBin 2 binOp x = Structure.funMap twoBinLeftOp x) :
    ∀ {n : ℕ} (g : binLanguage.Functions n) (x : Fin n → M),
      (binToLeftTerm g).realize x = @Structure.funMap binLanguage M sBin n g x := by
  let _ := sBin
  intro n g x
  obtain rfl : n = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty n hn).elim g
  obtain rfl : g = binOp := by cases g; rfl
  change (leftOpTerm (.var 0) (.var 1)).realize x = Structure.funMap (L := binLanguage) binOp x
  rw [leftOpTerm_realize, hleft x]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

private lemma binToRightTerm_realize {M : Type w} [twoBinLanguage.Structure M]
    (sBin : binLanguage.Structure M)
    (hright : ∀ x : Fin 2 → M,
      @Structure.funMap binLanguage M sBin 2 binOp x = Structure.funMap twoBinRightOp x) :
    ∀ {n : ℕ} (g : binLanguage.Functions n) (x : Fin n → M),
      (binToRightTerm g).realize x = @Structure.funMap binLanguage M sBin n g x := by
  let _ := sBin
  intro n g x
  obtain rfl : n = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty n hn).elim g
  obtain rfl : g = binOp := by cases g; rfl
  change (rightOpTerm (.var 0) (.var 1)).realize x = Structure.funMap (L := binLanguage) binOp x
  rw [rightOpTerm_realize, hright x]
  congr 1; funext i; match i with | 0 => rfl | 1 => rfl

/-- If `rightOp` on `M` is realized by a binary term `p` in `leftOp`, and the `leftOp`-reduct of
`M` is finitely based in `binLanguage`, then `M` is finitely based in `twoBinLanguage`. -/
theorem isFinitelyBased_of_twoBin_left_term {M : Type w}
    [twoBinLanguage.Structure M] (sBin : binLanguage.Structure M)
    (hleft : ∀ x : Fin 2 → M,
      @Structure.funMap binLanguage M sBin 2 binOp x = Structure.funMap twoBinLeftOp x)
    (p : binLanguage.Term (Fin 2))
    (hright : ∀ x : Fin 2 → M,
      @Term.realize binLanguage M sBin (Fin 2) x p = Structure.funMap twoBinRightOp x)
    (hfb : @IsFinitelyBased binLanguage M sBin) :
    IsFinitelyBased twoBinLanguage M := by
  let _ := sBin
  let σ : ∀ {n : ℕ}, twoBinLanguage.Functions n → binLanguage.Term (Fin n)
    | _, .leftOp => Term.func binOp ![.var 0, .var 1]
    | _, .rightOp => p
  refine isFinitelyBased_of_term_interpretation sBin σ ?_ binToLeftTerm
    (binToLeftTerm_realize sBin hleft) hfb
  intro n f x
  cases f with
  | leftOp =>
    change (Term.func binOp ![.var 0, .var 1]).realize x = Structure.funMap twoBinLeftOp x
    rw [Term.realize_func, ← hleft]
    congr 1; funext i; match i with | 0 => rfl | 1 => rfl
  | rightOp => exact hright x

/-- If `leftOp` on `M` is realized by a binary term `p` in `rightOp`, and the `rightOp`-reduct of
`M` is finitely based in `binLanguage`, then `M` is finitely based in `twoBinLanguage`. -/
theorem isFinitelyBased_of_twoBin_right_term {M : Type w}
    [twoBinLanguage.Structure M] (sBin : binLanguage.Structure M)
    (hright : ∀ x : Fin 2 → M,
      @Structure.funMap binLanguage M sBin 2 binOp x = Structure.funMap twoBinRightOp x)
    (p : binLanguage.Term (Fin 2))
    (hleft : ∀ x : Fin 2 → M,
      @Term.realize binLanguage M sBin (Fin 2) x p = Structure.funMap twoBinLeftOp x)
    (hfb : @IsFinitelyBased binLanguage M sBin) :
    IsFinitelyBased twoBinLanguage M := by
  let _ := sBin
  let σ : ∀ {n : ℕ}, twoBinLanguage.Functions n → binLanguage.Term (Fin n)
    | _, .leftOp => p
    | _, .rightOp => Term.func binOp ![.var 0, .var 1]
  refine isFinitelyBased_of_term_interpretation sBin σ ?_ binToRightTerm
    (binToRightTerm_realize sBin hright) hfb
  intro n f x
  cases f with
  | leftOp => exact hleft x
  | rightOp =>
    change (Term.func binOp ![.var 0, .var 1]).realize x = Structure.funMap twoBinRightOp x
    rw [Term.realize_func, ← hright]
    congr 1; funext i; match i with | 0 => rfl | 1 => rfl

end TermInterpretation

/-! ### Absorbing Constant Binary Operation -/

section AbsorbingConstant

private lemma isEmpty_twoBinLanguage_term_finZero : IsEmpty (twoBinLanguage.Term (Fin 0)) := by
  refine ⟨fun t ↦ ?_⟩
  induction t with
  | var i => exact i.elim0
  | func f ts ih => cases f <;> exact ih 0

/-- **Finite Basability Under an Absorbing Constant Binary Operation**: if `M` is a
`twoBinLanguage`-structure whose `leftOp`-reduct is finitely based in `binLanguage` and whose
`rightOp` is identically equal to an element `z : M` that is two-sided absorbing for `leftOp`, then
`M` is finitely based in `twoBinLanguage`. -/
theorem isFinitelyBased_of_absorbing_const_binOp {M : Type w}
    [twoBinLanguage.Structure M] (sBin : binLanguage.Structure M)
    (hleft : ∀ x : Fin 2 → M,
      @Structure.funMap binLanguage M sBin 2 binOp x = Structure.funMap twoBinLeftOp x)
    (z : M)
    (hright : ∀ x y : M, Structure.funMap twoBinRightOp ![x, y] = z)
    (habs : ∀ x : M,
      Structure.funMap twoBinLeftOp ![x, z] = z ∧
        Structure.funMap twoBinLeftOp ![z, x] = z)
    (hfb : @IsFinitelyBased binLanguage M sBin) :
    IsFinitelyBased twoBinLanguage M := by
  let _ := sBin
  obtain ⟨F, hF⟩ := isFinitelyBasedTheory_iff.mp (isFinitelyBased_iff.mp hfb)
  let eConst : twoBinLanguage.FinEquation :=
    ⟨3, rightOpTerm (.var 0) (.var 1), rightOpTerm (.var 2) (.var 2)⟩
  let eAbsR : twoBinLanguage.FinEquation :=
    ⟨2, leftOpTerm (.var 0) (rightOpTerm (.var 1) (.var 1)), rightOpTerm (.var 1) (.var 1)⟩
  let eAbsL : twoBinLanguage.FinEquation :=
    ⟨2, leftOpTerm (rightOpTerm (.var 1) (.var 1)) (.var 0), rightOpTerm (.var 1) (.var 1)⟩
  let E : Set twoBinLanguage.FinEquation :=
    (FinEquation.translate binToLeftTerm '' (F : Set binLanguage.FinEquation)) ∪
      {eConst, eAbsR, eAbsL}
  have hEfin : E.Finite :=
    (F.finite_toSet.image (FinEquation.translate binToLeftTerm)).union
      ((Set.finite_singleton _).insert _ |>.insert _)
  have hsub : E ⊆ finEqTheory twoBinLanguage M := by
    rintro e (⟨e₀, he₀, rfl⟩ | he)
    · rw [FinEquation.translate_def, mem_finEqTheory_iff]
      intro v
      rw [Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft),
        Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft)]
      exact (mem_finEqTheory_iff.mp (hF.1 he₀)) v
    · rcases he with rfl | rfl | rfl <;> intro v
      · change (rightOpTerm (.var 0) (.var 1)).realize v = (rightOpTerm (.var 2) (.var 2)).realize v
        rw [rightOpTerm_realize, rightOpTerm_realize, hright, hright]
      · change (leftOpTerm (.var 0) (rightOpTerm (.var 1) (.var 1))).realize v =
          (rightOpTerm (.var 1) (.var 1)).realize v
        rw [leftOpTerm_realize, rightOpTerm_realize, hright, Term.realize_var]
        exact (habs (v 0)).1
      · change (leftOpTerm (rightOpTerm (.var 1) (.var 1)) (.var 0)).realize v =
          (rightOpTerm (.var 1) (.var 1)).realize v
        rw [leftOpTerm_realize, rightOpTerm_realize, hright, Term.realize_var]
        exact (habs (v 0)).2
  have hdich : ∀ {m : ℕ} (t : twoBinLanguage.Term (Fin (m + 1))),
      (∃ u : binLanguage.Term (Fin (m + 1)), t = u.translate binToLeftTerm) ∨
        Derives E t (rightOpTerm (.var 0) (.var 0)) := by
    intro m t
    induction t with
    | var a => exact Or.inl ⟨.var a, rfl⟩
    | func f ts ih =>
      cases f with
      | rightOp =>
        right
        have ht : Term.func TwoBinOpFunc.rightOp ts = rightOpTerm (ts 0) (ts 1) := by
          change Term.func twoBinRightOp ts = rightOpTerm (ts 0) (ts 1)
          rw [rightOpTerm_def]; congr 1; funext i; match i with | 0 => rfl | 1 => rfl
        rw [ht]
        have hmem : (⟨3, rightOpTerm (.var 0) (.var 1),
            rightOpTerm (.var 2) (.var 2)⟩ : twoBinLanguage.FinEquation) ∈ E :=
          Or.inr (Or.inl rfl)
        have hstep := Derives.of_mem hmem ![ts 0, ts 1, .var 0]
        simpa using hstep
      | leftOp =>
        have ht : Term.func TwoBinOpFunc.leftOp ts = leftOpTerm (ts 0) (ts 1) := by
          change Term.func twoBinLeftOp ts = leftOpTerm (ts 0) (ts 1)
          rw [leftOpTerm_def]; congr 1; funext i; match i with | 0 => rfl | 1 => rfl
        rw [ht]
        rcases ih 0 with ⟨u₀, hu₀⟩ | h0
        · rcases ih 1 with ⟨u₁, hu₁⟩ | h1
          · left
            refine ⟨Term.func binOp ![u₀, u₁], ?_⟩
            rw [Term.translate_func]
            change leftOpTerm (ts 0) (ts 1) =
              (leftOpTerm (.var 0) (.var 1)).subst fun j ↦ ((![u₀, u₁] j).translate binToLeftTerm)
            rw [leftOpTerm_subst, hu₀, hu₁]; rfl
          · right
            have hcong : Derives E (leftOpTerm (ts 0) (ts 1))
                (leftOpTerm (ts 0) (rightOpTerm (.var 0) (.var 0))) := by
              rw [leftOpTerm_def, leftOpTerm_def]
              refine Derives.func twoBinLeftOp ?_
              intro i
              match i with
              | 0 => exact .refl _
              | 1 => exact h1
            have hmem : (⟨2, leftOpTerm (.var 0) (rightOpTerm (.var 1) (.var 1)),
                rightOpTerm (.var 1) (.var 1)⟩ : twoBinLanguage.FinEquation) ∈ E :=
              Or.inr (Or.inr (Or.inl rfl))
            have habs' := Derives.of_mem hmem ![ts 0, .var 0]
            exact hcong.trans (by simpa using habs')
        · right
          have hcong : Derives E (leftOpTerm (ts 0) (ts 1))
              (leftOpTerm (rightOpTerm (.var 0) (.var 0)) (ts 1)) := by
            rw [leftOpTerm_def, leftOpTerm_def]
            refine Derives.func twoBinLeftOp ?_
            intro i
            match i with
            | 0 => exact h0
            | 1 => exact .refl _
          have hmem : (⟨2, leftOpTerm (rightOpTerm (.var 1) (.var 1)) (.var 0),
              rightOpTerm (.var 1) (.var 1)⟩ : twoBinLanguage.FinEquation) ∈ E :=
            Or.inr (Or.inr (Or.inr rfl))
          have habs' := Derives.of_mem hmem ![ts 1, .var 0]
          exact hcong.trans (by simpa using habs')
  have hmixed : ∀ {m : ℕ} (u : binLanguage.Term (Fin (m + 1))),
      (∀ v : Fin (m + 1) → M, u.realize v = z) →
        Derives E (u.translate binToLeftTerm) (rightOpTerm (.var 0) (.var 0)) := by
    intro m u hu
    let u' : binLanguage.Term (Fin (m + 2)) := u.relabel Fin.castSucc
    let rhs : binLanguage.Term (Fin (m + 2)) := Term.func binOp ![u', .var (Fin.last (m + 1))]
    have hsat : (⟨m + 2, u', rhs⟩ : binLanguage.FinEquation) ∈ finEqTheory binLanguage M := by
      intro w
      have hu' : u'.realize w = z := by
        simpa [u', Term.realize_relabel] using hu (w ∘ Fin.castSucc)
      change u'.realize w = rhs.realize w
      have hrhs : rhs.realize w = Structure.funMap (L := binLanguage) binOp
          ![u'.realize w, w (Fin.last (m + 1))] := by
        rw [Term.realize_func]; congr 1; funext i; match i with | 0 => rfl | 1 => rfl
      rw [hrhs, hleft, hu', (habs _).2]
    have hdF : Derives (F : Set binLanguage.FinEquation) u' rhs := hF.2 _ hsat
    have hdE : Derives E (u'.translate binToLeftTerm) (rhs.translate binToLeftTerm) :=
      hdF.translate binToLeftTerm fun e₀ he₀ ↦ by
        have hmem : (⟨e₀.1, e₀.2.1.translate binToLeftTerm,
            e₀.2.2.translate binToLeftTerm⟩ : twoBinLanguage.FinEquation) ∈ E :=
          Or.inl ⟨e₀, he₀, rfl⟩
        exact Derives.of_mem_self hmem
    let zTerm : twoBinLanguage.Term (Fin (m + 1)) := rightOpTerm (.var 0) (.var 0)
    let ρ : Fin (m + 2) → twoBinLanguage.Term (Fin (m + 1)) := Fin.lastCases zTerm Term.var
    have hdSub := hdE.subst ρ
    have hlhs : (u'.translate binToLeftTerm).subst ρ = u.translate binToLeftTerm := by
      rw [show u' = u.relabel Fin.castSucc from rfl, Term.relabel_translate, Term.subst_relabel]
      have hcomp : ρ ∘ Fin.castSucc = Term.var := funext fun j ↦ by simp [ρ]
      rw [hcomp, Term.subst_var]
    have hrhs : (rhs.translate binToLeftTerm).subst ρ =
        leftOpTerm (u.translate binToLeftTerm) zTerm := by
      change ((leftOpTerm (.var 0) (.var 1)).subst fun j ↦
          ((![u', .var (Fin.last (m + 1))] j).translate binToLeftTerm)).subst ρ = _
      rw [leftOpTerm_subst, leftOpTerm_subst]
      change leftOpTerm ((u'.translate binToLeftTerm).subst ρ) (ρ (Fin.last (m + 1))) = _
      rw [hlhs]; simp [ρ]
    rw [hlhs, hrhs] at hdSub
    have hmem : (⟨2, leftOpTerm (.var 0) (rightOpTerm (.var 1) (.var 1)),
        rightOpTerm (.var 1) (.var 1)⟩ : twoBinLanguage.FinEquation) ∈ E :=
      Or.inr (Or.inr (Or.inl rfl))
    have habs' := Derives.of_mem hmem ![u.translate binToLeftTerm, .var 0]
    exact hdSub.trans (by simpa [zTerm] using habs')
  have hbasis : IsBasisFor E (finEqTheory twoBinLanguage M) := by
    refine ⟨hsub, fun ⟨n, s, t⟩ hst ↦ ?_⟩
    cases n with
    | zero => exact isEmpty_twoBinLanguage_term_finZero.elim s
    | succ m =>
      rcases hdich s with ⟨u₁, rfl⟩ | hs
      · rcases hdich t with ⟨u₂, rfl⟩ | ht
        · have hbin :
              (⟨m + 1, u₁, u₂⟩ : binLanguage.FinEquation) ∈ finEqTheory binLanguage M := by
            intro v
            rw [← Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft),
              ← Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft)]
            exact (mem_finEqTheory_iff.mp hst) v
          exact (hF.2 _ hbin).translate binToLeftTerm fun e₀ he₀ ↦ by
            have hmem : (⟨e₀.1, e₀.2.1.translate binToLeftTerm,
                e₀.2.2.translate binToLeftTerm⟩ : twoBinLanguage.FinEquation) ∈ E :=
              Or.inl ⟨e₀, he₀, rfl⟩
            exact Derives.of_mem_self hmem
        · have hu₁ : ∀ v : Fin (m + 1) → M, u₁.realize v = z := fun v ↦ by
            have h1 := (mem_finEqTheory_iff.mp hst) v
            have h2 := (ht.sound fun _ he ↦ mem_finEqTheory_iff.mp (hsub he)) v
            rw [← Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft), h1, h2,
              rightOpTerm_realize, hright]
          exact (hmixed u₁ hu₁).trans ht.symm
      · rcases hdich t with ⟨u₂, rfl⟩ | ht
        · have hu₂ : ∀ v : Fin (m + 1) → M, u₂.realize v = z := fun v ↦ by
            have h1 := (mem_finEqTheory_iff.mp hst) v
            have h2 := (hs.sound fun _ he ↦ mem_finEqTheory_iff.mp (hsub he)) v
            rw [← Term.realize_translate binToLeftTerm (binToLeftTerm_realize sBin hleft), ← h1, h2,
              rightOpTerm_realize, hright]
          exact hs.trans (hmixed u₂ hu₂).symm
        · exact hs.trans ht.symm
  exact isFinitelyBased_iff.mpr (hbasis.isFinitelyBasedTheory hEfin)

end AbsorbingConstant

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- **Positive separating witness**: `BoolAnd` and `BoolAnd × BoolAnd` share identical finitary
equational theories over `binLanguage`, witnessed by the two projections and the diagonal. -/
theorem finEqTheory_boolAnd_eq_prod :
    finEqTheory binLanguage BoolAnd = finEqTheory binLanguage (BoolAnd × BoolAnd) := by
  let f : PUnit.{1} → (BoolAnd →[binLanguage] BoolAnd × BoolAnd) :=
    fun _ ↦ (Embedding.diag binLanguage BoolAnd).toHom
  let g : Bool → (BoolAnd × BoolAnd →[binLanguage] BoolAnd) :=
    fun b ↦ bif b then Hom.fst binLanguage BoolAnd BoolAnd else Hom.snd binLanguage BoolAnd BoolAnd
  refine finEqTheory_eq_of_separating f ?_ g ?_
  · intro a₁ a₂ hne
    exact ⟨PUnit.unit, fun h ↦ hne (congrArg Prod.fst h)⟩
  · intro b₁ b₂ hne
    by_cases h1 : b₁.1 = b₂.1
    · exact ⟨false, fun h2 ↦ hne (Prod.ext h1 h2)⟩
    · exact ⟨true, h1⟩

/-- `twoBinLanguage`-structure on `BoolAnd` interpreting `leftOp` as Boolean conjunction `&&` and
`rightOp` as the absorbing constant `⟨false⟩`. -/
@[expose, instance_reducible] def boolAndAbsorbingStructure : twoBinLanguage.Structure BoolAnd where
  funMap {_n} f x := match f with
    | .leftOp => ⟨(x 0).toBool && (x 1).toBool⟩
    | .rightOp => ⟨false⟩
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of `twoBinLeftOp` in `boolAndAbsorbingStructure`. -/
@[simp, grind =] theorem boolAndAbsorbingStructure_leftOp (x : Fin 2 → BoolAnd) :
    @Structure.funMap twoBinLanguage BoolAnd boolAndAbsorbingStructure 2 twoBinLeftOp x =
      ⟨(x 0).toBool && (x 1).toBool⟩ := rfl

/-- Evaluation of `twoBinRightOp` in `boolAndAbsorbingStructure`. -/
@[simp, grind =] theorem boolAndAbsorbingStructure_rightOp (x : Fin 2 → BoolAnd) :
    @Structure.funMap twoBinLanguage BoolAnd boolAndAbsorbingStructure 2 twoBinRightOp x =
      ⟨false⟩ := rfl

/-- **Positive absorbing-constant witness**: expanding `BoolAnd` (with conjunction `&&`) by the
absorbing constant binary operation `⟨false⟩` is finitely based in `twoBinLanguage`. -/
theorem isFinitelyBased_boolAnd_absorbing_const :
    let _ := boolAndAbsorbingStructure
    IsFinitelyBased twoBinLanguage BoolAnd := by
  let _ := boolAndAbsorbingStructure
  refine isFinitelyBased_of_absorbing_const_binOp inferInstance (fun _ ↦ rfl) (⟨false⟩ : BoolAnd)
    (fun _ _ ↦ rfl) (fun x ↦ ?_) isFinitelyBased_boolAnd
  constructor <;> ext <;> simp

/-- **Negative non-separating witness**: a single surjective homomorphism `A →[binLanguage] B`
without separation need not preserve the finitary equational theory (`Id(A) ≠ Id(B)`). -/
theorem exists_surjective_hom_finEqTheory_ne :
    ∃ (A B : Type) (_ : binLanguage.Structure A) (_ : binLanguage.Structure B)
      (f : A →[binLanguage] B),
      Function.Surjective f ∧ finEqTheory binLanguage A ≠ finEqTheory binLanguage B := by
  refine ⟨BoolAnd, PUnit, inferInstance, inferInstance,
    Hom.terminal binLanguage BoolAnd, fun _ ↦ ⟨⟨false⟩, rfl⟩, fun h ↦ ?_⟩
  have hmem :
      (⟨2, .var 0, .var 1⟩ : binLanguage.FinEquation) ∈ finEqTheory binLanguage BoolAnd := by
    rw [h, finEqTheory_punit]; trivial
  have hft : (⟨false⟩ : BoolAnd) = ⟨true⟩ :=
    (mem_finEqTheory_iff.mp hmem) ![⟨false⟩, ⟨true⟩]
  exact Bool.false_ne_true (congrArg BoolAnd.toBool hft)

end Witnesses

end FirstOrder.Language
