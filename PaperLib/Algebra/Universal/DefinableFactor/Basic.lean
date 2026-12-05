module

public import PaperLib.Algebra.Universal.FactorCongruence
public import PaperLib.ModelTheory.Semantics.Preservation

/-!
# Central Elements, Definable Factor Congruences, and Surjective-Preserved Compactness

Central elements (`IsLambdaCentralElement`, `IsCentralElement`), first-order definable factor
congruences (`DefinesFactorCongruences`, `DefinesClosedFactorCongruences`,
`HasDefinableFactorCongruences`, `HasClosedDefinableFactorCongruences`), surjective-homomorphism
preservation (`Formula.IsSurjectiveHomPreserved`), the Sánchez Terraf–Vaggione compactness theorem
(`HasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass`), and concrete
witnesses on `mulZeroOneVariety`, `ℤ × ℤ`, and `Set.univ`.

## Main declarations

- `prodTuple`, `evalUnaryTuple`, `evalClosedTuple`, `closedToUnaryTuple`, `substClosedTuple`,
  `dfcValuation`, `uliftPUnitStructure`, `Equiv.prodULiftPUnit`,
  `IsEquationalVariety.uliftPUnit_mem`, `IsEquationalVariety.equiv_mem`,
  `IsEquationalVariety.freeAlgebra_mem`.
- `IsLambdaCentralElement`, `IsCentralElement`, `DefinesFactorCongruences`,
  `DefinesClosedFactorCongruences`, `HasDefinableFactorCongruences`,
  `HasClosedDefinableFactorCongruences`, `Formula.IsSurjectiveHomPreserved`,
  `DefinesSurjectivePreservedFactorCongruences`, `HasSurjectivePreservedFactorCongruences`,
  `DefinesClosedSurjectivePreservedFactorCongruences`,
  `HasClosedSurjectivePreservedFactorCongruences`, `DefinesPositiveFactorCongruences`,
  `HasPositiveDefinableFactorCongruences`, `DefinesClosedPositiveFactorCongruences`,
  `HasClosedPositiveDefinableFactorCongruences`.
- `isLambdaCentralElement_iff_exists_isFactorPair`, `isCentralElement_iff_exists_isFactorPair`,
  `DefinesFactorCongruences.isZeroOneTerms`, `DefinesFactorCongruences.realize_zero_iff`,
  `DefinesFactorCongruences.isFactorCongruence_iff_exists_isLambdaCentralElement`,
  `DefinesClosedFactorCongruences.isFactorCongruence_iff_exists_isCentralElement`,
  `DefinesSurjectivePreservedFactorCongruences.fstKer_eq_conGenSet`,
  `DefinesSurjectivePreservedFactorCongruences.sndKer_eq_conGenSet`,
  `HasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass`,
  `HasPositiveDefinableFactorCongruences.hasCompactFactorCongruencesClass`.
- `mulZeroOneDFCFormula`, `hasClosedPositiveDefinableFactorCongruences_mulZeroOneVariety`,
  `not_definesClosedFactorCongruences_bot_mulZeroOneVariety`,
  `isCentralElement_int_prod_one_zero`, `not_isCentralElement_int_prod_zero_two`,
  `not_hasDefinableFactorCongruences_univ`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Tuple Pairing, Term-Tuple Evaluation, Parameter Valuations, and Variety Helpers -/

section TupleAndValuations

section ProdTuple
variable {A : Type w} {B : Type w'} {l : ℕ}
/-- Coordinatewise pairing `i ↦ (a i, b i)` of two `l`-tuples `a : Fin l → A`, `b : Fin l → B`. -/
def prodTuple (a : Fin l → A) (b : Fin l → B) : Fin l → A × B := fun i ↦ (a i, b i)

/-- Definitional unfolding of `prodTuple a b`. -/
theorem prodTuple_def (a : Fin l → A) (b : Fin l → B) :
    prodTuple a b = fun i ↦ (a i, b i) := rfl

@[simp, grind =] theorem prodTuple_apply (a : Fin l → A) (b : Fin l → B) (i : Fin l) :
    prodTuple a b i = (a i, b i) := rfl

@[simp, grind =] theorem fst_comp_prodTuple (a : Fin l → A) (b : Fin l → B) :
    Prod.fst ∘ prodTuple a b = a := rfl

@[simp, grind =] theorem snd_comp_prodTuple (a : Fin l → A) (b : Fin l → B) :
    Prod.snd ∘ prodTuple a b = b := rfl

@[simp, grind =] theorem prodTuple_swap (a : Fin l → A) (b : Fin l → B) :
    Prod.swap ∘ prodTuple a b = prodTuple b a := rfl
end ProdTuple

section TermTuples
variable {L : Language.{u, v}} {A : Type w} [L.Structure A] {l : ℕ}
/-- Evaluate a tuple `t : Fin l → L.Term Unit` of unary `L`-terms at `a : A`. -/
def evalUnaryTuple (t : Fin l → L.Term Unit) (a : A) : Fin l → A :=
  fun i ↦ (t i).realize (fun _ ↦ a)

/-- Definitional unfolding of `evalUnaryTuple t a`. -/
theorem evalUnaryTuple_def (t : Fin l → L.Term Unit) (a : A) :
    evalUnaryTuple t a = fun i ↦ (t i).realize (fun _ ↦ a) := rfl

@[simp, grind =] theorem evalUnaryTuple_apply (t : Fin l → L.Term Unit) (a : A) (i : Fin l) :
    evalUnaryTuple t a i = (t i).realize (fun _ ↦ a) := rfl

@[simp, grind =] theorem map_evalUnaryTuple {B : Type w'} [L.Structure B] {F : Type*}
    [FunLike F A B] [HomClass L F A B] (f : F) (t : Fin l → L.Term Unit) (a : A) :
    f ∘ evalUnaryTuple t a = evalUnaryTuple t (f a) :=
  funext fun i ↦ (HomClass.realize_term f (t := t i)).symm

@[simp, grind =] theorem evalUnaryTuple_prod {B : Type w'} [L.Structure B]
    (t : Fin l → L.Term Unit) (a : A) (b : B) :
    evalUnaryTuple t (a, b) = prodTuple (evalUnaryTuple t a) (evalUnaryTuple t b) :=
  funext fun i ↦ Term.realize_prod (fun _ ↦ (a, b)) (t i)

/-- Evaluate a tuple `t : Fin l → L.Term Empty` of closed `L`-terms in an `L`-structure `A`. -/
def evalClosedTuple (t : Fin l → L.Term Empty) : Fin l → A := fun i ↦ (t i).realize Empty.elim

/-- Definitional unfolding of `evalClosedTuple t`. -/
theorem evalClosedTuple_def (t : Fin l → L.Term Empty) :
    evalClosedTuple (A := A) t = fun i ↦ (t i).realize Empty.elim := rfl

@[simp, grind =] theorem evalClosedTuple_apply (t : Fin l → L.Term Empty) (i : Fin l) :
    evalClosedTuple (A := A) t i = (t i).realize Empty.elim := rfl

@[simp, grind =] theorem map_evalClosedTuple {B : Type w'} [L.Structure B] {F : Type*}
    [FunLike F A B] [HomClass L F A B] (f : F) (t : Fin l → L.Term Empty) :
    f ∘ evalClosedTuple (A := A) t = evalClosedTuple (A := B) t :=
  funext fun i ↦ by
    have hcomp : (f : A → B) ∘ Empty.elim = Empty.elim := funext fun x ↦ x.elim
    simpa only [Function.comp_apply, evalClosedTuple_apply, hcomp] using
      (HomClass.realize_term f (v := Empty.elim) (t := t i)).symm

@[simp, grind =] theorem evalClosedTuple_prod {B : Type w'} [L.Structure B]
    (t : Fin l → L.Term Empty) :
    evalClosedTuple (A := A × B) t =
      prodTuple (evalClosedTuple (A := A) t) (evalClosedTuple (A := B) t) :=
  funext fun i ↦ by
    have hfst : Prod.fst ∘ (Empty.elim : Empty → A × B) = Empty.elim := funext fun x ↦ x.elim
    have hsnd : Prod.snd ∘ (Empty.elim : Empty → A × B) = Empty.elim := funext fun x ↦ x.elim
    simpa only [evalClosedTuple_apply, prodTuple_apply, hfst, hsnd] using
      Term.realize_prod (Empty.elim : Empty → A × B) (t i)

/-- View a tuple `t : Fin l → L.Term Empty` of closed `L`-terms as unary `L`-terms via vacuous
relabeling `Empty → Unit`. -/
def closedToUnaryTuple (t : Fin l → L.Term Empty) : Fin l → L.Term Unit :=
  fun i ↦ (t i).relabel Empty.elim

/-- Definitional unfolding of `closedToUnaryTuple t`. -/
theorem closedToUnaryTuple_def (t : Fin l → L.Term Empty) :
    closedToUnaryTuple t = fun i ↦ (t i).relabel Empty.elim := rfl

@[simp, grind =] theorem closedToUnaryTuple_apply (t : Fin l → L.Term Empty) (i : Fin l) :
    closedToUnaryTuple t i = (t i).relabel Empty.elim := rfl

@[simp, grind =] theorem evalUnaryTuple_closedToUnaryTuple (t : Fin l → L.Term Empty) (a : A) :
    evalUnaryTuple (closedToUnaryTuple t) a = evalClosedTuple (A := A) t :=
  funext fun i ↦ by
    rw [evalUnaryTuple_apply, closedToUnaryTuple_apply, Term.realize_relabel, evalClosedTuple_apply]
    congr 1; exact funext fun x ↦ x.elim

/-- Substitute a closed `L`-term `c : L.Term Empty` into a unary tuple `t : Fin l → L.Term Unit`. -/
def substClosedTuple (t : Fin l → L.Term Unit) (c : L.Term Empty) : Fin l → L.Term Empty :=
  fun i ↦ (t i).subst (fun _ ↦ c)

/-- Definitional unfolding of `substClosedTuple t c`. -/
theorem substClosedTuple_def (t : Fin l → L.Term Unit) (c : L.Term Empty) :
    substClosedTuple t c = fun i ↦ (t i).subst (fun _ ↦ c) := rfl

@[simp, grind =] theorem substClosedTuple_apply (t : Fin l → L.Term Unit) (c : L.Term Empty)
    (i : Fin l) : substClosedTuple t c i = (t i).subst (fun _ ↦ c) := rfl

@[simp, grind =] theorem evalClosedTuple_substClosedTuple (t : Fin l → L.Term Unit)
    (c : L.Term Empty) :
    evalClosedTuple (A := A) (substClosedTuple t c) = evalUnaryTuple t (c.realize Empty.elim) :=
  funext fun i ↦ by
    rw [evalClosedTuple_apply, substClosedTuple_apply, Term.realize_subst, evalUnaryTuple_apply]
end TermTuples

section DfcValuation
variable {M : Type w} {l : ℕ}
/-- Canonical free-variable valuation `(x, y, z)` on `Fin 2 ⊕ Fin l → M` mapping `inl 0 ↦ x`,
`inl 1 ↦ y`, and `inr i ↦ z i`. -/
def dfcValuation (x y : M) (z : Fin l → M) : Fin 2 ⊕ Fin l → M := Sum.elim ![x, y] z

/-- Definitional unfolding of `dfcValuation x y z`. -/
theorem dfcValuation_def (x y : M) (z : Fin l → M) :
    dfcValuation x y z = Sum.elim ![x, y] z := rfl

@[simp, grind =] theorem dfcValuation_inl_zero (x y : M) (z : Fin l → M) :
    dfcValuation x y z (Sum.inl 0) = x := rfl

@[simp, grind =] theorem dfcValuation_inl_one (x y : M) (z : Fin l → M) :
    dfcValuation x y z (Sum.inl 1) = y := rfl

@[simp, grind =] theorem dfcValuation_inr (x y : M) (z : Fin l → M) (i : Fin l) :
    dfcValuation x y z (Sum.inr i) = z i := rfl

@[simp, grind =] theorem comp_dfcValuation {N : Type w'} (f : M → N) (x y : M) (z : Fin l → M) :
    f ∘ dfcValuation x y z = dfcValuation (f x) (f y) (f ∘ z) :=
  funext fun s ↦ match s with | Sum.inl i => by fin_cases i <;> rfl | Sum.inr _ => rfl

/-- Coordinatewise decomposition of `dfcValuation` on a binary Cartesian product `M × N`. -/
theorem prod_dfcValuation {N : Type w'} (a c : M) (b d : N) (z₁ : Fin l → M) (z₂ : Fin l → N) :
    dfcValuation (a, b) (c, d) (prodTuple z₁ z₂) =
      fun s ↦ (dfcValuation a c z₁ s, dfcValuation b d z₂ s) :=
  funext fun s ↦ match s with | Sum.inl i => by fin_cases i <;> rfl | Sum.inr _ => rfl
end DfcValuation

end TupleAndValuations

section ULiftPUnit
variable {L : Language.{u, v}}
/-- Coordinatewise `L`-structure on `ULift.{w} PUnit.{1}` induced by `punitStructure`. -/
instance uliftPUnitStructure : L.Structure (ULift.{w} PUnit.{1}) where
  funMap _ _ := ⟨PUnit.unit⟩
  RelMap _ _ := True

/-- Function symbols on `ULift PUnit` evaluate to `⟨PUnit.unit⟩`. -/
@[simp] theorem funMap_uliftPUnit {n : ℕ} (f : L.Functions n)
    (x : Fin n → ULift.{w} PUnit.{1}) : Structure.funMap f x = ⟨PUnit.unit⟩ := rfl

/-- Relation symbols on `ULift PUnit` hold universally. -/
@[simp] theorem relMap_uliftPUnit {n : ℕ} (r : L.Relations n) (x : Fin n → ULift.{w} PUnit.{1}) :
    Structure.RelMap r x ↔ True := Iff.rfl
end ULiftPUnit

namespace Equiv
section ProdULiftPUnit
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Canonical `L`-isomorphism `M × ULift.{w'} PUnit.{1} ≃[L] M` dropping `ULift PUnit`. -/
def prodULiftPUnit : M × ULift.{w'} PUnit.{1} ≃[L] M where
  toFun p := p.1
  invFun a := (a, ⟨PUnit.unit⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩

/-- Definitional unfolding of `Equiv.prodULiftPUnit`. -/
theorem prodULiftPUnit_def :
    (prodULiftPUnit : M × ULift.{w'} PUnit.{1} ≃[L] M).toEquiv =
      { toFun := fun p : M × ULift.{w'} PUnit.{1} ↦ p.1
        invFun := fun a ↦ (a, ⟨PUnit.unit⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =] theorem prodULiftPUnit_apply (p : M × ULift.{w'} PUnit.{1}) :
    (prodULiftPUnit : M × ULift.{w'} PUnit.{1} ≃[L] M) p = p.1 := rfl

@[simp, grind =] theorem prodULiftPUnit_symm_apply (a : M) :
    (prodULiftPUnit : M × ULift.{w'} PUnit.{1} ≃[L] M).symm a = (a, ⟨PUnit.unit⟩) := rfl
end ProdULiftPUnit
end Equiv

namespace IsEquationalVariety
section VarietyClosure
variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}
/-- Every equational variety `V` contains the terminal one-element structure `ULift.{w} PUnit`. -/
theorem uliftPUnit_mem (hV : IsEquationalVariety V) :
    Bundled.of (c := L.Structure) (ULift.{w} PUnit.{1}) ∈ V :=
  let ⟨_, hE⟩ := hV; hE ▸ fun _ _ _ ↦ @Subsingleton.elim (ULift.{w} PUnit.{1}) inferInstance _ _

/-- Every equational variety `V` is closed under surjective `L`-homomorphic images. -/
theorem surjective_mem (hV : IsEquationalVariety V) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ V) (f : A →[L] B) (hf : Function.Surjective f) : B ∈ V :=
  let ⟨_, hE⟩ := hV
  hE ▸ fun eq heq ↦ SatisfiesEquation.of_surjective f hf ((hE ▸ hA) eq heq)

/-- Every equational variety `V` is closed under `L`-isomorphisms. -/
theorem equiv_mem (hV : IsEquationalVariety V) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ V) (e : A ≃[L] B) : B ∈ V := hV.surjective_mem hA e.toHom e.surjective

/-- Over an algebraic language `L`, `FreeAlgebra V α` belongs to `V` for every equational variety
`V` in universe `max u w`. -/
theorem freeAlgebra_mem [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}
    (hV : IsEquationalVariety V) (α : Type (max u w)) :
    Bundled.of (c := L.Structure) (FreeAlgebra V α) ∈ V :=
  (Set.ext_iff.mp (isEquationalVariety_iff_eq_classHSP.mp hV) _).mpr (freeAlgebra_mem_classHSP V α)
end VarietyClosure
end IsEquationalVariety

/-! ### 2. Central Elements and Definable Factor Congruences -/

section CentralAndDefinableDefs
variable {L : Language.{u, v}}

section CentralDefs
variable {A : Type w} [L.Structure A] {l : ℕ}
/-- `e : Fin l → A` is *`lam`-central* in `A` for unary tuples `(zeroT, oneT)` if some
`f : A ≃[L] A₁ × A₂` (in the carrier universe of `A`) sends `e` to
`(evalUnaryTuple zeroT (f lam).1, evalUnaryTuple oneT (f lam).2)`. -/
def IsLambdaCentralElement (zeroT oneT : Fin l → L.Term Unit) (lam : A) (e : Fin l → A) : Prop :=
  ∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
    f ∘ e = prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2)

/-- Definitional unfolding of `IsLambdaCentralElement zeroT oneT lam e`. -/
theorem isLambdaCentralElement_def (zeroT oneT : Fin l → L.Term Unit) (lam : A) (e : Fin l → A) :
    IsLambdaCentralElement zeroT oneT lam e =
      (∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
        f ∘ e = prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2)) := rfl

@[grind =] theorem isLambdaCentralElement_iff {zeroT oneT : Fin l → L.Term Unit} {lam : A}
    {e : Fin l → A} : IsLambdaCentralElement zeroT oneT lam e ↔
      ∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
        f ∘ e = prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2) :=
  Iff.rfl

/-- `e : Fin l → A` is *central* in `A` for closed tuples `(zeroT, oneT)` if some
`f : A ≃[L] A₁ × A₂` (in the carrier universe of `A`) sends `e` to
`(evalClosedTuple zeroT, evalClosedTuple oneT)`. -/
def IsCentralElement (zeroT oneT : Fin l → L.Term Empty) (e : Fin l → A) : Prop :=
  ∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
    f ∘ e = prodTuple (evalClosedTuple (A := A₁) zeroT) (evalClosedTuple (A := A₂) oneT)

/-- Definitional unfolding of `IsCentralElement zeroT oneT e`. -/
theorem isCentralElement_def (zeroT oneT : Fin l → L.Term Empty) (e : Fin l → A) :
    IsCentralElement zeroT oneT e =
      (∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
        f ∘ e =
          prodTuple (evalClosedTuple (A := A₁) zeroT) (evalClosedTuple (A := A₂) oneT)) := rfl

@[grind =] theorem isCentralElement_iff {zeroT oneT : Fin l → L.Term Empty} {e : Fin l → A} :
    IsCentralElement zeroT oneT e ↔
      ∃ (A₁ A₂ : Type w) (_ : L.Structure A₁) (_ : L.Structure A₂) (f : A ≃[L] A₁ × A₂),
        f ∘ e =
          prodTuple (evalClosedTuple (A := A₁) zeroT) (evalClosedTuple (A := A₂) oneT) := Iff.rfl
end CentralDefs

section SurjPreserved
/-- An `L`-formula `Φ : L.Formula α` is *preserved forward along surjective `L`-homomorphisms* in
universe `w` if every surjective `q : M →[L] N` (`M, N : Type w`) preserves realization of `Φ`. -/
def Formula.IsSurjectiveHomPreserved {α : Type w'} (Φ : L.Formula α) : Prop :=
  ∀ {M N : Type w} [L.Structure M] [L.Structure N] (q : M →[L] N),
    Function.Surjective q → ∀ v : α → M, Φ.Realize v → Φ.Realize (q ∘ v)

/-- Definitional unfolding of `Formula.IsSurjectiveHomPreserved Φ`. -/
theorem Formula.isSurjectiveHomPreserved_def {α : Type w'} (Φ : L.Formula α) :
    Formula.IsSurjectiveHomPreserved.{u, v, w, w'} Φ =
      (∀ {M N : Type w} [L.Structure M] [L.Structure N] (q : M →[L] N),
        Function.Surjective q → ∀ v : α → M, Φ.Realize v → Φ.Realize (q ∘ v)) := rfl

@[grind =] theorem Formula.isSurjectiveHomPreserved_iff {α : Type w'} {Φ : L.Formula α} :
    Formula.IsSurjectiveHomPreserved.{u, v, w, w'} Φ ↔
      ∀ {M N : Type w} [L.Structure M] [L.Structure N] (q : M →[L] N),
        Function.Surjective q → ∀ v : α → M, Φ.Realize v → Φ.Realize (q ∘ v) := Iff.rfl

/-- Every positive `L`-formula is preserved forward along surjective `L`-homomorphisms. -/
theorem BoundedFormula.IsPositive.isSurjectiveHomPreserved {α : Type w'} {Φ : L.Formula α}
    (hΦ : Φ.IsPositive) : Formula.IsSurjectiveHomPreserved.{u, v, w, w'} Φ :=
  fun _ hq _ hv ↦ Formula.realize_hom_of_isPositive_of_surjective hΦ hq hv

/-- Every positive existential `L`-formula is preserved forward along surjective
`L`-homomorphisms. -/
theorem BoundedFormula.IsPositiveExistential.isSurjectiveHomPreserved {α : Type w'}
    {Φ : L.Formula α} (hΦ : Φ.IsPositiveExistential) :
    Formula.IsSurjectiveHomPreserved.{u, v, w, w'} Φ :=
  fun q _ _ hv ↦ Formula.realize_hom_of_isPositiveExistential hΦ q hv
end SurjPreserved

section DefinableDefs
variable (V : Set (Bundled.{w} L.Structure)) {l : ℕ}
/-- Unary tuples `(zeroT, oneT)` and `Φ` *define factor congruences* on `V` if for all `A, B ∈ V`
and `a, c, e : A`, `b, d, f : B`, `A × B ⊨ Φ((a, b), (c, d), (zeroT^A(e), oneT^B(f))) ↔ a = c`. -/
def DefinesFactorCongruences (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  ∀ A ∈ V, ∀ B ∈ V, ∀ (a c e : A) (b d f : B),
    Φ.Realize (dfcValuation (a, b) (c, d)
      (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f))) ↔ a = c

/-- Definitional unfolding of `DefinesFactorCongruences V zeroT oneT Φ`. -/
theorem definesFactorCongruences_def (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesFactorCongruences V zeroT oneT Φ =
      (∀ A ∈ V, ∀ B ∈ V, ∀ (a c e : A) (b d f : B),
        Φ.Realize (dfcValuation (a, b) (c, d)
          (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f))) ↔ a = c) := rfl

@[grind =] theorem definesFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)}
    {zeroT oneT : Fin l → L.Term Unit} {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesFactorCongruences V zeroT oneT Φ ↔
      ∀ A ∈ V, ∀ B ∈ V, ∀ (a c e : A) (b d f : B),
        Φ.Realize (dfcValuation (a, b) (c, d)
          (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f))) ↔ a = c := Iff.rfl

/-- Closed tuples `(zeroT, oneT)` and `Φ` *define closed factor congruences* on `V` if for all
`A, B ∈ V` and `a, c : A`, `b, d : B`, `A × B ⊨ Φ((a, b), (c, d), (zeroT^A, oneT^B)) ↔ a = c`. -/
def DefinesClosedFactorCongruences (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  ∀ A ∈ V, ∀ B ∈ V, ∀ (a c : A) (b d : B),
    Φ.Realize (dfcValuation (a, b) (c, d)
      (prodTuple (evalClosedTuple (A := A) zeroT) (evalClosedTuple (A := B) oneT))) ↔ a = c

/-- Definitional unfolding of `DefinesClosedFactorCongruences V zeroT oneT Φ`. -/
theorem definesClosedFactorCongruences_def (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesClosedFactorCongruences V zeroT oneT Φ =
      (∀ A ∈ V, ∀ B ∈ V, ∀ (a c : A) (b d : B),
        Φ.Realize (dfcValuation (a, b) (c, d)
          (prodTuple (evalClosedTuple (A := A) zeroT) (evalClosedTuple (A := B) oneT))) ↔
            a = c) := rfl

@[grind =] theorem definesClosedFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)}
    {zeroT oneT : Fin l → L.Term Empty} {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesClosedFactorCongruences V zeroT oneT Φ ↔
      ∀ A ∈ V, ∀ B ∈ V, ∀ (a c : A) (b d : B),
        Φ.Realize (dfcValuation (a, b) (c, d)
          (prodTuple (evalClosedTuple (A := A) zeroT) (evalClosedTuple (A := B) oneT))) ↔
            a = c := Iff.rfl

/-- `V` has *definable factor congruences* if some `(zeroT, oneT, Φ)` defines factor congruences
on `V`. -/
def HasDefinableFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasDefinableFactorCongruences V`. -/
theorem hasDefinableFactorCongruences_def :
    HasDefinableFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasDefinableFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)} :
    HasDefinableFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- `V` has *closed definable factor congruences* if some closed `(zeroT, oneT, Φ)` defines closed
factor congruences on `V`. -/
def HasClosedDefinableFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesClosedFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasClosedDefinableFactorCongruences V`. -/
theorem hasClosedDefinableFactorCongruences_def :
    HasClosedDefinableFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasClosedDefinableFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)} :
    HasClosedDefinableFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- `(zeroT, oneT, Φ)` *surjective-preservedly defines factor congruences* on `V` if it defines
factor congruences on `V` and `Φ` is preserved forward along surjective `L`-homomorphisms. -/
def DefinesSurjectivePreservedFactorCongruences (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  DefinesFactorCongruences V zeroT oneT Φ ∧ Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ

/-- Definitional unfolding of `DefinesSurjectivePreservedFactorCongruences`. -/
theorem definesSurjectivePreservedFactorCongruences_def (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ =
      (DefinesFactorCongruences V zeroT oneT Φ ∧
        Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ) := rfl

@[grind =] theorem definesSurjectivePreservedFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} {zeroT oneT : Fin l → L.Term Unit}
    {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ ↔
      DefinesFactorCongruences V zeroT oneT Φ ∧
        Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ := Iff.rfl

/-- `V` has *surjective-homomorphism-preserved definable factor congruences*. -/
def HasSurjectivePreservedFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasSurjectivePreservedFactorCongruences V`. -/
theorem hasSurjectivePreservedFactorCongruences_def :
    HasSurjectivePreservedFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasSurjectivePreservedFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)} :
    HasSurjectivePreservedFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- Closed tuples `(zeroT, oneT)` and `Φ` *surjective-preservedly define closed factor congruences*
on `V`. -/
def DefinesClosedSurjectivePreservedFactorCongruences (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  DefinesClosedFactorCongruences V zeroT oneT Φ ∧ Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ

/-- Definitional unfolding of `DefinesClosedSurjectivePreservedFactorCongruences`. -/
theorem definesClosedSurjectivePreservedFactorCongruences_def (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ =
      (DefinesClosedFactorCongruences V zeroT oneT Φ ∧
        Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ) := rfl

@[grind =] theorem definesClosedSurjectivePreservedFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} {zeroT oneT : Fin l → L.Term Empty}
    {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ ↔
      DefinesClosedFactorCongruences V zeroT oneT Φ ∧
        Formula.IsSurjectiveHomPreserved.{u, v, w, 0} Φ := Iff.rfl

/-- `V` has *closed surjective-homomorphism-preserved definable factor congruences*. -/
def HasClosedSurjectivePreservedFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasClosedSurjectivePreservedFactorCongruences V`. -/
theorem hasClosedSurjectivePreservedFactorCongruences_def :
    HasClosedSurjectivePreservedFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasClosedSurjectivePreservedFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} :
    HasClosedSurjectivePreservedFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- `(zeroT, oneT, Φ)` *positively defines factor congruences* on `V` if it defines factor
congruences on `V` with a positive `L`-formula `Φ`. -/
def DefinesPositiveFactorCongruences (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  DefinesFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive

/-- Definitional unfolding of `DefinesPositiveFactorCongruences V zeroT oneT Φ`. -/
theorem definesPositiveFactorCongruences_def (zeroT oneT : Fin l → L.Term Unit)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesPositiveFactorCongruences V zeroT oneT Φ =
      (DefinesFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive) := rfl

@[grind =] theorem definesPositiveFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)}
    {zeroT oneT : Fin l → L.Term Unit} {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesPositiveFactorCongruences V zeroT oneT Φ ↔
      DefinesFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive := Iff.rfl

/-- `V` has *positive definable factor congruences*. -/
def HasPositiveDefinableFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesPositiveFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasPositiveDefinableFactorCongruences V`. -/
theorem hasPositiveDefinableFactorCongruences_def :
    HasPositiveDefinableFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesPositiveFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasPositiveDefinableFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)} :
    HasPositiveDefinableFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Unit) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesPositiveFactorCongruences V zeroT oneT Φ := Iff.rfl

/-- Closed tuples `(zeroT, oneT)` and a positive `L`-formula `Φ` *positively define closed factor
congruences* on `V`. -/
def DefinesClosedPositiveFactorCongruences (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) : Prop :=
  DefinesClosedFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive

/-- Definitional unfolding of `DefinesClosedPositiveFactorCongruences V zeroT oneT Φ`. -/
theorem definesClosedPositiveFactorCongruences_def (zeroT oneT : Fin l → L.Term Empty)
    (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesClosedPositiveFactorCongruences V zeroT oneT Φ =
      (DefinesClosedFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive) := rfl

@[grind =] theorem definesClosedPositiveFactorCongruences_iff {V : Set (Bundled.{w} L.Structure)}
    {zeroT oneT : Fin l → L.Term Empty} {Φ : L.Formula (Fin 2 ⊕ Fin l)} :
    DefinesClosedPositiveFactorCongruences V zeroT oneT Φ ↔
      DefinesClosedFactorCongruences V zeroT oneT Φ ∧ Φ.IsPositive := Iff.rfl

/-- `V` has *closed positive definable factor congruences*. -/
def HasClosedPositiveDefinableFactorCongruences : Prop :=
  ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
    DefinesClosedPositiveFactorCongruences V zeroT oneT Φ

/-- Definitional unfolding of `HasClosedPositiveDefinableFactorCongruences V`. -/
theorem hasClosedPositiveDefinableFactorCongruences_def :
    HasClosedPositiveDefinableFactorCongruences V =
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedPositiveFactorCongruences V zeroT oneT Φ := rfl

@[grind =] theorem hasClosedPositiveDefinableFactorCongruences_iff
    {V : Set (Bundled.{w} L.Structure)} :
    HasClosedPositiveDefinableFactorCongruences V ↔
      ∃ (l : ℕ) (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)),
        DefinesClosedPositiveFactorCongruences V zeroT oneT Φ := Iff.rfl
end DefinableDefs

section ImplicationBridges
variable {V : Set (Bundled.{w} L.Structure)} {l : ℕ} {Φ : L.Formula (Fin 2 ⊕ Fin l)}
/-- Positive definable factor congruences are surjective-homomorphism-preserved. -/
theorem DefinesPositiveFactorCongruences.definesSurjectivePreservedFactorCongruences
    {zeroT oneT : Fin l → L.Term Unit} (h : DefinesPositiveFactorCongruences V zeroT oneT Φ) :
    DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ :=
  ⟨h.1, h.2.isSurjectiveHomPreserved⟩

/-- Positive definable factor congruences imply surjective-preserved definable factor
congruences. -/
theorem HasPositiveDefinableFactorCongruences.hasSurjectivePreservedFactorCongruences
    (h : HasPositiveDefinableFactorCongruences V) : HasSurjectivePreservedFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h
  ⟨l, z, o, Φ, hΦ.definesSurjectivePreservedFactorCongruences⟩

/-- Closed positive definable factor congruences are surjective-homomorphism-preserved. -/
theorem DefinesClosedPositiveFactorCongruences.definesClosedSurjectivePreservedFactorCongruences
    {zeroT oneT : Fin l → L.Term Empty}
    (h : DefinesClosedPositiveFactorCongruences V zeroT oneT Φ) :
    DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ :=
  ⟨h.1, h.2.isSurjectiveHomPreserved⟩

/-- Closed positive definable factor congruences imply closed surjective-preserved definable factor
congruences. -/
theorem HasClosedPositiveDefinableFactorCongruences.hasClosedSurjectivePreservedFactorCongruences
    (h : HasClosedPositiveDefinableFactorCongruences V) :
    HasClosedSurjectivePreservedFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h
  ⟨l, z, o, Φ, hΦ.definesClosedSurjectivePreservedFactorCongruences⟩

/-- Surjective-preserved definable factor congruences imply definable factor congruences. -/
theorem HasSurjectivePreservedFactorCongruences.hasDefinableFactorCongruences
    (h : HasSurjectivePreservedFactorCongruences V) : HasDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h; ⟨l, z, o, Φ, hΦ.1⟩

/-- Closed surjective-preserved definable factor congruences imply closed definable factor
congruences. -/
theorem HasClosedSurjectivePreservedFactorCongruences.hasClosedDefinableFactorCongruences
    (h : HasClosedSurjectivePreservedFactorCongruences V) :
    HasClosedDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h; ⟨l, z, o, Φ, hΦ.1⟩
end ImplicationBridges

end CentralAndDefinableDefs

/-! ### 3. Centrality Bridges and Factor-Pair Characterization -/

section CentralityBridges
variable {L : Language.{u, v}}

section CentralProps
variable {A B : Type w} [L.Structure A] [L.Structure B] {l : ℕ}
/-- Symmetry of `IsLambdaCentralElement` in the pair `(zeroT, oneT)`. -/
theorem IsLambdaCentralElement.symm {zeroT oneT : Fin l → L.Term Unit} {lam : A} {e : Fin l → A}
    (h : IsLambdaCentralElement zeroT oneT lam e) : IsLambdaCentralElement oneT zeroT lam e := by
  rcases h with ⟨A₁, A₂, _, _, f, hf⟩
  refine ⟨A₂, A₁, inferInstance, inferInstance, Equiv.prodComm.comp f, funext fun i ↦ ?_⟩
  have hi := congrFun hf i
  simp only [Function.comp_apply, Equiv.comp_apply, Equiv.prodComm_apply, prodTuple_apply] at hi ⊢
  rw [hi]; rfl

/-- Symmetry of `IsCentralElement` in the pair `(zeroT, oneT)`. -/
theorem IsCentralElement.symm {zeroT oneT : Fin l → L.Term Empty} {e : Fin l → A}
    (h : IsCentralElement zeroT oneT e) : IsCentralElement oneT zeroT e := by
  rcases h with ⟨A₁, A₂, _, _, f, hf⟩
  refine ⟨A₂, A₁, inferInstance, inferInstance, Equiv.prodComm.comp f, funext fun i ↦ ?_⟩
  have hi := congrFun hf i
  simp only [Function.comp_apply, Equiv.comp_apply, Equiv.prodComm_apply, prodTuple_apply] at hi ⊢
  rw [hi]; rfl

/-- In every `L`-structure `A`, `evalUnaryTuple zeroT lam` is `lam`-central for `(zeroT, oneT)`. -/
theorem isLambdaCentralElement_evalUnaryTuple_zero (zeroT oneT : Fin l → L.Term Unit) (lam : A) :
    IsLambdaCentralElement zeroT oneT lam (evalUnaryTuple zeroT lam) :=
  ⟨A, ULift.{w} PUnit.{1}, inferInstance, inferInstance, Equiv.prodULiftPUnit.symm,
    funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- In every `L`-structure `A`, `evalUnaryTuple oneT lam` is `lam`-central for `(zeroT, oneT)`. -/
theorem isLambdaCentralElement_evalUnaryTuple_one (zeroT oneT : Fin l → L.Term Unit) (lam : A) :
    IsLambdaCentralElement zeroT oneT lam (evalUnaryTuple oneT lam) :=
  (isLambdaCentralElement_evalUnaryTuple_zero oneT zeroT lam).symm

/-- In every `L`-structure `A`, `evalClosedTuple zeroT` is central for `(zeroT, oneT)`. -/
theorem isCentralElement_evalClosedTuple_zero (zeroT oneT : Fin l → L.Term Empty) :
    IsCentralElement zeroT oneT (evalClosedTuple (A := A) zeroT) :=
  ⟨A, ULift.{w} PUnit.{1}, inferInstance, inferInstance, Equiv.prodULiftPUnit.symm,
    funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- In every `L`-structure `A`, `evalClosedTuple oneT` is central for `(zeroT, oneT)`. -/
theorem isCentralElement_evalClosedTuple_one (zeroT oneT : Fin l → L.Term Empty) :
    IsCentralElement zeroT oneT (evalClosedTuple (A := A) oneT) :=
  (isCentralElement_evalClosedTuple_zero oneT zeroT).symm

/-- `IsLambdaCentralElement` is preserved forward along `L`-isomorphisms. -/
theorem IsLambdaCentralElement.map_equiv {zeroT oneT : Fin l → L.Term Unit} {lam : A}
    {e : Fin l → A} (h : IsLambdaCentralElement zeroT oneT lam e) (g : A ≃[L] B) :
    IsLambdaCentralElement zeroT oneT (g lam) (g ∘ e) := by
  rcases h with ⟨A₁, A₂, _, _, f, hf⟩
  refine ⟨A₁, A₂, inferInstance, inferInstance, f.comp g.symm, funext fun i ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.comp_apply, Equiv.symm_apply_apply] using congrFun hf i

/-- `IsLambdaCentralElement` is invariant under `L`-isomorphisms. -/
@[grind =] theorem isLambdaCentralElement_map_equiv_iff {zeroT oneT : Fin l → L.Term Unit}
    {lam : A} {e : Fin l → A} (g : A ≃[L] B) :
    IsLambdaCentralElement zeroT oneT (g lam) (g ∘ e) ↔
      IsLambdaCentralElement zeroT oneT lam e :=
  ⟨fun h ↦ by
    have h' := h.map_equiv g.symm
    have hcomp : g.symm ∘ g ∘ e = e := funext fun i ↦ g.symm_apply_apply (e i)
    rwa [g.symm_apply_apply, hcomp] at h',
   fun h ↦ h.map_equiv g⟩

/-- `IsCentralElement` is preserved forward along `L`-isomorphisms. -/
theorem IsCentralElement.map_equiv {zeroT oneT : Fin l → L.Term Empty} {e : Fin l → A}
    (h : IsCentralElement zeroT oneT e) (g : A ≃[L] B) : IsCentralElement zeroT oneT (g ∘ e) := by
  rcases h with ⟨A₁, A₂, _, _, f, hf⟩
  refine ⟨A₁, A₂, inferInstance, inferInstance, f.comp g.symm, funext fun i ↦ ?_⟩
  simpa only [Function.comp_apply, Equiv.comp_apply, Equiv.symm_apply_apply] using congrFun hf i

/-- `IsCentralElement` is invariant under `L`-isomorphisms. -/
@[grind =] theorem isCentralElement_map_equiv_iff {zeroT oneT : Fin l → L.Term Empty}
    {e : Fin l → A} (g : A ≃[L] B) :
    IsCentralElement zeroT oneT (g ∘ e) ↔ IsCentralElement zeroT oneT e :=
  ⟨fun h ↦ by
    have h' := h.map_equiv g.symm
    have hcomp : g.symm ∘ g ∘ e = e := funext fun i ↦ g.symm_apply_apply (e i)
    rwa [hcomp] at h',
   fun h ↦ h.map_equiv g⟩

/-- Closed centrality for `(zeroT, oneT)` is equivalent to `lam`-centrality for the vacuously
relabeled unary tuples `(closedToUnaryTuple zeroT, closedToUnaryTuple oneT)` at any `lam : A`. -/
theorem isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple
    (zeroT oneT : Fin l → L.Term Empty) (lam : A) (e : Fin l → A) :
    IsCentralElement zeroT oneT e ↔
      IsLambdaCentralElement (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) lam e := by
  simp only [isCentralElement_iff, isLambdaCentralElement_iff, evalUnaryTuple_closedToUnaryTuple]

/-- Closed centrality for substituted tuples `(substClosedTuple zeroT c, substClosedTuple oneT c)`
implies `(c.realize Empty.elim)`-centrality for `(zeroT, oneT)`. -/
theorem isLambdaCentralElement_of_isCentralElement_substClosedTuple
    (zeroT oneT : Fin l → L.Term Unit) (c : L.Term Empty) {e : Fin l → A}
    (h : IsCentralElement (substClosedTuple zeroT c) (substClosedTuple oneT c) e) :
    IsLambdaCentralElement zeroT oneT (c.realize Empty.elim) e := by
  rcases h with ⟨A₁, A₂, _, _, f, hf⟩
  refine ⟨A₁, A₂, inferInstance, inferInstance, f, ?_⟩
  have hfst : (f (c.realize Empty.elim)).1 = c.realize Empty.elim := by
    have h1 := HomClass.realize_term ((Hom.fst L A₁ A₂).comp f.toHom) (v := Empty.elim) (t := c)
    have hcomp : ((Hom.fst L A₁ A₂).comp f.toHom : A → A₁) ∘ Empty.elim = Empty.elim :=
      funext fun x ↦ x.elim
    rw [hcomp] at h1; exact h1.symm
  have hsnd : (f (c.realize Empty.elim)).2 = c.realize Empty.elim := by
    have h2 := HomClass.realize_term ((Hom.snd L A₁ A₂).comp f.toHom) (v := Empty.elim) (t := c)
    have hcomp : ((Hom.snd L A₁ A₂).comp f.toHom : A → A₂) ∘ Empty.elim = Empty.elim :=
      funext fun x ↦ x.elim
    rw [hcomp] at h2; exact h2.symm
  rwa [hfst, hsnd, ← evalClosedTuple_substClosedTuple, ← evalClosedTuple_substClosedTuple]

/-- Over an algebraic language `L`, `e : Fin l → A` is `lam`-central for `(zeroT, oneT)` iff
there exists a factor congruence pair `(θ, θ')` on `A` relating `e i` to
`evalUnaryTuple zeroT lam i` modulo `θ` and to `evalUnaryTuple oneT lam i` modulo `θ'`. -/
theorem isLambdaCentralElement_iff_exists_isFactorPair [L.IsAlgebraic]
    (zeroT oneT : Fin l → L.Term Unit) (lam : A) (e : Fin l → A) :
    IsLambdaCentralElement zeroT oneT lam e ↔
      ∃ θ θ' : L.Congruence A, θ.IsFactorPair θ' ∧
        (∀ i, θ (e i) (evalUnaryTuple zeroT lam i)) ∧
        (∀ i, θ' (e i) (evalUnaryTuple oneT lam i)) := by
  constructor
  · rintro ⟨A₁, A₂, _, _, f, hf⟩
    refine ⟨(Congruence.fstKer L A₁ A₂).comap f.toHom,
      (Congruence.sndKer L A₁ A₂).comap f.toHom,
      Congruence.isFactorPair_iff_exists_prod_equiv.mpr
        ⟨A₁, A₂, inferInstance, inferInstance, f, rfl, rfl⟩,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · change (f (e i)).1 = (f (evalUnaryTuple zeroT lam i)).1
      have hmap := congrFun (map_evalUnaryTuple ((Hom.fst L A₁ A₂).comp f.toHom) zeroT lam) i
      exact (congrArg Prod.fst (congrFun hf i)).trans hmap.symm
    · change (f (e i)).2 = (f (evalUnaryTuple oneT lam i)).2
      have hmap := congrFun (map_evalUnaryTuple ((Hom.snd L A₁ A₂).comp f.toHom) oneT lam) i
      exact (congrArg Prod.snd (congrFun hf i)).trans hmap.symm
  · rintro ⟨θ, θ', hpair, h0, h1⟩
    refine ⟨θ.Quotient, θ'.Quotient, inferInstance, inferInstance, hpair.quotientProdEquiv,
      funext fun i ↦ ?_⟩
    exact Prod.ext ((θ.quotMk_eq_iff.mpr (h0 i)).trans
      (congrFun (map_evalUnaryTuple θ.quotMk zeroT lam) i))
      ((θ'.quotMk_eq_iff.mpr (h1 i)).trans (congrFun (map_evalUnaryTuple θ'.quotMk oneT lam) i))

/-- Over an algebraic language `L`, `e : Fin l → A` is central for closed `(zeroT, oneT)` iff
there exists a factor congruence pair `(θ, θ')` on `A` relating `e i` to
`evalClosedTuple zeroT i` modulo `θ` and to `evalClosedTuple oneT i` modulo `θ'`. -/
theorem isCentralElement_iff_exists_isFactorPair [L.IsAlgebraic]
    (zeroT oneT : Fin l → L.Term Empty) (e : Fin l → A) :
    IsCentralElement zeroT oneT e ↔
      ∃ θ θ' : L.Congruence A, θ.IsFactorPair θ' ∧
        (∀ i, θ (e i) (evalClosedTuple (A := A) zeroT i)) ∧
        (∀ i, θ' (e i) (evalClosedTuple (A := A) oneT i)) := by
  constructor
  · rintro ⟨A₁, A₂, _, _, f, hf⟩
    refine ⟨(Congruence.fstKer L A₁ A₂).comap f.toHom,
      (Congruence.sndKer L A₁ A₂).comap f.toHom,
      Congruence.isFactorPair_iff_exists_prod_equiv.mpr
        ⟨A₁, A₂, inferInstance, inferInstance, f, rfl, rfl⟩,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · change (f (e i)).1 = (f (evalClosedTuple (A := A) zeroT i)).1
      have hmap := congrFun (map_evalClosedTuple ((Hom.fst L A₁ A₂).comp f.toHom) zeroT) i
      exact (congrArg Prod.fst (congrFun hf i)).trans hmap.symm
    · change (f (e i)).2 = (f (evalClosedTuple (A := A) oneT i)).2
      have hmap := congrFun (map_evalClosedTuple ((Hom.snd L A₁ A₂).comp f.toHom) oneT) i
      exact (congrArg Prod.snd (congrFun hf i)).trans hmap.symm
  · rintro ⟨θ, θ', hpair, h0, h1⟩
    refine ⟨θ.Quotient, θ'.Quotient, inferInstance, inferInstance, hpair.quotientProdEquiv,
      funext fun i ↦ ?_⟩
    exact Prod.ext ((θ.quotMk_eq_iff.mpr (h0 i)).trans
      (congrFun (map_evalClosedTuple θ.quotMk zeroT) i))
      ((θ'.quotMk_eq_iff.mpr (h1 i)).trans (congrFun (map_evalClosedTuple θ'.quotMk oneT) i))
end CentralProps

section ClosedUnaryDefinabilityBridges
variable {V : Set (Bundled.{w} L.Structure)} {l : ℕ} {Φ : L.Formula (Fin 2 ⊕ Fin l)}
/-- Closed definability of factor congruences by `(zeroT, oneT, Φ)` is equivalent to unary
definability by `(closedToUnaryTuple zeroT, closedToUnaryTuple oneT, Φ)`. -/
theorem definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
    (zeroT oneT : Fin l → L.Term Empty) (Φ : L.Formula (Fin 2 ⊕ Fin l)) :
    DefinesClosedFactorCongruences V zeroT oneT Φ ↔
      DefinesFactorCongruences V (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
  ⟨fun h A hA B hB a c _ b d _ ↦ by
    simpa only [evalUnaryTuple_closedToUnaryTuple] using h A hA B hB a c b d,
   fun h A hA B hB a c b d ↦ by
    simpa only [evalUnaryTuple_closedToUnaryTuple] using h A hA B hB a c a b d b⟩

/-- Substituting a closed term `c : L.Term Empty` turns unary definable factor congruences into
closed definable factor congruences. -/
theorem DefinesFactorCongruences.definesClosedFactorCongruences_substClosedTuple
    {zeroT oneT : Fin l → L.Term Unit} (h : DefinesFactorCongruences V zeroT oneT Φ)
    (c : L.Term Empty) :
    DefinesClosedFactorCongruences V (substClosedTuple zeroT c) (substClosedTuple oneT c) Φ :=
  fun A hA B hB a c' b d ↦ by
    simpa only [evalClosedTuple_substClosedTuple] using
      h A hA B hB a c' (c.realize Empty.elim) b d (c.realize Empty.elim)

/-- Closed definable factor congruences imply unary definable factor congruences. -/
theorem HasClosedDefinableFactorCongruences.hasDefinableFactorCongruences
    (h : HasClosedDefinableFactorCongruences V) : HasDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ⟩ := h
  ⟨l, closedToUnaryTuple z, closedToUnaryTuple o, Φ,
    (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple z o Φ).mp hΦ⟩

/-- Closed surjective-preserved definable factor congruences imply unary surjective-preserved
definable factor congruences. -/
theorem HasClosedSurjectivePreservedFactorCongruences.hasSurjectivePreservedFactorCongruences
    (h : HasClosedSurjectivePreservedFactorCongruences V) :
    HasSurjectivePreservedFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ, hsurj⟩ := h
  ⟨l, closedToUnaryTuple z, closedToUnaryTuple o, Φ,
    (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple z o Φ).mp hΦ,
    hsurj⟩

/-- Closed positive definable factor congruences imply unary positive definable factor
congruences. -/
theorem HasClosedPositiveDefinableFactorCongruences.hasPositiveDefinableFactorCongruences
    (h : HasClosedPositiveDefinableFactorCongruences V) :
    HasPositiveDefinableFactorCongruences V :=
  let ⟨l, z, o, Φ, hΦ, hpos⟩ := h
  ⟨l, closedToUnaryTuple z, closedToUnaryTuple o, Φ,
    (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple z o Φ).mp hΦ,
    hpos⟩
end ClosedUnaryDefinabilityBridges

end CentralityBridges

/-! ### 4. Zero-One Terms, Zero-Tuple Equality, and Central-Element Definability -/

section ZeroOneAndDefinability
variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)} {l : ℕ}
  {Φ : L.Formula (Fin 2 ⊕ Fin l)}

/-- Swapping `(zeroT, oneT)` in `DefinesFactorCongruences` defines the second-coordinate kernel
`b = d` on `A × B`. -/
theorem DefinesFactorCongruences.realize_swap {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesFactorCongruences V zeroT oneT Φ) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ V) (hB : B ∈ V) (a c e : A) (b d f : B) :
    Φ.Realize (dfcValuation (a, b) (c, d)
      (prodTuple (evalUnaryTuple oneT e) (evalUnaryTuple zeroT f))) ↔ b = d := by
  have hequiv := StrongHomClass.realize_formula (Equiv.prodComm (L := L) (M := A) (N := B)) Φ
    (v := dfcValuation (a, b) (c, d) (prodTuple (evalUnaryTuple oneT e) (evalUnaryTuple zeroT f)))
  rw [← hequiv, comp_dfcValuation]
  exact hΦ B hB A hA b d f a c e

/-- Swapping closed `(zeroT, oneT)` in `DefinesClosedFactorCongruences` defines `b = d` on
`A × B`. -/
theorem DefinesClosedFactorCongruences.realize_swap {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedFactorCongruences V zeroT oneT Φ) {A B : Bundled.{w} L.Structure}
    (hA : A ∈ V) (hB : B ∈ V) (a c : A) (b d : B) :
    Φ.Realize (dfcValuation (a, b) (c, d)
      (prodTuple (evalClosedTuple (A := A) oneT) (evalClosedTuple (A := B) zeroT))) ↔ b = d := by
  have h' := (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
    zeroT oneT Φ).mp hΦ
  simpa only [evalUnaryTuple_closedToUnaryTuple] using h'.realize_swap hA hB a c a b d b

/-- If `(zeroT, oneT, Φ)` defines factor congruences on `V`, then `(zeroT, oneT)` forms unary
zero-one terms for `V`. -/
theorem DefinesFactorCongruences.isZeroOneTerms {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesFactorCongruences V zeroT oneT Φ) : IsZeroOneTerms V zeroT oneT := by
  intro A hA w x y hw
  have htupl : evalUnaryTuple zeroT w = evalUnaryTuple oneT w := funext hw
  have hpair : prodTuple (evalUnaryTuple zeroT w) (evalUnaryTuple oneT w) =
      prodTuple (evalUnaryTuple oneT w) (evalUnaryTuple zeroT w) := by rw [htupl]
  have h1 : Φ.Realize (dfcValuation (x, x) (x, y)
      (prodTuple (evalUnaryTuple zeroT w) (evalUnaryTuple oneT w))) :=
    (hΦ A hA A hA x x w x y w).mpr rfl
  rw [hpair] at h1
  exact (hΦ.realize_swap hA hA x x w x y w).mp h1

/-- Every class with definable factor congruences admits unary zero-one terms. -/
theorem HasDefinableFactorCongruences.hasZeroOneTerms (h : HasDefinableFactorCongruences V) :
    HasZeroOneTerms V := let ⟨l, z, o, _, hΦ⟩ := h; ⟨l, z, o, hΦ.isZeroOneTerms⟩

/-- Every class with definable factor congruences is semidegenerate. -/
theorem HasDefinableFactorCongruences.isSemidegenerateClass
    (h : HasDefinableFactorCongruences V) : IsSemidegenerateClass V :=
  h.hasZeroOneTerms.isSemidegenerateClass

/-- Closed `(zeroT, oneT, Φ)` defining closed factor congruences yields unary zero-one terms
`(closedToUnaryTuple zeroT, closedToUnaryTuple oneT)`. -/
theorem DefinesClosedFactorCongruences.isZeroOneTerms {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedFactorCongruences V zeroT oneT Φ) :
    IsZeroOneTerms V (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) :=
  ((definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
    zeroT oneT Φ).mp hΦ).isZeroOneTerms

/-- Every class with closed definable factor congruences admits unary zero-one terms. -/
theorem HasClosedDefinableFactorCongruences.hasZeroOneTerms
    (h : HasClosedDefinableFactorCongruences V) : HasZeroOneTerms V :=
  h.hasDefinableFactorCongruences.hasZeroOneTerms

/-- Every class with closed definable factor congruences is semidegenerate. -/
theorem HasClosedDefinableFactorCongruences.isSemidegenerateClass
    (h : HasClosedDefinableFactorCongruences V) : IsSemidegenerateClass V :=
  h.hasZeroOneTerms.isSemidegenerateClass

/-- On any member `Q` of an equational variety `V` where `(zeroT, oneT, Φ)` defines factor
congruences, `Φ(x, y, zeroT^Q(w))` holds iff `x = y`. -/
theorem DefinesFactorCongruences.realize_zero_iff (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit} (hΦ : DefinesFactorCongruences V zeroT oneT Φ)
    {Q : Bundled.{w} L.Structure} (hQ : Q ∈ V) (x y w : Q) :
    Φ.Realize (dfcValuation x y (evalUnaryTuple zeroT w)) ↔ x = y := by
  let e : Q ≃[L] Q × ULift.{w} PUnit.{1} := Equiv.prodULiftPUnit.symm
  have hequiv := StrongHomClass.realize_formula e Φ
    (v := dfcValuation x y (evalUnaryTuple zeroT w))
  have hcomp : e ∘ evalUnaryTuple zeroT w =
      prodTuple (evalUnaryTuple zeroT w) (evalUnaryTuple oneT ⟨PUnit.unit⟩) :=
    funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
  rw [← hequiv, comp_dfcValuation, hcomp]
  exact hΦ Q hQ (Bundled.of (c := L.Structure) (ULift.{w} PUnit.{1})) hV.uliftPUnit_mem
    x y w ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ ⟨PUnit.unit⟩

/-- On any member `Q` of an equational variety `V` where closed `(zeroT, oneT, Φ)` defines closed
factor congruences, `Φ(x, y, zeroT^Q)` holds iff `x = y`. -/
theorem DefinesClosedFactorCongruences.realize_zero_iff (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Empty} (hΦ : DefinesClosedFactorCongruences V zeroT oneT Φ)
    {Q : Bundled.{w} L.Structure} (hQ : Q ∈ V) (x y : Q) :
    Φ.Realize (dfcValuation x y (evalClosedTuple (A := Q) zeroT)) ↔ x = y := by
  have h' := (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
    zeroT oneT Φ).mp hΦ
  simpa only [evalUnaryTuple_closedToUnaryTuple] using h'.realize_zero_iff hV hQ x y x

private lemma factors_mem_of_equiv_nonempty (hV : IsEquationalVariety V)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {A₁ A₂ : Type w} [L.Structure A₁] [L.Structure A₂]
    (f : A ≃[L] A₁ × A₂) (lam : A) :
    Bundled.of (c := L.Structure) A₁ ∈ V ∧ Bundled.of (c := L.Structure) A₂ ∈ V :=
  ⟨hV.surjective_mem hA ((Hom.fst L A₁ A₂).comp f.toHom) fun a₁ ↦
      ⟨f.symm (a₁, (f lam).2), by simp⟩,
   hV.surjective_mem hA ((Hom.snd L A₁ A₂).comp f.toHom) fun a₂ ↦
      ⟨f.symm ((f lam).1, a₂), by simp⟩⟩

private lemma realize_dfcValuation_iff_fst_eq (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit} (hΦ : DefinesFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {A₁ A₂ : Type w} [L.Structure A₁] [L.Structure A₂]
    (f : A ≃[L] A₁ × A₂) {lam : A} {e : Fin l → A}
    (hf : f ∘ e = prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2))
    (x y : A) : Φ.Realize (dfcValuation x y e) ↔ (f x).1 = (f y).1 := by
  obtain ⟨hA₁, hA₂⟩ := factors_mem_of_equiv_nonempty hV hA f lam
  have hequiv := StrongHomClass.realize_formula f Φ (v := dfcValuation x y e)
  rw [← hequiv, comp_dfcValuation, hf]
  exact hΦ (Bundled.of (c := L.Structure) A₁) hA₁ (Bundled.of (c := L.Structure) A₂) hA₂
    (f x).1 (f y).1 (f lam).1 (f x).2 (f y).2 (f lam).2

/-- **Central-Element Characterization of Factor Congruences (Unary Case)**: over an algebraic
language `L`, in any member `A` of an equational variety `V` with factor congruences defined by
`(zeroT, oneT, Φ)`, and for any `lam : A`, `θ` is a factor congruence on `A` iff `θ` is defined by
`Φ(·, ·, e)` for some `lam`-central tuple `e : Fin l → A`. -/
theorem DefinesFactorCongruences.isFactorCongruence_iff_exists_isLambdaCentralElement
    [L.IsAlgebraic] (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesFactorCongruences V zeroT oneT Φ) {A : Bundled.{w} L.Structure} (hA : A ∈ V)
    (lam : A) (θ : L.Congruence A) :
    θ.IsFactorCongruence ↔
      ∃ e : Fin l → A, IsLambdaCentralElement zeroT oneT lam e ∧
        ∀ x y : A, θ x y ↔ Φ.Realize (dfcValuation x y e) := by
  constructor
  · rintro ⟨θ', hpair⟩
    let f : A ≃[L] θ.Quotient × θ'.Quotient := hpair.quotientProdEquiv
    let e : Fin l → A := fun i ↦
      f.symm (prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2) i)
    have hf : f ∘ e =
        prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2) :=
      funext fun i ↦ f.apply_symm_apply _
    refine ⟨e, ⟨θ.Quotient, θ'.Quotient, inferInstance, inferInstance, f, hf⟩, fun x y ↦ ?_⟩
    rw [realize_dfcValuation_iff_fst_eq hV hΦ hA f hf x y]; exact θ.quotMk_eq_iff.symm
  · rintro ⟨e, ⟨A₁, A₂, _, _, f, hf⟩, hθ⟩
    have heq : θ = (Congruence.fstKer L A₁ A₂).comap f.toHom := by
      ext x y; rw [hθ x y, realize_dfcValuation_iff_fst_eq hV hΦ hA f hf x y]; rfl
    rw [heq]
    exact ⟨(Congruence.sndKer L A₁ A₂).comap f.toHom,
      Congruence.isFactorPair_iff_exists_prod_equiv.mpr
        ⟨A₁, A₂, inferInstance, inferInstance, f, rfl, rfl⟩⟩

/-- **Central-Element Characterization of Factor Congruences (Closed Case)**: over an algebraic
language `L`, in any member `A` of an equational variety `V` with closed factor congruences
defined by `(zeroT, oneT, Φ)`, `θ` is a factor congruence on `A` iff `θ` is defined by
`Φ(·, ·, e)` for some central tuple `e : Fin l → A`. -/
theorem DefinesClosedFactorCongruences.isFactorCongruence_iff_exists_isCentralElement
    [L.IsAlgebraic] (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedFactorCongruences V zeroT oneT Φ) {A : Bundled.{w} L.Structure}
    (hA : A ∈ V) (θ : L.Congruence A) :
    θ.IsFactorCongruence ↔
      ∃ e : Fin l → A, IsCentralElement zeroT oneT e ∧
        ∀ x y : A, θ x y ↔ Φ.Realize (dfcValuation x y e) := by
  by_cases hne : Nonempty A
  · rcases hne with ⟨lam⟩
    have h' := (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
      zeroT oneT Φ).mp hΦ
    simpa only [isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple zeroT oneT lam] using
      h'.isFactorCongruence_iff_exists_isLambdaCentralElement hV hA lam θ
  · have hemp : IsEmpty A := not_nonempty_iff.mp hne
    refine ⟨fun _ ↦ ⟨evalClosedTuple (A := A) zeroT,
        isCentralElement_evalClosedTuple_zero zeroT oneT, fun x ↦ hemp.elim x⟩, fun _ ↦ ?_⟩
    have hbot : θ = ⊥ := Congruence.ext fun x ↦ hemp.elim x
    exact hbot ▸ Congruence.isFactorCongruence_bot

end ZeroOneAndDefinability

/-! ### 5. Surjective-Preserved Finite Generation and Compactness -/

section SurjectivePreservedCompactness
variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)} {l : ℕ}
  {Φ : L.Formula (Fin 2 ⊕ Fin l)}

/-- **Finite Generation of First Projection Kernel**: under surjective-preserved definable factor
congruences `(zeroT, oneT, Φ)` on an equational variety `V`, `Congruence.fstKer L A B` is generated
by the `l` pairs `(zeroT^{A × B}(e, f)_i, (zeroT^A(e)_i, oneT^B(f)_i))`. -/
theorem DefinesSurjectivePreservedFactorCongruences.fstKer_eq_conGenSet
    (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ V) (hB : B ∈ V) (e : A) (f : B) :
    Congruence.fstKer L A B =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalUnaryTuple zeroT (e, f) i,
          prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f) i)) := by
  let g : Fin l → (A × B) × (A × B) := fun i ↦
    (evalUnaryTuple zeroT (e, f) i,
      prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f) i)
  let ψ : L.Congruence (A × B) := Congruence.conGenSet (L := L) (Set.range g)
  refine le_antisymm ?_ (Congruence.conGenSet_le_iff.mpr ?_)
  · rintro ⟨a, b⟩ ⟨c, d⟩ (h : a = c)
    have hreal : Φ.Realize (dfcValuation (a, b) (c, d)
        (prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f))) :=
      (hΦ.1 A hA B hB a c e b d f).mpr h
    have hQ : Bundled.of (c := L.Structure) ψ.Quotient ∈ V :=
      hV.quotient_mem (hV.prod_mem hA hB) ψ
    have hpush := hΦ.2 ψ.quotMk ψ.quotMk_surjective _ hreal
    rw [comp_dfcValuation] at hpush
    have hparam : ψ.quotMk ∘ prodTuple (evalUnaryTuple zeroT e) (evalUnaryTuple oneT f) =
        evalUnaryTuple zeroT (ψ.quotMk (e, f)) := funext fun i ↦
      (ψ.quotMk_eq_iff.mpr (ψ.symm (Congruence.le_conGenSet_of_mem ⟨i, rfl⟩))).trans
        (congrFun (map_evalUnaryTuple ψ.quotMk zeroT (e, f)) i)
    rw [hparam] at hpush
    exact ψ.quotMk_eq_iff.mp
      ((hΦ.1.realize_zero_iff hV hQ (ψ.quotMk (a, b)) (ψ.quotMk (c, d)) (ψ.quotMk (e, f))).mp
        hpush)
  · rintro _ ⟨i, rfl⟩
    change (evalUnaryTuple zeroT (e, f) i).1 = evalUnaryTuple zeroT e i
    rw [evalUnaryTuple_prod, prodTuple_apply]

/-- **Finite Generation of Second Projection Kernel**: under surjective-preserved definable factor
congruences `(zeroT, oneT, Φ)` on `V`, `Congruence.sndKer L A B` is generated by the `l` pairs
`(zeroT^{A × B}(e, f)_i, (oneT^A(e)_i, zeroT^B(f)_i))`. -/
theorem DefinesSurjectivePreservedFactorCongruences.sndKer_eq_conGenSet
    (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ V) (hB : B ∈ V) (e : A) (f : B) :
    Congruence.sndKer L A B =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalUnaryTuple zeroT (e, f) i,
          prodTuple (evalUnaryTuple oneT e) (evalUnaryTuple zeroT f) i)) := by
  let sw : B × A ≃[L] A × B := Equiv.prodComm
  have hpush := congrArg sw.congruenceOrderIso (hΦ.fstKer_eq_conGenSet hV hB hA f e)
  have hleft : sw.congruenceOrderIso (Congruence.fstKer L B A) = Congruence.sndKer L A B := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  rw [hleft, sw.congruenceOrderIso_conGenSet] at hpush
  rw [hpush]; congr 1; ext ⟨p, q⟩
  simp only [Set.mem_image, Set.mem_range, Prod.map_apply, exists_exists_eq_and]
  refine exists_congr fun i ↦ ?_
  have h1 : sw (evalUnaryTuple zeroT (f, e) i) = evalUnaryTuple zeroT (e, f) i :=
    congrFun (map_evalUnaryTuple sw zeroT (f, e)) i
  rw [h1]; rfl

/-- Closed-term version of finite generation of `Congruence.fstKer L A B`. -/
theorem DefinesClosedSurjectivePreservedFactorCongruences.fstKer_eq_conGenSet
    (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ V) (hB : B ∈ V) :
    Congruence.fstKer L A B =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalClosedTuple (A := A × B) zeroT i,
          prodTuple (evalClosedTuple (A := A) zeroT) (evalClosedTuple (A := B) oneT) i)) := by
  by_cases hne : Nonempty (A × B)
  · rcases hne with ⟨⟨e, f⟩⟩
    have h' : DefinesSurjectivePreservedFactorCongruences V
        (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
      ⟨(definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
        zeroT oneT Φ).mp hΦ.1, hΦ.2⟩
    simpa only [evalUnaryTuple_closedToUnaryTuple] using h'.fstKer_eq_conGenSet hV hA hB e f
  · exact Congruence.ext fun p _ ↦ (not_nonempty_iff.mp hne).elim p

/-- Closed-term version of finite generation of `Congruence.sndKer L A B`. -/
theorem DefinesClosedSurjectivePreservedFactorCongruences.sndKer_eq_conGenSet
    (hV : IsEquationalVariety V) {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A B : Bundled.{w} L.Structure} (hA : A ∈ V) (hB : B ∈ V) :
    Congruence.sndKer L A B =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalClosedTuple (A := A × B) zeroT i,
          prodTuple (evalClosedTuple (A := A) oneT) (evalClosedTuple (A := B) zeroT) i)) := by
  by_cases hne : Nonempty (A × B)
  · rcases hne with ⟨⟨e, f⟩⟩
    have h' : DefinesSurjectivePreservedFactorCongruences V
        (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
      ⟨(definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
        zeroT oneT Φ).mp hΦ.1, hΦ.2⟩
    simpa only [evalUnaryTuple_closedToUnaryTuple] using h'.sndKer_eq_conGenSet hV hA hB e f
  · exact Congruence.ext fun p _ ↦ (not_nonempty_iff.mp hne).elim p

private lemma conGenSet_eq_comap_fstKer_of_isLambdaCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {A₁ A₂ : Type w} [L.Structure A₁] [L.Structure A₂]
    (f : A ≃[L] A₁ × A₂) {lam : A} {e : Fin l → A}
    (hf : f ∘ e = prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2)) :
    f.symm.congruenceOrderIso (Congruence.fstKer L A₁ A₂) =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalUnaryTuple zeroT lam i, e i)) := by
  obtain ⟨hA₁, hA₂⟩ := factors_mem_of_equiv_nonempty hV hA f lam
  have hfst : Congruence.fstKer L A₁ A₂ =
      Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalUnaryTuple zeroT (f lam) i,
          prodTuple (evalUnaryTuple zeroT (f lam).1) (evalUnaryTuple oneT (f lam).2) i)) :=
    hΦ.fstKer_eq_conGenSet hV hA₁ hA₂ (f lam).1 (f lam).2
  have hpush := congrArg f.symm.congruenceOrderIso hfst
  rw [f.symm.congruenceOrderIso_conGenSet] at hpush
  rw [hpush]; congr 1; ext ⟨p, q⟩
  simp only [Set.mem_image, Set.mem_range, Prod.map_apply, exists_exists_eq_and]
  refine exists_congr fun i ↦ ?_
  have h1 : f.symm (evalUnaryTuple zeroT (f lam) i) = evalUnaryTuple zeroT lam i := by
    simpa only [Function.comp_apply, f.symm_apply_apply] using
      congrFun (map_evalUnaryTuple f.symm zeroT (f lam)) i
  have h2 : f.symm (prodTuple (evalUnaryTuple zeroT (f lam).1)
      (evalUnaryTuple oneT (f lam).2) i) = e i := by
    rw [← congrFun hf i, Function.comp_apply, f.symm_apply_apply]
  rw [h1, h2]

namespace DefinesSurjectivePreservedFactorCongruences
/-- Under surjective-preserved definable factor congruences on `V`, any congruence `θ` on `A ∈ V`
defined by `Φ(·, ·, e)` at a `lam`-central tuple `e` equals
`conGenSet {(zeroT^A(lam)_i, e_i) : i < l}`. -/
theorem eq_conGenSet_of_isLambdaCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {lam : A} {e : Fin l → A}
    (he : IsLambdaCentralElement zeroT oneT lam e) {θ : L.Congruence A}
    (hθ : ∀ x y : A, θ x y ↔ Φ.Realize (dfcValuation x y e)) :
    θ = Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
      (evalUnaryTuple zeroT lam i, e i)) := by
  rcases he with ⟨A₁, A₂, _, _, f, hf⟩
  have hθeq : θ = f.symm.congruenceOrderIso (Congruence.fstKer L A₁ A₂) := by
    ext x y; rw [hθ x y, realize_dfcValuation_iff_fst_eq hV hΦ.1 hA f hf x y]; rfl
  exact hθeq.trans (conGenSet_eq_comap_fstKer_of_isLambdaCentralElement hV hΦ hA f hf)

/-- Under surjective-preserved definable factor congruences on `V`, for any `lam`-central tuple `e`
in `A ∈ V`, `conGenSet {(zeroT^A(lam)_i, e_i) : i < l}` is a factor congruence on `A`. -/
theorem isFactorCongruence_conGenSet_of_isLambdaCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {lam : A} {e : Fin l → A}
    (he : IsLambdaCentralElement zeroT oneT lam e) :
    (Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
      (evalUnaryTuple zeroT lam i, e i))).IsFactorCongruence := by
  rcases he with ⟨A₁, A₂, _, _, f, hf⟩
  rw [← conGenSet_eq_comap_fstKer_of_isLambdaCentralElement hV hΦ hA f hf,
    f.symm.isFactorCongruence_congruenceOrderIso_iff]
  exact ⟨Congruence.sndKer L A₁ A₂, Congruence.isFactorPair_fstKer_sndKer L A₁ A₂⟩

/-- Under surjective-preserved definable factor congruences on `V`, for any `lam`-central tuple `e`
in `A ∈ V`, `θ := conGenSet {(zeroT^A(lam)_i, e_i) : i < l}` is a compact factor congruence defined
by `Φ(·, ·, e)`. -/
theorem isCompactElement_conGenSet_of_isLambdaCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Unit}
    (hΦ : DefinesSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {lam : A} {e : Fin l → A}
    (he : IsLambdaCentralElement zeroT oneT lam e) :
    let θ := Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
      (evalUnaryTuple zeroT lam i, e i))
    IsCompactElement θ ∧ θ.IsFactorCongruence ∧
      ∀ x y : A, θ x y ↔ Φ.Realize (dfcValuation x y e) := by
  rcases he with ⟨A₁, A₂, _, _, f, hf⟩
  have heq := conGenSet_eq_comap_fstKer_of_isLambdaCentralElement hV hΦ hA f hf
  refine ⟨Congruence.isCompactElement_conGenSet_range _, ?_, fun x y ↦ ?_⟩
  · rw [← heq, f.symm.isFactorCongruence_congruenceOrderIso_iff]
    exact ⟨Congruence.sndKer L A₁ A₂, Congruence.isFactorPair_fstKer_sndKer L A₁ A₂⟩
  · rw [← heq, realize_dfcValuation_iff_fst_eq hV hΦ.1 hA f hf x y]; rfl
end DefinesSurjectivePreservedFactorCongruences

namespace DefinesClosedSurjectivePreservedFactorCongruences
/-- Closed-term version: under closed surjective-preserved definable factor congruences on `V`, any
congruence `θ` on `A ∈ V` defined by `Φ(·, ·, e)` at a central tuple `e` equals
`conGenSet {(zeroT^A_i, e_i) : i < l}`. -/
theorem eq_conGenSet_of_isCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {e : Fin l → A}
    (he : IsCentralElement zeroT oneT e) {θ : L.Congruence A}
    (hθ : ∀ x y : A, θ x y ↔ Φ.Realize (dfcValuation x y e)) :
    θ = Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
      (evalClosedTuple (A := A) zeroT i, e i)) := by
  by_cases hne : Nonempty A
  · rcases hne with ⟨lam⟩
    have h' : DefinesSurjectivePreservedFactorCongruences V
        (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
      ⟨(definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
        zeroT oneT Φ).mp hΦ.1, hΦ.2⟩
    have he' := (isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple
      zeroT oneT lam e).mp he
    simpa only [evalUnaryTuple_closedToUnaryTuple] using
      h'.eq_conGenSet_of_isLambdaCentralElement hV hA he' hθ
  · exact Congruence.ext fun x _ ↦ (not_nonempty_iff.mp hne).elim x

/-- Closed-term version: under closed surjective-preserved definable factor congruences on `V`, for
any central tuple `e` in `A ∈ V`, `conGenSet {(zeroT^A_i, e_i) : i < l}` is a factor congruence on
`A`. -/
theorem isFactorCongruence_conGenSet_of_isCentralElement (hV : IsEquationalVariety V)
    {zeroT oneT : Fin l → L.Term Empty}
    (hΦ : DefinesClosedSurjectivePreservedFactorCongruences V zeroT oneT Φ)
    {A : Bundled.{w} L.Structure} (hA : A ∈ V) {e : Fin l → A}
    (he : IsCentralElement zeroT oneT e) :
    (Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
      (evalClosedTuple (A := A) zeroT i, e i))).IsFactorCongruence := by
  by_cases hne : Nonempty A
  · rcases hne with ⟨lam⟩
    have h' : DefinesSurjectivePreservedFactorCongruences V
        (closedToUnaryTuple zeroT) (closedToUnaryTuple oneT) Φ :=
      ⟨(definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple
        zeroT oneT Φ).mp hΦ.1, hΦ.2⟩
    have he' := (isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple
      zeroT oneT lam e).mp he
    simpa only [evalUnaryTuple_closedToUnaryTuple] using
      h'.isFactorCongruence_conGenSet_of_isLambdaCentralElement hV hA he'
  · have hbot : Congruence.conGenSet (L := L) (Set.range fun i : Fin l ↦
        (evalClosedTuple (A := A) zeroT i, e i)) = ⊥ :=
      Congruence.ext fun x _ ↦ (not_nonempty_iff.mp hne).elim x
    exact hbot ▸ Congruence.isFactorCongruence_bot
end DefinesClosedSurjectivePreservedFactorCongruences

/-- **Sánchez Terraf–Vaggione Compactness Theorem**: over an algebraic language `L`, every
equational variety `V` with surjective-homomorphism-preserved definable factor congruences has
compact factor congruences. -/
theorem HasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass [L.IsAlgebraic]
    (h : HasSurjectivePreservedFactorCongruences V) (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V := by
  rcases h with ⟨_, _, _, _, hΦ⟩
  rw [hV.hasCompactFactorCongruencesClass_iff_forall_isCompactElement_fstKer]
  intro A hA B hB
  by_cases hne : Nonempty (A × B)
  · rcases hne with ⟨⟨e, f⟩⟩
    rw [hΦ.fstKer_eq_conGenSet hV hA hB e f]
    exact Congruence.isCompactElement_conGenSet_range _
  · have : IsEmpty (A × B) := not_nonempty_iff.mp hne
    exact Subsingleton.elim (Congruence.fstKer L A B) ⊥ ▸ IsCompactElement.bot

/-- Over an algebraic language `L`, every equational variety `V` with closed surjective-preserved
definable factor congruences has compact factor congruences. -/
theorem HasClosedSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass
    [L.IsAlgebraic] (h : HasClosedSurjectivePreservedFactorCongruences V)
    (hV : IsEquationalVariety V) : HasCompactFactorCongruencesClass V :=
  h.hasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass hV

/-- Over an algebraic language `L`, every equational variety `V` with positive definable factor
congruences has compact factor congruences. -/
theorem HasPositiveDefinableFactorCongruences.hasCompactFactorCongruencesClass [L.IsAlgebraic]
    (h : HasPositiveDefinableFactorCongruences V) (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V :=
  h.hasSurjectivePreservedFactorCongruences.hasCompactFactorCongruencesClass hV

/-- Over an algebraic language `L`, every equational variety `V` with closed positive definable
factor congruences has compact factor congruences. -/
theorem HasClosedPositiveDefinableFactorCongruences.hasCompactFactorCongruencesClass
    [L.IsAlgebraic] (h : HasClosedPositiveDefinableFactorCongruences V)
    (hV : IsEquationalVariety V) : HasCompactFactorCongruencesClass V :=
  h.hasPositiveDefinableFactorCongruences.hasCompactFactorCongruencesClass hV

end SurjectivePreservedCompactness

/-! ### 6. Concrete Central-Element and Definable Factor Congruence Witnesses -/

section ConcreteWitnesses

/-- Atomic formula `x * z₀ = y * z₀` over `mulZeroOneLanguage` defining factor congruences on
`mulZeroOneVariety`. -/
def mulZeroOneDFCFormula : mulZeroOneLanguage.Formula (Fin 2 ⊕ Fin 1) :=
  Term.equal (Term.func mulBinOp ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)])
    (Term.func mulBinOp ![Term.var (Sum.inl 1), Term.var (Sum.inr 0)])

/-- Definitional unfolding of `mulZeroOneDFCFormula`. -/
theorem mulZeroOneDFCFormula_def :
    mulZeroOneDFCFormula =
      Term.equal (Term.func mulBinOp ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)])
        (Term.func mulBinOp ![Term.var (Sum.inl 1), Term.var (Sum.inr 0)]) := rfl

@[simp, grind =] theorem realize_mulZeroOneDFCFormula {M : Type*} [mulZeroOneLanguage.Structure M]
    (v : Fin 2 ⊕ Fin 1 → M) :
    mulZeroOneDFCFormula.Realize v ↔
      Structure.funMap mulBinOp ![v (Sum.inl 0), v (Sum.inr 0)] =
        Structure.funMap mulBinOp ![v (Sum.inl 1), v (Sum.inr 0)] := by
  simp only [mulZeroOneDFCFormula_def, Formula.realize_equal, Term.realize_func]
  refine Iff.of_eq (congrArg₂ Eq ?_ ?_)
  · exact congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl)
  · exact congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl)

/-- `mulZeroOneDFCFormula` (`x * z₀ = y * z₀`) is atomic. -/
theorem isAtomic_mulZeroOneDFCFormula : mulZeroOneDFCFormula.IsAtomic :=
  BoundedFormula.IsAtomic.equal _ _

private lemma mulZeroOneVariety_mul_zero {A : Bundled.{w} mulZeroOneLanguage.Structure}
    (hA : A ∈ mulZeroOneVariety) (a : A) :
    Structure.funMap mulBinOp ![a, (mulZeroConst : A)] = (mulZeroConst : A) := by
  have h := hA _ (.inl rfl) fun _ ↦ a
  simp only [Term.realize_func, Term.realize_constants] at h
  exact (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> simp)).trans h

private lemma mulZeroOneVariety_mul_one {A : Bundled.{w} mulZeroOneLanguage.Structure}
    (hA : A ∈ mulZeroOneVariety) (a : A) :
    Structure.funMap mulBinOp ![a, (mulOneConst : A)] = a := by
  have h := hA _ (.inr rfl) fun _ ↦ a
  simp only [Term.realize_func, Term.realize_var] at h
  exact (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> simp)).trans h

private lemma mulZeroOne_prod_funMap {A : Type w} {B : Type w'}
    [mulZeroOneLanguage.Structure A] [mulZeroOneLanguage.Structure B]
    (a₁ a₂ : A) (b₁ b₂ : B) :
    Structure.funMap mulBinOp ![(a₁, b₁), (a₂, b₂)] =
      (Structure.funMap mulBinOp ![a₁, a₂], Structure.funMap mulBinOp ![b₁, b₂]) :=
  Prod.ext (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl))
    (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl))

private lemma closedToUnaryTuple_mulOneConst :
    closedToUnaryTuple (fun _ : Fin 1 ↦ (mulOneConst.term : mulZeroOneLanguage.Term Empty)) =
      fun _ : Fin 1 ↦ (mulOneConst.term : mulZeroOneLanguage.Term Unit) :=
  funext fun _ ↦ congrArg (Term.func mulOneConst) (funext fun i ↦ i.elim0)

private lemma closedToUnaryTuple_mulZeroConst :
    closedToUnaryTuple (fun _ : Fin 1 ↦ (mulZeroConst.term : mulZeroOneLanguage.Term Empty)) =
      fun _ : Fin 1 ↦ (mulZeroConst.term : mulZeroOneLanguage.Term Unit) :=
  funext fun _ ↦ congrArg (Term.func mulZeroConst) (funext fun i ↦ i.elim0)

/-- `((1), (0), x * z₀ = y * z₀)` defines closed factor congruences on `mulZeroOneVariety` in
every universe `w`. -/
theorem definesClosedFactorCongruences_mulZeroOneVariety :
    DefinesClosedFactorCongruences mulZeroOneVariety.{w}
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      mulZeroOneDFCFormula := by
  intro A hA B hB a c b d
  rw [realize_mulZeroOneDFCFormula, dfcValuation_inl_zero, dfcValuation_inl_one,
    dfcValuation_inr, prodTuple_apply, evalClosedTuple_apply, evalClosedTuple_apply,
    Term.realize_constants, Term.realize_constants, mulZeroOne_prod_funMap,
    mulZeroOne_prod_funMap, mulZeroOneVariety_mul_one hA a, mulZeroOneVariety_mul_one hA c,
    mulZeroOneVariety_mul_zero hB b, mulZeroOneVariety_mul_zero hB d]
  simp

/-- `((1), (0), x * z₀ = y * z₀)` defines unary factor congruences on `mulZeroOneVariety` in
every universe `w`. -/
theorem definesFactorCongruences_mulZeroOneVariety :
    DefinesFactorCongruences mulZeroOneVariety.{w}
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      mulZeroOneDFCFormula := by
  rw [← closedToUnaryTuple_mulOneConst, ← closedToUnaryTuple_mulZeroConst]
  exact (definesClosedFactorCongruences_iff_definesFactorCongruences_closedToUnaryTuple _ _ _).mp
    definesClosedFactorCongruences_mulZeroOneVariety

/-- `mulZeroOneVariety` has closed positive definable factor congruences in every universe `w`. -/
theorem hasClosedPositiveDefinableFactorCongruences_mulZeroOneVariety :
    HasClosedPositiveDefinableFactorCongruences mulZeroOneVariety.{w} :=
  ⟨1, fun _ ↦ mulOneConst.term, fun _ ↦ mulZeroConst.term, mulZeroOneDFCFormula,
    definesClosedFactorCongruences_mulZeroOneVariety, isAtomic_mulZeroOneDFCFormula.isPositive⟩

/-- `mulZeroOneVariety` has positive definable factor congruences in every universe `w`. -/
theorem hasPositiveDefinableFactorCongruences_mulZeroOneVariety :
    HasPositiveDefinableFactorCongruences mulZeroOneVariety.{w} :=
  HasClosedPositiveDefinableFactorCongruences.hasPositiveDefinableFactorCongruences
    hasClosedPositiveDefinableFactorCongruences_mulZeroOneVariety

/-- Falsum `⊥` does not define closed factor congruences on `mulZeroOneVariety` for any closed
tuples `zeroT, oneT`. -/
theorem not_definesClosedFactorCongruences_bot_mulZeroOneVariety {l : ℕ}
    (zeroT oneT : Fin l → mulZeroOneLanguage.Term Empty) :
    ¬ DefinesClosedFactorCongruences mulZeroOneVariety.{w} zeroT oneT
      (⊥ : mulZeroOneLanguage.Formula (Fin 2 ⊕ Fin l)) := by
  intro h
  have hbot := (h (Bundled.of (c := mulZeroOneLanguage.Structure) (ULift.{w} ℤ))
    uliftInt_mem_mulZeroOneVariety
    (Bundled.of (c := mulZeroOneLanguage.Structure) (ULift.{w} ℤ))
    uliftInt_mem_mulZeroOneVariety (ULift.up 0) (ULift.up 0) (ULift.up 0) (ULift.up 0)).mpr rfl
  exact BoundedFormula.realize_bot.mp hbot

/-- In `ℤ × ℤ` over `mulZeroOneLanguage`, the 1-tuple `((1, 0))` is central for `((1), (0))`. -/
theorem isCentralElement_int_prod_one_zero :
    IsCentralElement (L := mulZeroOneLanguage)
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      (fun _ : Fin 1 ↦ ((1 : ℤ), (0 : ℤ))) :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, Equiv.refl mulZeroOneLanguage (ℤ × ℤ),
    funext fun _ ↦ rfl⟩

/-- In `ℤ × ℤ` over `mulZeroOneLanguage`, the 1-tuple `((1, 0))` is `(0, 0)`-central for
`((1), (0))`. -/
theorem isLambdaCentralElement_int_prod_one_zero :
    IsLambdaCentralElement (L := mulZeroOneLanguage)
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      ((0 : ℤ), (0 : ℤ)) (fun _ : Fin 1 ↦ ((1 : ℤ), (0 : ℤ))) := by
  rw [← closedToUnaryTuple_mulOneConst, ← closedToUnaryTuple_mulZeroConst,
    ← isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple]
  exact isCentralElement_int_prod_one_zero

/-- In `ℤ × ℤ` over `mulZeroOneLanguage`, the 1-tuple `((0, 2))` is not central for
`((1), (0))`. -/
theorem not_isCentralElement_int_prod_zero_two :
    ¬ IsCentralElement (L := mulZeroOneLanguage)
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      (fun _ : Fin 1 ↦ ((0 : ℤ), (2 : ℤ))) := by
  rw [isCentralElement_iff_exists_isFactorPair]
  rintro ⟨θ, θ', hpair, h0, h1⟩
  have hθ : θ ((0 : ℤ), (2 : ℤ)) ((1 : ℤ), (1 : ℤ)) := h0 0
  have hθ' : θ' ((0 : ℤ), (2 : ℤ)) ((0 : ℤ), (0 : ℤ)) := h1 0
  have hmul : θ ((0 : ℤ), (4 : ℤ)) ((0 : ℤ), (2 : ℤ)) := by
    have hstep := θ.fun_equiv mulBinOp (x := ![((0 : ℤ), (2 : ℤ)), ((0 : ℤ), (2 : ℤ))])
      (y := ![((0 : ℤ), (2 : ℤ)), ((1 : ℤ), (1 : ℤ))]) fun i ↦ by
        fin_cases i; exacts [θ.refl _, hθ]
    rw [mulZeroOne_prod_funMap, mulZeroOne_prod_funMap] at hstep
    exact hstep
  have hmul' : θ' ((0 : ℤ), (4 : ℤ)) ((0 : ℤ), (2 : ℤ)) := by
    have hstep := θ'.fun_equiv mulBinOp (x := ![((0 : ℤ), (2 : ℤ)), ((0 : ℤ), (2 : ℤ))])
      (y := ![((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (2 : ℤ))]) fun i ↦ by
        fin_cases i; exacts [hθ', θ'.refl _]
    rw [mulZeroOne_prod_funMap, mulZeroOne_prod_funMap] at hstep
    exact θ'.trans hstep (θ'.symm hθ')
  have hinf : (θ ⊓ θ') ((0 : ℤ), (4 : ℤ)) ((0 : ℤ), (2 : ℤ)) := ⟨hmul, hmul'⟩
  rw [hpair.1, Congruence.bot_rel] at hinf
  exact absurd (congrArg Prod.snd hinf) (by decide)

/-- In `ℤ × ℤ` over `mulZeroOneLanguage`, the 1-tuple `((0, 2))` is not `(0, 0)`-central for
`((1), (0))`. -/
theorem not_isLambdaCentralElement_int_prod_zero_two :
    ¬ IsLambdaCentralElement (L := mulZeroOneLanguage)
      (fun _ : Fin 1 ↦ mulOneConst.term) (fun _ : Fin 1 ↦ mulZeroConst.term)
      ((0 : ℤ), (0 : ℤ)) (fun _ : Fin 1 ↦ ((0 : ℤ), (2 : ℤ))) := by
  rw [← closedToUnaryTuple_mulOneConst, ← closedToUnaryTuple_mulZeroConst,
    ← isCentralElement_iff_isLambdaCentralElement_closedToUnaryTuple]
  exact not_isCentralElement_int_prod_zero_two

/-- Over every language `L`, the trivial variety `Set.univ` does not have definable factor
congruences. -/
theorem not_hasDefinableFactorCongruences_univ {L : Language.{u, v}} :
    ¬ HasDefinableFactorCongruences (Set.univ : Set (Bundled.{w} L.Structure)) :=
  fun h ↦ not_isSemidegenerateClass_univ h.isSemidegenerateClass

/-- Over every language `L`, the trivial variety `Set.univ` does not have closed definable factor
congruences. -/
theorem not_hasClosedDefinableFactorCongruences_univ {L : Language.{u, v}} :
    ¬ HasClosedDefinableFactorCongruences (Set.univ : Set (Bundled.{w} L.Structure)) :=
  fun h ↦ not_isSemidegenerateClass_univ h.isSemidegenerateClass

end ConcreteWitnesses

end FirstOrder.Language
