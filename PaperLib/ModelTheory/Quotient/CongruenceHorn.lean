module

public import PaperLib.ModelTheory.Semantics.Preservation

import Mathlib.Data.ZMod.Basic
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Strong Congruences, Equality-Free & Relation-Signed Positive Formulas, Reduced Products, Horn
Formulas, and McKinsey's Lemma

This module develops a unified model-theoretic API for strong congruence relation transfer,
equality-free and relation-signed positive formula preservation, filter-reduced products, Horn
formulas, maximal proper filters, and McKinsey's disjunction lemma over an arbitrary first-order
language `L`:

1. **Strong first-order congruences and quotient relation transfer**
   (`congruence_relMap_quotMk_iff_of_isStrong`, `congruence_isStrong_iff_quotMk_relMap`):
   characterizes `FirstOrder.Language.Congruence.IsStrong` via relation reflection along the
   canonical quotient homomorphism `c.quotMk`.
2. **Equality-free and relation-signed positive formulas** (`IsEqualityFree`,
   `IsRelationSignedPositive`, `isRelationSignedPositive_of_isPositive`,
   `strongSurjectiveHom_realize_iff_of_isEqualityFree`,
   `strongSurjectiveHom_preserves_relationSignedPositive`, `strongBijectiveHom_realize_iff`):
   shows that strong surjective homomorphisms preserve and reflect all equality-free formulas
   (including positive and negative relational combinations) and preserve relation-signed positive
   formulas.
3. **Filter-reduced products, Horn formulas, and maximal proper filters**
   (`reducedProduct_realize_conjAtoms_iff`, `reducedProduct_preserves_strictHorn`,
   `reducedProduct_preserves_hornFormula`, `piEquivReducedProductTop`, `IsMaximalProperFilter`,
   `losTheorem_of_isMaximalProperFilter`): establishes finite-conjunction-of-atoms realization in
   `F.Product M`, preservation of strict Horn formulas under arbitrary filters and of general Horn
   formulas/theories under proper (`NeBot`) filters, the canonical isomorphism identifying the
   top-filter reduced product with the direct product, and Łoś's theorem linked to maximal proper
   filters.
4. **McKinsey's lemma on Horn disjunctions** (`mckinsey_hornDisjunction_directProduct`,
   `mckinsey_hornTheory_disjunction`): proves McKinsey's classical product argument (1943) for any
   class of structures closed under `Fin (m + 1)`-indexed direct products and deduces the semantic
   Horn-theory version directly via reduced-product preservation at the top filter.
5. **Non-vacuity and sharpness witnesses**: verifies on `ZMod 2` and `ZMod 2 × ZMod 2` that the
   field disjunction `∀ x, x = 0 ∨ x = 1` fails product closure and single-disjunct collapse, gives
   a nontrivial equational Horn-theory witness for McKinsey's lemma, and exhibits a non-strong
   congruence on `Fin 2` whose weak quotient relation fails to reflect atomic formulas.

All results are proved under standard Lean axioms.

## References

- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990 (Ch. 4, 6).
- W. Hodges, *Model Theory*, Cambridge University Press, 1993 (Ch. 1, 2, 9).
- D. Marker, *Model Theory: An Introduction*, Springer, 2002 (Ch. 1, 2).
- J. C. C. McKinsey, *The decision problem for some classes of sentences without quantifiers*,
  J. Symbolic Logic **8** (1943), 61–76.
- R. C. Lyndon, *Properties preserved under homomorphism*, Pacific J. Math. **9** (1959), 143–154.
-/

public section

namespace PaperLib.ModelTheory.Quotient

open FirstOrder FirstOrder.Language Filter

universe u v w w'

/-! ### 1. Strong First-Order Congruences and Quotient Relation Transfer -/

/-- Strong quotient relation transfer: for a strong congruence `c : L.Congruence M`, `c.quotMk`
both preserves and reflects every relation symbol of `L`. -/
theorem congruence_relMap_quotMk_iff_of_isStrong {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {c : L.Congruence M} (hc : c.IsStrong) {n : ℕ}
    (r : L.Relations n) (a : Fin n → M) :
    Structure.RelMap r (fun i ↦ c.quotMk (a i)) ↔ Structure.RelMap r a :=
  Congruence.relMap_toQuotient_of_isStrong hc r a

/-- Characterization of strong congruences: `c : L.Congruence M` is strong if and only if its
quotient projection `c.quotMk` preserves and reflects every relation symbol of `L`. -/
theorem congruence_isStrong_iff_quotMk_relMap {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) :
    c.IsStrong ↔
      ∀ {n : ℕ} (r : L.Relations n) (a : Fin n → M),
        Structure.RelMap r (fun i ↦ c.quotMk (a i)) ↔ Structure.RelMap r a := by
  refine ⟨fun hc {_} r a ↦ congruence_relMap_quotMk_iff_of_isStrong hc r a,
    fun h {_} r x y hxy ↦ ?_⟩
  have heq : (fun i ↦ c.quotMk (x i)) = fun i ↦ c.quotMk (y i) :=
    funext fun i ↦ c.quotMk_eq_iff.mpr (hxy i)
  rw [← h r x, heq, h r y]

/-! ### 2. Equality-Free and Relation-Signed Positive Formulas -/

/-- Equality-free bounded formulas: built from `⊥`, relation atoms `R(t₁, …, tₖ)`, implication `⟹`
(hence negation, conjunction, and disjunction), and universal quantification `∀'`. -/
inductive IsEqualityFree {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is equality-free. -/
  | falsum {n : ℕ} : IsEqualityFree (⊥ : L.BoundedFormula α n)
  /-- Every relation atom `R(t₁, …, tₖ)` is equality-free. -/
  | rel {n k : ℕ} (r : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
      IsEqualityFree (BoundedFormula.rel r ts)
  /-- Equality-free formulas are closed under implication `⟹`. -/
  | imp {n : ℕ} {φ ψ : L.BoundedFormula α n} (hφ : IsEqualityFree φ) (hψ : IsEqualityFree ψ) :
      IsEqualityFree (φ.imp ψ)
  /-- Equality-free formulas are closed under universal quantification `∀'`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsEqualityFree φ) :
      IsEqualityFree φ.all

/-- Negation of an equality-free formula is equality-free. -/
theorem IsEqualityFree.not {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : IsEqualityFree φ) : IsEqualityFree φ.not :=
  .imp hφ .falsum

/-- Strong homomorphisms preserve and reflect every quantifier-free equality-free formula
(arbitrary positive-negative Boolean combinations of relation atoms). -/
theorem strongHom_realize_iff_of_isQF_isEqualityFree {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hqf : φ.IsQF) (hef : IsEqualityFree φ) (f : F) (v : α → M) (xs : Fin n → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hef with
  | falsum => simp only [BoundedFormula.realize_bot]
  | rel r ts =>
    dsimp only [BoundedFormula.Realize]
    simp only [← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel f r fun i ↦ Term.realize (Sum.elim v xs) (ts i)
  | imp _ _ ih₁ ih₂ =>
    cases hqf with
    | of_isAtomic ha => cases ha
    | imp hq₁ hq₂ => simp only [BoundedFormula.realize_imp, ih₁ hq₁, ih₂ hq₂]
  | all _ =>
    cases hqf with
    | of_isAtomic ha => cases ha

/-- Strong surjective homomorphisms preserve and reflect all equality-free bounded formulas
(including all positive-negative relational formulas with arbitrary quantifiers). -/
theorem strongSurjectiveHom_realize_iff_of_isEqualityFree {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hef : IsEqualityFree φ)
    {f : F} (hf : Function.Surjective f) (v : α → M) (xs : Fin n → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hef with
  | falsum => simp only [BoundedFormula.realize_bot]
  | rel r ts =>
    dsimp only [BoundedFormula.Realize]
    simp only [← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel f r fun i ↦ Term.realize (Sum.elim v xs) (ts i)
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a ↦ (ih (Fin.snoc xs a)).mp ?_, fun h b ↦ ?_⟩
    · simpa only [Fin.comp_snoc] using h (f a)
    · obtain ⟨a, rfl⟩ := hf b
      simpa only [Fin.comp_snoc] using (ih (Fin.snoc xs a)).mpr (h a)

/-- Relation-signed positive formulas: built from `⊥`, `⊤`, atomic formulas (including equalities),
negated relation atoms `¬ R(t₁, …, tₖ)`, `⊓`, `⊔`, `∃`, and `∀`. Negated equalities `¬ (t₁ = t₂)`
are excluded because non-injective strong surjective homomorphisms (such as `ℤ → ZMod 2`) do not
preserve `x ≠ y`. -/
inductive IsRelationSignedPositive {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is relation-signed positive. -/
  | bot {n : ℕ} : IsRelationSignedPositive (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤` is relation-signed positive. -/
  | top {n : ℕ} : IsRelationSignedPositive (⊤ : L.BoundedFormula α n)
  /-- Every atomic bounded formula is relation-signed positive. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
      IsRelationSignedPositive φ
  /-- Every negated relation atom `¬ R(t₁, …, tₖ)` is relation-signed positive. -/
  | not_rel {n k : ℕ} (r : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
      IsRelationSignedPositive (BoundedFormula.rel r ts).not
  /-- Closure under conjunction `⊓`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsRelationSignedPositive φ) (hψ : IsRelationSignedPositive ψ) :
      IsRelationSignedPositive (φ ⊓ ψ)
  /-- Closure under disjunction `⊔`. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormula α n}
      (hφ : IsRelationSignedPositive φ) (hψ : IsRelationSignedPositive ψ) :
      IsRelationSignedPositive (φ ⊔ ψ)
  /-- Closure under existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsRelationSignedPositive φ) :
      IsRelationSignedPositive φ.ex
  /-- Closure under universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (hφ : IsRelationSignedPositive φ) :
      IsRelationSignedPositive φ.all

/-- Every positive formula is relation-signed positive. -/
theorem isRelationSignedPositive_of_isPositive {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsPositive) : IsRelationSignedPositive φ := by
  induction hφ with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic h => exact .of_isAtomic h
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex _ ih => exact .ex ih
  | all _ ih => exact .all ih

/-- Strong surjective homomorphisms preserve all relation-signed positive formulas (combining
positive equalities, positive and negative relation literals, `⊓`, `⊔`, `∃`, and `∀`). -/
theorem strongSurjectiveHom_preserves_relationSignedPositive {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : IsRelationSignedPositive φ)
    {f : F} (hf : Function.Surjective f) {v : α → M} {xs : Fin n → M} :
    φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | bot | top => simp
  | of_isAtomic ha => exact ha.isPositive.realize_hom_of_surjective hf
  | not_rel r ts =>
    rw [BoundedFormula.realize_not, BoundedFormula.realize_not]
    dsimp only [BoundedFormula.Realize]
    simp only [← Sum.comp_elim, HomClass.realize_term]
    intro h hr
    exact h ((StrongHomClass.map_rel f r _).mp hr)
  | inf _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_inf]
    exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_sup]
    exact Or.imp ih₁ ih₂
  | ex _ ih =>
    simp only [BoundedFormula.realize_ex]
    exact fun ⟨a, ha⟩ ↦ ⟨f a, by rw [← Fin.comp_snoc]; exact ih ha⟩
  | all _ ih =>
    simp only [BoundedFormula.realize_all]
    intro h b
    obtain ⟨a, rfl⟩ := hf b
    simpa only [Fin.comp_snoc] using ih (h a)

/-- A strong bijective homomorphism (an `L`-isomorphism) preserves and reflects every bounded
first-order formula (in particular, all quantifier-free formulas with equality). -/
theorem strongBijectiveHom_realize_iff {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [StrongHomClass L F M N]
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n)
    {f : F} (hf : Function.Bijective f) (v : α → M) (xs : Fin n → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    dsimp only [BoundedFormula.Realize]
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term]
    exact hf.1.eq_iff
  | rel r ts =>
    dsimp only [BoundedFormula.Realize]
    simp only [← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel f r fun i ↦ Term.realize (Sum.elim v xs) (ts i)
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a ↦ (ih (Fin.snoc xs a)).mp ?_, fun h b ↦ ?_⟩
    · simpa only [Fin.comp_snoc] using h (f a)
    · obtain ⟨a, rfl⟩ := hf.2 b
      simpa only [Fin.comp_snoc] using (ih (Fin.snoc xs a)).mpr (h a)

/-! ### 3. Filter-Reduced Products, Horn Formulas, and Maximal Proper Filters -/

private lemma snoc_eval_apply {ι : Type*} {M : ι → Type*} {n : ℕ}
    (xs : Fin n → ∀ i, M i) (a : ∀ i, M i) (i : ι) :
    (fun k : Fin (n + 1) ↦ (Fin.snoc xs a : Fin (n + 1) → ∀ j, M j) k i) =
      Fin.snoc (fun k ↦ xs k i) (a i) :=
  funext (Fin.lastCases (by simp) fun k ↦ by simp)

private lemma snoc_cast_eq {ι : Type*} {M : ι → Type*} {F : Filter ι} {n : ℕ}
    (xs : Fin n → ∀ i, M i) (a : ∀ i, M i) :
    Fin.snoc (fun k ↦ (xs k : F.Product M)) (a : F.Product M) =
      fun k ↦ ((Fin.snoc xs a : Fin (n + 1) → ∀ i, M i) k : F.Product M) :=
  funext (Fin.lastCases (by simp) fun k ↦ by simp)

/-- Finite conjunctions of atomic formulas hold in a reduced product `F.Product M` if and only if
they hold `F`-eventually in the factor structures `M i`. -/
theorem reducedProduct_realize_conjAtoms_iff {L : Language.{u, v}} {ι α : Type*} {n : ℕ}
    {M : ι → Type*} [∀ i, L.Structure (M i)] (F : Filter ι)
    {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms)
    (v : α → ∀ i, M i) (xs : Fin n → ∀ i, M i) :
    φ.Realize (fun a ↦ (v a : F.Product M)) (fun k ↦ (xs k : F.Product M)) ↔
      ∀ᶠ i in F, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i) := by
  induction hφ with
  | top => simp
  | of_isAtomic ha => exact ha.realize_reducedProduct v xs
  | inf _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_inf, ih₁, ih₂, Filter.eventually_and]

/-- **Reduced-Product Preservation of Strict Horn Formulas**: for *any* filter `F : Filter ι`
(without assuming `F.NeBot`), strict Horn bounded formulas holding `F`-eventually in nonempty
factors `M i` hold in `F.Product M`. -/
theorem reducedProduct_preserves_strictHorn {L : Language.{u, v}} {ι α : Type*} {n : ℕ}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (F : Filter ι)
    {φ : L.BoundedFormula α n} (hφ : φ.IsStrictHorn)
    {v : α → ∀ i, M i} {xs : Fin n → ∀ i, M i}
    (h : ∀ᶠ i in F, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)) :
    φ.Realize (fun a ↦ (v a : F.Product M)) (fun k ↦ (xs k : F.Product M)) := by
  induction hφ with
  | top => simp
  | of_isAtomic ha => exact (ha.realize_reducedProduct v xs).mpr h
  | imp_of_isConjAtoms hη _ ihψ =>
    refine BoundedFormula.realize_imp.mpr fun hη_rp ↦ ihψ ?_
    have hη_ev := (reducedProduct_realize_conjAtoms_iff F hη v xs).mp hη_rp
    exact h.mp (hη_ev.mono fun _ hηi himp ↦ BoundedFormula.realize_imp.mp himp hηi)
  | inf _ _ ih₁ ih₂ =>
    exact BoundedFormula.realize_inf.mpr
      ⟨ih₁ (h.mono fun _ hi ↦ (BoundedFormula.realize_inf.mp hi).1),
       ih₂ (h.mono fun _ hi ↦ (BoundedFormula.realize_inf.mp hi).2)⟩
  | all _ ih =>
    refine BoundedFormula.realize_all.mpr fun q ↦ ?_
    obtain ⟨a, rfl⟩ := ReducedProduct.mk_surjective L M F q
    rw [ReducedProduct.mk_apply, snoc_cast_eq]
    refine ih (xs := Fin.snoc xs a) (h.mono fun i hi ↦ ?_)
    simpa only [snoc_eval_apply] using BoundedFormula.realize_all.mp hi (a i)
  | @ex _ ψ _ ih =>
    classical
    let a : ∀ i, M i := fun i ↦
      Classical.epsilon fun y : M i ↦
        ψ.Realize (fun b ↦ v b i) (Fin.snoc (fun k ↦ xs k i) y)
    refine BoundedFormula.realize_ex.mpr ⟨(a : F.Product M), ?_⟩
    rw [snoc_cast_eq]
    refine ih (xs := Fin.snoc xs a) (h.mono fun i hi ↦ ?_)
    have hex := BoundedFormula.realize_ex.mp hi
    simpa only [snoc_eval_apply] using Classical.epsilon_spec hex

/-- **Reduced-Product Preservation of Strict Horn Sentences**: for any filter `F : Filter ι`, strict
Horn sentences holding `F`-eventually across nonempty factors hold in `F.Product M`. -/
theorem reducedProduct_preserves_strictHorn_sentence {L : Language.{u, v}} {ι : Type*}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (F : Filter ι)
    {φ : L.Sentence} (hφ : φ.IsStrictHorn) (h : ∀ᶠ i in F, M i ⊨ φ) :
    F.Product M ⊨ φ := by
  have hempty : (default : Empty → F.Product M) =
      fun a ↦ ((default : Empty → ∀ i, M i) a : F.Product M) :=
    Subsingleton.elim _ _
  have hfin : (default : Fin 0 → F.Product M) =
      fun k ↦ ((default : Fin 0 → ∀ i, M i) k : F.Product M) :=
    Subsingleton.elim _ _
  rw [Sentence.Realize, Formula.Realize, hempty, hfin]
  refine reducedProduct_preserves_strictHorn F hφ (h.mono fun i hi ↦ ?_)
  have hempty_i : (fun a : Empty ↦ (default : Empty → ∀ j, M j) a i) = default :=
    Subsingleton.elim _ _
  have hfin_i : (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, M j) k i) = default :=
    Subsingleton.elim _ _
  rwa [hempty_i, hfin_i]

/-- **Reduced-Product Preservation of Horn Formulas**: for any proper filter `[F.NeBot]`, general
Horn bounded formulas holding `F`-eventually in nonempty factors `M i` hold in `F.Product M`. -/
theorem reducedProduct_preserves_hornFormula {L : Language.{u, v}} {ι α : Type*} {n : ℕ}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (F : Filter ι) [F.NeBot] {φ : L.BoundedFormula α n} (hφ : φ.IsHorn)
    {v : α → ∀ i, M i} {xs : Fin n → ∀ i, M i}
    (h : ∀ᶠ i in F, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i)) :
    φ.Realize (fun a ↦ (v a : F.Product M)) (fun k ↦ (xs k : F.Product M)) := by
  induction hφ with
  | bot =>
    obtain ⟨_, hi⟩ := h.exists
    exact False.elim (BoundedFormula.realize_bot.mp hi)
  | top => simp
  | of_isAtomic ha => exact (ha.realize_reducedProduct v xs).mpr h
  | imp_of_isConjAtoms hη _ ihψ =>
    refine BoundedFormula.realize_imp.mpr fun hη_rp ↦ ihψ ?_
    have hη_ev := (reducedProduct_realize_conjAtoms_iff F hη v xs).mp hη_rp
    exact h.mp (hη_ev.mono fun _ hηi himp ↦ BoundedFormula.realize_imp.mp himp hηi)
  | inf _ _ ih₁ ih₂ =>
    exact BoundedFormula.realize_inf.mpr
      ⟨ih₁ (h.mono fun _ hi ↦ (BoundedFormula.realize_inf.mp hi).1),
       ih₂ (h.mono fun _ hi ↦ (BoundedFormula.realize_inf.mp hi).2)⟩
  | all _ ih =>
    refine BoundedFormula.realize_all.mpr fun q ↦ ?_
    obtain ⟨a, rfl⟩ := ReducedProduct.mk_surjective L M F q
    rw [ReducedProduct.mk_apply, snoc_cast_eq]
    refine ih (xs := Fin.snoc xs a) (h.mono fun i hi ↦ ?_)
    simpa only [snoc_eval_apply] using BoundedFormula.realize_all.mp hi (a i)
  | @ex _ ψ _ ih =>
    classical
    let a : ∀ i, M i := fun i ↦
      Classical.epsilon fun y : M i ↦
        ψ.Realize (fun b ↦ v b i) (Fin.snoc (fun k ↦ xs k i) y)
    refine BoundedFormula.realize_ex.mpr ⟨(a : F.Product M), ?_⟩
    rw [snoc_cast_eq]
    refine ih (xs := Fin.snoc xs a) (h.mono fun i hi ↦ ?_)
    have hex := BoundedFormula.realize_ex.mp hi
    simpa only [snoc_eval_apply] using Classical.epsilon_spec hex

/-- **Reduced-Product Preservation of Horn Sentences**: for any proper filter `[F.NeBot]`, Horn
sentences holding `F`-eventually across nonempty factors hold in `F.Product M`. -/
theorem reducedProduct_preserves_hornSentence {L : Language.{u, v}} {ι : Type*}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (F : Filter ι) [F.NeBot] {φ : L.Sentence} (hφ : φ.IsHorn)
    (h : ∀ᶠ i in F, M i ⊨ φ) : F.Product M ⊨ φ := by
  have hempty : (default : Empty → F.Product M) =
      fun a ↦ ((default : Empty → ∀ i, M i) a : F.Product M) :=
    Subsingleton.elim _ _
  have hfin : (default : Fin 0 → F.Product M) =
      fun k ↦ ((default : Fin 0 → ∀ i, M i) k : F.Product M) :=
    Subsingleton.elim _ _
  rw [Sentence.Realize, Formula.Realize, hempty, hfin]
  refine reducedProduct_preserves_hornFormula F hφ (h.mono fun i hi ↦ ?_)
  have hempty_i : (fun a : Empty ↦ (default : Empty → ∀ j, M j) a i) = default :=
    Subsingleton.elim _ _
  have hfin_i : (fun k : Fin 0 ↦ (default : Fin 0 → ∀ j, M j) k i) = default :=
    Subsingleton.elim _ _
  rwa [hempty_i, hfin_i]

/-- **Reduced-Product Preservation of Horn Theories**: if `T` is a Horn theory and `F` is a proper
filter on `ι`, then any reduced product of nonempty models of `T` models `T`. -/
theorem reducedProduct_preserves_hornTheory {L : Language.{u, v}} {ι : Type*}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (F : Filter ι) [F.NeBot] {T : L.Theory} [T.IsHorn]
    (hM : ∀ i, M i ⊨ T) : F.Product M ⊨ T := by
  rw [Theory.model_iff]
  intro φ hφ
  refine reducedProduct_preserves_hornSentence F (Theory.IsHorn.isHorn_of_mem hφ)
    (Filter.Eventually.of_forall fun i ↦ ?_)
  have hMi := hM i
  rw [Theory.model_iff] at hMi
  exact hMi φ hφ

/-- Canonical `L`-isomorphism identifying the direct product `∀ i, M i` with the reduced product
modulo the top filter `⊤ : Filter ι`. -/
noncomputable def piEquivReducedProductTop (L : Language.{u, v}) {ι : Type*} (M : ι → Type*)
    [∀ i, L.Structure (M i)] : (∀ i, M i) ≃[L] (⊤ : Filter ι).Product M where
  toEquiv := _root_.Equiv.ofBijective (ReducedProduct.mk L M ⊤)
    ⟨fun _ _ h ↦ funext (Filter.eventually_top.mp (ReducedProduct.mk_eq_mk_iff.mp h)),
     ReducedProduct.mk_surjective L M ⊤⟩
  map_fun' f x := (ReducedProduct.mk L M ⊤).map_fun' f x
  map_rel' r x := (ReducedProduct.relMap_cast r x).trans Filter.eventually_top

/-- Evaluating `piEquivReducedProductTop L M` on `x` yields the top-filter equivalence class. -/
@[simp, grind =]
theorem piEquivReducedProductTop_apply {L : Language.{u, v}} {ι : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] (x : ∀ i, M i) :
    piEquivReducedProductTop L M x = (x : (⊤ : Filter ι).Product M) := by rfl

/-- A filter `F : Filter ι` is a *maximal proper filter* (under set-inclusion of filter sets,
equivalently minimal under Mathlib's filter order `≤` among `NeBot` filters) if `F.NeBot` and no
proper filter strictly refines `F`. -/
def IsMaximalProperFilter {ι : Type*} (F : Filter ι) : Prop :=
  F.NeBot ∧ ∀ G : Filter ι, G.NeBot → G ≤ F → G = F

/-- Definitional unfolding of `IsMaximalProperFilter`. -/
theorem isMaximalProperFilter_def {ι : Type*} (F : Filter ι) :
    IsMaximalProperFilter F = (F.NeBot ∧ ∀ G : Filter ι, G.NeBot → G ≤ F → G = F) := by rfl

/-- Characterization of maximal proper filters: a filter `F : Filter ι` is a maximal proper filter
if and only if it is the underlying filter of an ultrafilter `U : Ultrafilter ι`. -/
theorem isMaximalProperFilter_iff_exists_ultrafilter {ι : Type*} (F : Filter ι) :
    IsMaximalProperFilter F ↔ ∃ U : Ultrafilter ι, (U : Filter ι) = F := by
  refine ⟨fun ⟨hF, hmax⟩ ↦ ?_, fun ⟨U, hUF⟩ ↦ ?_⟩
  · let _ : F.NeBot := hF
    refine ⟨Ultrafilter.of F, hmax (Ultrafilter.of F : Filter ι) (Ultrafilter.neBot _) ?_⟩
    exact Ultrafilter.of_le F
  · subst hUF
    exact ⟨Ultrafilter.neBot U, fun G hG hle ↦ U.unique hle hG⟩

/-- **Łoś's Theorem via Maximal Proper Filters**: for any maximal proper filter `F : Filter ι`,
the reduced product `F.Product M` satisfies a sentence `φ` if and only if `M i ⊨ φ` holds
`F`-eventually. -/
theorem losTheorem_of_isMaximalProperFilter {L : Language.{u, v}} {ι : Type*}
    {M : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {F : Filter ι} (hF : IsMaximalProperFilter F) (φ : L.Sentence) :
    F.Product M ⊨ φ ↔ ∀ᶠ i in F, M i ⊨ φ := by
  obtain ⟨U, rfl⟩ := (isMaximalProperFilter_iff_exists_ultrafilter F).mp hF
  exact Ultraproduct.sentence_realize φ

/-! ### 4. McKinsey's Lemma on Horn Disjunctions -/

/-- **McKinsey's Lemma (Direct-Product Class Version)**: let `C` be a class of `L`-structures
(in a fixed universe `Type w`) closed under `Fin (m + 1)`-indexed direct products of nonempty
structures, and let `α : Fin p → L.BoundedFormula Empty n` and
`β : Fin (m + 1) → L.BoundedFormula Empty n` be families of atomic formulas. If every nonempty
structure in `C` satisfies `(⋀ₖ αₖ) → (⋁ⱼ βⱼ)`, then there exists a single index
`j : Fin (m + 1)` such that every nonempty structure in `C` satisfies `(⋀ₖ αₖ) → βⱼ`. -/
theorem mckinsey_hornDisjunction_directProduct {L : Language.{u, v}}
    {p m n : ℕ} (C : ∀ N : Type w, L.Structure N → Prop)
    (hC_prod : ∀ (N : Fin (m + 1) → Type w) (S : ∀ j, L.Structure (N j)),
      (∀ j, Nonempty (N j)) → (∀ j, C (N j) (S j)) → C (∀ j, N j) inferInstance)
    (α : Fin p → L.BoundedFormula Empty n) (β : Fin (m + 1) → L.BoundedFormula Empty n)
    (hα : ∀ k, (α k).IsAtomic) (hβ : ∀ j, (β j).IsAtomic)
    (h : ∀ (N : Type w) (S : L.Structure N), Nonempty N → C N S → ∀ x : Fin n → N,
      (∀ k, (α k).Realize Empty.elim x) → ∃ j, (β j).Realize Empty.elim x) :
    ∃ j : Fin (m + 1),
      ∀ (N : Type w) (S : L.Structure N), Nonempty N → C N S → ∀ x : Fin n → N,
        (∀ k, (α k).Realize Empty.elim x) → (β j).Realize Empty.elim x := by
  by_contra hnot
  push Not at hnot
  choose N S hNe hCN x hαx hβx using hnot
  let _ : ∀ j, L.Structure (N j) := S
  let _ : ∀ j, Nonempty (N j) := hNe
  have hP_ne : Nonempty (∀ j, N j) := inferInstance
  have hP_C : C (∀ j, N j) inferInstance := hC_prod N S hNe hCN
  let X : Fin n → ∀ j, N j := fun i j ↦ x j i
  have hαX : ∀ k, (α k).Realize Empty.elim X := by
    intro k
    refine ((hα k).realize_pi Empty.elim X).mpr fun j ↦ ?_
    have hempty : (fun a : Empty ↦ (Empty.elim : Empty → ∀ r, N r) a j) = Empty.elim :=
      Subsingleton.elim _ _
    rw [hempty]
    exact hαx j k
  obtain ⟨j₀, hj₀⟩ := h (∀ j, N j) inferInstance hP_ne hP_C X hαX
  have hβ_coord := ((hβ j₀).realize_pi Empty.elim X).mp hj₀ j₀
  have hempty : (fun a : Empty ↦ (Empty.elim : Empty → ∀ r, N r) a j₀) = Empty.elim :=
    Subsingleton.elim _ _
  rw [hempty] at hβ_coord
  exact hβx j₀ hβ_coord

/-- **McKinsey's Lemma (Horn Theory Version)**: if a Horn theory `T` semantically entails a
conditional disjunction `(⋀ₖ αₖ) → (⋁ⱼ βⱼ)` of atomic formulas (with `m + 1 ≥ 1` disjuncts)
across all nonempty models `N : Type w` of `T`, then `T` entails `(⋀ₖ αₖ) → βⱼ` for a single
disjunct `j : Fin (m + 1)`. Deduced from `mckinsey_hornDisjunction_directProduct` via
`reducedProduct_preserves_hornTheory` on the top filter `⊤ : Filter (Fin (m + 1))`. -/
theorem mckinsey_hornTheory_disjunction {L : Language.{u, v}} {T : L.Theory} [T.IsHorn]
    {p m n : ℕ} (α : Fin p → L.BoundedFormula Empty n)
    (β : Fin (m + 1) → L.BoundedFormula Empty n)
    (hα : ∀ k, (α k).IsAtomic) (hβ : ∀ j, (β j).IsAtomic)
    (h : ∀ (N : Type w) [L.Structure N] [Nonempty N] [N ⊨ T] (x : Fin n → N),
      (∀ k, (α k).Realize Empty.elim x) → ∃ j, (β j).Realize Empty.elim x) :
    ∃ j : Fin (m + 1),
      ∀ (N : Type w) [L.Structure N] [Nonempty N] [N ⊨ T] (x : Fin n → N),
        (∀ k, (α k).Realize Empty.elim x) → (β j).Realize Empty.elim x := by
  have hC_prod :
      ∀ (N : Fin (m + 1) → Type w) (S : ∀ j, L.Structure (N j)),
        (∀ j, Nonempty (N j)) → (∀ j, @Theory.Model L (N j) (S j) T) →
          @Theory.Model L (∀ j, N j) inferInstance T := by
    intro N S hNe hM
    let _ : ∀ j, L.Structure (N j) := S
    let _ : ∀ j, Nonempty (N j) := hNe
    have hRP : (⊤ : Filter (Fin (m + 1))).Product N ⊨ T :=
      reducedProduct_preserves_hornTheory (⊤ : Filter (Fin (m + 1))) hM
    rw [Theory.model_iff] at hRP ⊢
    intro φ hφ
    have hφRP : (⊤ : Filter (Fin (m + 1))).Product N ⊨ φ := hRP φ hφ
    have hiff := strongBijectiveHom_realize_iff (f := piEquivReducedProductTop L N) φ
      (piEquivReducedProductTop L N).bijective default default
    have hd₁ : (piEquivReducedProductTop L N ∘ (default : Empty → ∀ j, N j)) = default :=
      Subsingleton.elim _ _
    have hd₂ : (piEquivReducedProductTop L N ∘ (default : Fin 0 → ∀ j, N j)) = default :=
      Subsingleton.elim _ _
    rw [hd₁, hd₂] at hiff
    exact hiff.mp hφRP
  have hres := mckinsey_hornDisjunction_directProduct
    (C := fun (N : Type w) (S : L.Structure N) ↦ @Theory.Model L N S T)
    hC_prod α β hα hβ (fun N S hNe hM x hαx ↦ by
      let _ : L.Structure N := S
      let _ : Nonempty N := hNe
      let _ : N ⊨ T := hM
      exact h N x hαx)
  obtain ⟨j, hj⟩ := hres
  exact ⟨j, fun N _ _ _ x hαx ↦ hj N inferInstance inferInstance inferInstance x hαx⟩

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- The two atomic disjuncts `x = 0` and `x = 1` in `Language.ring` with one bound variable. -/
def ringZeroOrOneAtoms : Fin 2 → Language.ring.BoundedFormula Empty 1
  | 0 => (&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 0
  | 1 => (&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 1

/-- Both formulas in `ringZeroOrOneAtoms` are atomic. -/
theorem isAtomic_ringZeroOrOneAtoms (j : Fin 2) : (ringZeroOrOneAtoms j).IsAtomic := by
  fin_cases j <;> exact .equal _ _

/-- Sharpness witness (part 1): in `ZMod 2`, every element satisfies `x = 0 ∨ x = 1`. -/
theorem zmod2_satisfies_zeroOrOne_disjunction :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    ∀ x : Fin 1 → ZMod 2, ∃ j : Fin 2, (ringZeroOrOneAtoms j).Realize Empty.elim x := by
  intro _ x
  match hx : x 0 with
  | 0 =>
    refine ⟨0, ?_⟩
    simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero]
    exact hx
  | 1 =>
    refine ⟨1, ?_⟩
    simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_one]
    exact hx

/-- Sharpness witness (part 2): neither `x = 0` nor `x = 1` holds universally in `ZMod 2`, so
McKinsey's single-disjunct collapse fails for classes lacking direct-product closure. -/
theorem zmod2_not_satisfies_single_zeroOrOne_atom :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    ∀ j : Fin 2, ∃ x : Fin 1 → ZMod 2, ¬ (ringZeroOrOneAtoms j).Realize Empty.elim x := by
  intro _ j
  fin_cases j
  · refine ⟨fun _ ↦ (1 : ZMod 2), ?_⟩
    simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero]
    decide
  · refine ⟨fun _ ↦ (0 : ZMod 2), ?_⟩
    simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_one]
    decide

/-- Sharpness witness (part 3): `ZMod 2 × ZMod 2` refutes `x = 0 ∨ x = 1` at `(1, 0)`, showing
that fields fail Horn direct-product closure. -/
theorem zmod2_prod_refutes_zeroOrOne_disjunction :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    ∃ x : Fin 1 → ZMod 2 × ZMod 2,
      ∀ j : Fin 2, ¬ (ringZeroOrOneAtoms j).Realize Empty.elim x := by
  intro _
  refine ⟨fun _ ↦ ((1 : ZMod 2), (0 : ZMod 2)), fun j ↦ ?_⟩
  fin_cases j
  · simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, Term.realize_prod,
      FirstOrder.Ring.realize_zero, Prod.mk.injEq, not_and]
    intro h _
    revert h
    decide
  · simp only [ringZeroOrOneAtoms, BoundedFormula.realize_bdEqual, Term.realize_prod,
      FirstOrder.Ring.realize_one, Prod.mk.injEq, not_and]
    intro _ h
    revert h
    decide

/-- The singleton theory `{∀ x, x = 0 ∨ x = 1}` is not a Horn theory (as `ZMod 2` models it while
`ZMod 2 × ZMod 2` does not). -/
theorem not_isHorn_singleton_ringZeroOrOneSentence :
    ¬ ({ringZeroOrOneSentence} : Language.ring.Theory).IsHorn := by
  intro hHorn
  let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
  have _ : ZMod 2 ⊨ ({ringZeroOrOneSentence} : Language.ring.Theory) :=
    Theory.model_singleton_iff.mpr zmod2_realize_ringZeroOrOneSentence
  have hP : (ZMod 2 × ZMod 2) ⊨ ({ringZeroOrOneSentence} : Language.ring.Theory) :=
    Theory.IsHorn.model_prod (M := ZMod 2) (N := ZMod 2) (T := {ringZeroOrOneSentence})
  exact not_prod_zmod2_realize_ringZeroOrOneSentence (Theory.model_singleton_iff.mp hP)

/-- The equational ring sentence `∀ x, x + x = 0`. -/
def ringCharTwoSentence : Language.ring.Sentence :=
  (((&0 : Language.ring.Term (Empty ⊕ Fin 1)) + &0).bdEqual 0).alls

/-- The singleton equational theory `{∀ x, x + x = 0}` in `Language.ring`. -/
def ringCharTwoTheory : Language.ring.Theory := {ringCharTwoSentence}

/-- `ringCharTwoTheory` is a Horn theory. -/
theorem isHorn_ringCharTwoTheory : ringCharTwoTheory.IsHorn := by
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hφ with rfl
  exact (BoundedFormula.IsAtomic.equal _ _).isHorn.alls

/-- `ZMod 2` is a nontrivial model of `ringCharTwoTheory`. -/
theorem zmod2_models_ringCharTwoTheory :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    Nontrivial (ZMod 2) ∧ ZMod 2 ⊨ ringCharTwoTheory := by
  intro _
  refine ⟨inferInstance, Theory.model_singleton_iff.mpr ?_⟩
  rw [ringCharTwoSentence, Sentence.Realize, BoundedFormula.realize_alls]
  intro x
  simp only [BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_add,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, FirstOrder.Ring.realize_zero]
  match x 0 with
  | 0 => decide
  | 1 => decide

/-- Non-vacuity and sharpness witness for McKinsey's lemma on `ringCharTwoTheory`: every model
satisfies `(x + x = 0) ∨ (x = 1)`, McKinsey's lemma yields a single uniformly valid disjunct
`j : Fin 2`, and `ZMod 2` forces `j = 0`. -/
private theorem mckinsey_ringCharTwo_witness :
    let β : Fin 2 → Language.ring.BoundedFormula Empty 1 :=
      ![((&0 : Language.ring.Term (Empty ⊕ Fin 1)) + &0).bdEqual 0,
        (&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 1]
    ∃ j : Fin 2, j = 0 ∧
      ∀ (N : Type) [Language.ring.Structure N] [Nonempty N] [N ⊨ ringCharTwoTheory]
        (x : Fin 1 → N), (β j).Realize Empty.elim x := by
  intro β
  let _ : ringCharTwoTheory.IsHorn := isHorn_ringCharTwoTheory
  have hβ : ∀ j : Fin 2, (β j).IsAtomic := fun j ↦ by
    fin_cases j <;> exact .equal _ _
  have hdisj :
      ∀ (N : Type) [Language.ring.Structure N] [Nonempty N] [N ⊨ ringCharTwoTheory]
        (x : Fin 1 → N),
        (∀ k : Fin 0, (Fin.elim0 k : Language.ring.BoundedFormula Empty 1).Realize Empty.elim x) →
          ∃ j : Fin 2, (β j).Realize Empty.elim x := by
    intro N _ _ hM x _
    refine ⟨0, ?_⟩
    have hsent : N ⊨ ringCharTwoSentence := Theory.model_singleton_iff.mp hM
    rw [ringCharTwoSentence, Sentence.Realize, BoundedFormula.realize_alls] at hsent
    have hempty : (default : Empty → N) = Empty.elim := Subsingleton.elim _ _
    simpa only [β, Matrix.cons_val_zero, hempty] using hsent x
  obtain ⟨j, hj⟩ := mckinsey_hornTheory_disjunction (T := ringCharTwoTheory)
    (α := Fin.elim0) (β := β) (fun k ↦ Fin.elim0 k) hβ hdisj
  have hj0 : j = 0 := by
    fin_cases j
    · rfl
    · exfalso
      let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
      have _ : ZMod 2 ⊨ ringCharTwoTheory := zmod2_models_ringCharTwoTheory.2
      have hbad := hj (ZMod 2) (fun _ ↦ (0 : ZMod 2)) (fun k ↦ Fin.elim0 k)
      have h1 : (0 : ZMod 2) = 1 := by
        simpa only [β, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
          FirstOrder.Ring.realize_one] using hbad
      exact absurd h1 (by decide)
  exact ⟨j, hj0, fun N _ _ _ x ↦ hj N x (fun k ↦ Fin.elim0 k)⟩

/-- Atomic unary relation formula `P(&0)` over `unaryRelLanguage`. -/
def unaryRelAtom : unaryRelLanguage.BoundedFormula Empty 1 :=
  unaryRelSymb.boundedFormula₁ (&0)

/-- Non-strong congruence sharpness witness: on `(Fin 2, unaryRelZeroStructure)` (where
`P(x) ↔ x = 0`), the total congruence `⊤` is not strong, and its weak quotient relation satisfies
`P([1])` even though `¬ P(1)` holds in `Fin 2`. Thus weak quotient relations need not reflect
atomic formulas. -/
theorem weakQuotient_not_reflect_atomic :
    let _ : unaryRelLanguage.Structure (Fin 2) := unaryRelZeroStructure
    let c : unaryRelLanguage.Congruence (Fin 2) := ⊤
    ¬ c.IsStrong ∧
      unaryRelAtom.IsAtomic ∧
      unaryRelAtom.Realize Empty.elim (c.quotMk ∘ fun _ : Fin 1 ↦ (1 : Fin 2)) ∧
      ¬ unaryRelAtom.Realize Empty.elim (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
  let _ : unaryRelLanguage.Structure (Fin 2) := unaryRelZeroStructure
  let c : unaryRelLanguage.Congruence (Fin 2) := ⊤
  have hnot_strong : ¬ c.IsStrong := by
    intro hS
    have hiff := hS (n := 1) unaryRelSymb (x := fun _ ↦ (0 : Fin 2)) (y := fun _ ↦ (1 : Fin 2))
      (fun _ ↦ trivial)
    have h0 : Structure.RelMap unaryRelSymb (fun _ : Fin 1 ↦ (0 : Fin 2)) := rfl
    have h1 : (1 : Fin 2) = 0 := hiff.mp h0
    exact absurd h1 (by decide)
  have hquot : unaryRelAtom.Realize Empty.elim (c.quotMk ∘ fun _ : Fin 1 ↦ (1 : Fin 2)) := by
    change Structure.RelMap unaryRelSymb (fun _ : Fin 1 ↦ c.quotMk 1)
    rw [c.relMap_quotMk unaryRelSymb (fun _ ↦ (1 : Fin 2))]
    exact ⟨fun _ ↦ (0 : Fin 2), fun _ ↦ trivial, rfl⟩
  have hbase : ¬ unaryRelAtom.Realize Empty.elim (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
    change ¬ ((1 : Fin 2) = 0)
    decide
  exact ⟨hnot_strong, .rel _ _, hquot, hbase⟩

end PaperLib.ModelTheory.Quotient
