module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.PseudoCauchy
public import PaperLib.ModelTheory.Algebra.ValuedField
public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.ModelTheory.Saturation.Basic

import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.AnscombeFehmPreservation
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import PaperLib.ModelTheory.Saturation.SpecialModel

/-!
# Back-and-Forth Criterion and `ℵ₁`-Saturation Realization Tools for Valued Fields

This module establishes the back-and-forth elementary equivalence criterion for valued fields and
the `ℵ₁`-saturation realization tools needed for equal-characteristic-zero Ax–Kochen–Ershov
constructions: existence of `ℵ₁`-saturated elementary extensions, one-step elementary extensions
between residue fields, divisible power chains realizing valuations and countable order cuts, and
pseudo-limits of countable pseudo-Cauchy sequences, all under standard Lean axioms.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open IsLocalRing Polynomial ValuationSubring

open FirstOrder.ValuedField
open PaperLib.ValuationSubring PaperLib.Field

namespace PaperLib.FirstOrder.ValuedField

/-! ### 1. Back-and-Forth Elementary Equivalence Criterion for Valued Fields -/

section BackAndForth

private lemma realize_valuedRing_term_subfield {K L : Type*} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L) {E : Subfield K} {F : Subfield L}
    (f : E ≃+* F) {n : ℕ} (t : Language.valuedRing.Term (Empty ⊕ Fin n)) (xs : Fin n → E) :
    ∃ z : E,
      @Term.realize _ K (valStructure A) _ (Sum.elim Empty.elim (fun i ↦ (xs i : K))) t = z.1 ∧
      @Term.realize _ L (valStructure B) _ (Sum.elim Empty.elim (fun i ↦ (f (xs i) : L))) t =
        (f z : L) := by
  let _ := valStructure A; let _ := valStructure B
  induction t with
  | var a => cases a with | inl e => exact Empty.elim e | inr i => exact ⟨xs i, rfl, rfl⟩
  | func g ts ih =>
    rcases g with g | e
    · cases g with
      | add =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0; obtain ⟨z₁, h1K, h1L⟩ := ih 1
        exact ⟨z₀ + z₁, by change Term.realize _ _ + Term.realize _ _ = _; rw [h0K, h1K]; rfl,
          by change Term.realize _ _ + Term.realize _ _ = _; rw [h0L, h1L, map_add]; rfl⟩
      | mul =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0; obtain ⟨z₁, h1K, h1L⟩ := ih 1
        exact ⟨z₀ * z₁, by change Term.realize _ _ * Term.realize _ _ = _; rw [h0K, h1K]; rfl,
          by change Term.realize _ _ * Term.realize _ _ = _; rw [h0L, h1L, map_mul]; rfl⟩
      | neg =>
        obtain ⟨z₀, h0K, h0L⟩ := ih 0
        exact ⟨-z₀, by change -(Term.realize _ _) = _; rw [h0K]; rfl,
          by change -(Term.realize _ _) = _; rw [h0L, map_neg]; rfl⟩
      | zero => exact ⟨0, rfl, by rw [map_zero]; rfl⟩
      | one => exact ⟨1, rfl, by rw [map_one]; rfl⟩
    · exact Empty.elim e

private lemma realize_boundedFormula_of_backAndForth
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (BF : ∀ (E : Subfield K) (F : Subfield L), (E ≃+* F) → Prop)
    (hval : ∀ E F f, BF E F f → ∀ x : E, (x : K) ∈ A ↔ (f x : L) ∈ B)
    (hforth : ∀ E F f, BF E F f → ∀ a : K, ∃ (E' : Subfield K) (F' : Subfield L) (f' : E' ≃+* F')
      (hE : E ≤ E'), BF E' F' f' ∧ F ≤ F' ∧ a ∈ E' ∧
      ∀ x : E, (f' ⟨x.1, hE x.2⟩ : L) = (f x : L))
    (hback : ∀ E F f, BF E F f → ∀ b : L, ∃ (E' : Subfield K) (F' : Subfield L) (f' : E' ≃+* F')
      (hE : E ≤ E'), BF E' F' f' ∧ F ≤ F' ∧ b ∈ F' ∧
      ∀ x : E, (f' ⟨x.1, hE x.2⟩ : L) = (f x : L)) :
    ∀ {n : ℕ} (φ : Language.valuedRing.BoundedFormula Empty n)
      {E : Subfield K} {F : Subfield L} {f : E ≃+* F}, BF E F f → ∀ xs : Fin n → E,
      @BoundedFormula.Realize _ K (valStructure A) _ _ φ Empty.elim (fun i ↦ (xs i : K)) ↔
        @BoundedFormula.Realize _ L (valStructure B) _ _ φ Empty.elim (fun i ↦ (f (xs i) : L))
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, E, F, f, _, xs => by
    let _ := valStructure A; let _ := valStructure B
    obtain ⟨z₁, h1K, h1L⟩ := realize_valuedRing_term_subfield A B f t₁ xs
    obtain ⟨z₂, h2K, h2L⟩ := realize_valuedRing_term_subfield A B f t₂ xs
    dsimp only [BoundedFormula.Realize]; rw [h1K, h2K, h1L, h2L]
    exact ⟨fun h ↦ congrArg (fun z : E ↦ (f z : L)) (Subtype.ext h),
      fun h ↦ congrArg Subtype.val (f.injective (Subtype.ext h))⟩
  | _, .rel (l := l) r ts, E, F, f, hBF, xs => by
    rcases r with e | r; · exact Empty.elim e
    rcases l with _ | _ | _; · exact Empty.elim r
    · let _ := valStructure A; let _ := valStructure B
      obtain ⟨z, hK, hL⟩ := realize_valuedRing_term_subfield A B f (ts 0) xs
      have hr : (Sum.inr r : Language.valuedRing.Relations 1) = Language.valuedRing.valRel := by
        cases r; rfl
      dsimp only [BoundedFormula.Realize]
      rw [hr, valStructure_relMap_valRel, valStructure_relMap_valRel, hK, hL]
      exact hval E F f hBF z
    · exact Empty.elim r
  | _, .imp φ₁ φ₂, _, _, _, hBF, xs => by
    let _ := valStructure A; let _ := valStructure B; simp only [BoundedFormula.realize_imp]
    exact imp_congr (realize_boundedFormula_of_backAndForth BF hval hforth hback φ₁ hBF xs)
      (realize_boundedFormula_of_backAndForth BF hval hforth hback φ₂ hBF xs)
  | n, .all φ, E, F, f, hBF, xs => by
    let _ := valStructure A; let _ := valStructure B; simp only [BoundedFormula.realize_all]
    constructor
    · intro hK b; obtain ⟨E', F', f', hE, hBF', _, hb, hext⟩ := hback E F f hBF b
      let a' : E' := f'.symm ⟨b, hb⟩
      let xs' : Fin (n + 1) → E' := Fin.snoc (fun i ↦ ⟨(xs i : K), hE (xs i).2⟩) a'
      rw [show Fin.snoc (fun i ↦ (f (xs i) : L)) b = fun i ↦ (f' (xs' i) : L) by
          ext i; refine Fin.lastCases (by simp [xs', a']) (fun j ↦ by simp [xs', hext (xs j)]) i,
        ← realize_boundedFormula_of_backAndForth BF hval hforth hback φ hBF' xs',
        ← show Fin.snoc (fun i ↦ (xs i : K)) (a' : K) = fun i ↦ (xs' i : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i]
      exact hK a'.1
    · intro hL a; obtain ⟨E', F', f', hE, hBF', _, ha, hext⟩ := hforth E F f hBF a
      let xs' : Fin (n + 1) → E' := Fin.snoc (fun i ↦ ⟨(xs i : K), hE (xs i).2⟩) ⟨a, ha⟩
      rw [show Fin.snoc (fun i ↦ (xs i : K)) a = fun i ↦ (xs' i : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i,
        realize_boundedFormula_of_backAndForth BF hval hforth hback φ hBF' xs',
        ← show Fin.snoc (fun i ↦ (f (xs i) : L)) (f' ⟨a, ha⟩ : L) = fun i ↦ (f' (xs' i) : L) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs', hext (xs j)]) i]
      exact hL (f' ⟨a, ha⟩ : L)

/-- **Back-and-forth elementary equivalence criterion for valued fields**: if there is a nonempty
family of partial valued-field isomorphisms between subfields of `(K, A)` and `(L, B)` satisfying
the forth and back extension properties, then `ValElemEquiv A B`. -/
theorem valElemEquiv_of_backAndForth
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (BF : ∀ (E : Subfield K) (F : Subfield L), (E ≃+* F) → Prop)
    (hne : ∃ (E : Subfield K) (F : Subfield L) (f : E ≃+* F), BF E F f)
    (hval : ∀ E F f, BF E F f → ∀ x : E, (x : K) ∈ A ↔ (f x : L) ∈ B)
    (hforth : ∀ E F f, BF E F f → ∀ a : K, ∃ (E' : Subfield K) (F' : Subfield L) (f' : E' ≃+* F')
      (hE : E ≤ E'), BF E' F' f' ∧ F ≤ F' ∧ a ∈ E' ∧
      ∀ x : E, (f' ⟨x.1, hE x.2⟩ : L) = (f x : L))
    (hback : ∀ E F f, BF E F f → ∀ b : L, ∃ (E' : Subfield K) (F' : Subfield L) (f' : E' ≃+* F')
      (hE : E ≤ E'), BF E' F' f' ∧ F ≤ F' ∧ b ∈ F' ∧
      ∀ x : E, (f' ⟨x.1, hE x.2⟩ : L) = (f x : L)) :
    ValElemEquiv A B := by
  rw [valElemEquiv_iff]; intro σ; obtain ⟨E, F, f, hBF⟩ := hne
  have h := realize_boundedFormula_of_backAndForth BF hval hforth hback σ hBF Fin.elim0
  simp only [Sentence.Realize, Formula.Realize]
  rwa [show (Empty.elim : Empty → K) = default from Subsingleton.elim _ _,
      show (Empty.elim : Empty → L) = default from Subsingleton.elim _ _,
      show (fun i : Fin 0 ↦ ((Fin.elim0 i : E) : K)) = default from Subsingleton.elim _ _,
      show (fun i : Fin 0 ↦ (f (Fin.elim0 i) : L)) = default from Subsingleton.elim _ _] at h

end BackAndForth

/-! ### 2. `ℵ₁`-Saturated Elementary Extensions and Saturation Tools -/

section SaturationTools

open Cardinal

private abbrev RStr (R : Type*) [_root_.CommRing R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure

/-- The polynomial ring over a countable semiring is countable. -/
theorem countable_poly {R : Type*} [_root_.Semiring R] [Countable R] : Countable R[X] :=
  Function.Injective.countable (f := fun P : R[X] ↦ (List.range (P.natDegree + 1)).map P.coeff)
    (fun P Q h ↦ by
      have hd : P.natDegree = Q.natDegree := by
        have hl := congrArg List.length h; simp only [List.length_map, List.length_range] at hl
        omega
      ext i; by_cases hi : i < P.natDegree + 1
      · have h2 := congrArg (fun l : List R ↦ l[i]?) h
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi,
          List.getElem?_range (hd ▸ hi)] at h2
        simpa using h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])

private lemma card_valuedRing_le_aleph0 : Language.valuedRing.card ≤ ℵ₀ := by
  have hfun : Countable (Σ n, Language.valuedRing.Functions n) :=
    Function.Injective.countable (f := fun ⟨_, f⟩ ↦ match f with
      | Sum.inr e => Empty.elim e | Sum.inl .zero => (0 : Fin 5) | Sum.inl .one => 1
      | Sum.inl .neg => 2 | Sum.inl .add => 3 | Sum.inl .mul => 4) (fun ⟨_, a⟩ ⟨_, b⟩ h ↦ by
        rcases a with f₁ | e
        · rcases b with f₂ | e
          · cases f₁ <;> cases f₂ <;> simp at h <;> rfl
          · exact Empty.elim e
        · exact Empty.elim e)
  have hrel : Countable (Σ n, Language.valuedRing.Relations n) :=
    Function.Injective.countable (f := fun _ : Σ n, Language.valuedRing.Relations n ↦ ())
      (fun ⟨n₁, a⟩ ⟨n₂, b⟩ _ ↦ by
        rcases a with e | r₁; · exact Empty.elim e
        rcases b with e | r₂; · exact Empty.elim e
        rcases n₁ with _ | _ | _ <;> [exact Empty.elim r₁; skip; exact Empty.elim r₁]
        rcases n₂ with _ | _ | _ <;> [exact Empty.elim r₂; skip; exact Empty.elim r₂]
        cases r₁; cases r₂; rfl)
  exact Cardinal.add_le_of_le le_rfl Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0

/-- Every valued field `(K, A)` is elementarily equivalent (as a valued field) to an
`ℵ₁`-saturated valued field `(K', A')` in the same universe. -/
theorem exists_aleph1_saturated_valElemEquiv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) :
    ∃ (K' : Type u) (_ : _root_.Field K') (A' : ValuationSubring K'),
      ValElemEquiv A A' ∧
      @Language.IsLambdaSaturated Language.valuedRing K' (valStructure A') (Order.succ ℵ₀) := by
  let _ := valStructure A
  have hL : Cardinal.lift.{u} Language.valuedRing.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{u}) := by
    simpa using Cardinal.lift_le.{u}.mpr card_valuedRing_le_aleph0
  obtain ⟨K', S', e, hsat, _⟩ := exists_elementaryEmbedding_isLambdaSaturated_card_le
    Language.valuedRing K (ℵ₀ : Cardinal.{u}) le_rfl hL
  have _ : @Theory.Model Language.valuedRing K' S' Theory.valuedField :=
    (e.elementarilyEquivalent.theory_model_iff (T := Theory.valuedField)).mp (model_valuedField A)
  let _ : _root_.Field K' := fieldOfModelValuedField K'
  let A' : ValuationSubring K' := valuationSubringOfModel K'
  have hS : valStructure A' = S' := valStructure_valuationSubringOfModel K'
  exact ⟨K', inferInstance, A', by rw [valElemEquiv_def, hS]; exact e.elementarilyEquivalent,
    by rwa [hS]⟩

private lemma exists_realize_of_finset_sat {L : Type v} [_root_.Field L] {B : ValuationSubring L}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {I : Type v} [Countable I] (c : I → L) {J : Type*}
    (Φ : J → Language.valuedRing.Formula (I ⊕ Unit))
    (hfin : ∀ s : Finset J, ∃ z : L, ∀ j ∈ s,
      @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ z))) :
    ∃ y : L, ∀ j : J,
      @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ y)) := by
  classical
  let _ := valStructure B
  let p : Set (Language.valuedRing.Formula (I ⊕ Unit)) := { ψ | ∃ s : Finset J, ∀ z : L,
    (∀ j ∈ s, @Formula.Realize _ L (valStructure B) _ (Φ j) (Sum.elim c (fun _ ↦ z))) →
    @Formula.Realize _ L (valStructure B) _ ψ (Sum.elim c (fun _ ↦ z)) }
  obtain ⟨y, hy⟩ := hsat.exists_realize_of_directed_one_type
    (Order.lt_succ_of_le (Cardinal.mk_le_aleph0 : #I ≤ ℵ₀)) c p ⟨∅, fun _ _ ↦ by simp⟩
    (by rintro _ ⟨s₁, h1⟩ _ ⟨s₂, h2⟩
        exact ⟨s₁ ∪ s₂, fun z hz ↦ (Formula.realize_inf).mpr
          ⟨h1 z fun j hj ↦ hz j (Finset.mem_union_left _ hj),
           h2 z fun j hj ↦ hz j (Finset.mem_union_right _ hj)⟩⟩)
    (by rintro _ ⟨s, h⟩; obtain ⟨z, hz⟩ := hfin s; exact ⟨z, h z hz⟩)
  exact ⟨y, fun j ↦ hy (Φ j) ⟨{j}, fun _ h ↦ h j (Finset.mem_singleton_self j)⟩⟩

private lemma realize_term_ringHom {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {α : Type*} (t : Language.ring.Term α) (v : α → R) :
    @Term.realize _ S (RStr S) _ (f ∘ v) t = f (@Term.realize _ R (RStr R) _ v t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R; let _ := FirstOrder.Ring.compatibleRingOfRing S
  induction t with
  | var _ => rfl
  | func g _ ih =>
    rw [Term.realize_func, Term.realize_func]; cases g with
    | add =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add, map_add] using congrArg₂ (·+·) (ih 0) (ih 1)
    | mul =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_mul, map_mul] using congrArg₂ (·*·) (ih 0) (ih 1)
    | neg =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_neg, map_neg] using congrArg Neg.neg (ih 0)
    | zero => simp [FirstOrder.Ring.CompatibleRing.funMap_zero]
    | one => simp [FirstOrder.Ring.CompatibleRing.funMap_one]

private def translateResidueFormulaP {α : Type*} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula α n → Language.valuedRing.BoundedFormula α n
  | _, .falsum => .falsum | _, .equal t₁ t₂ => isValMaximal (t₁ + -t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => (translateResidueFormulaP φ₁) ⟹ (translateResidueFormulaP φ₂)
  | n, .all φ => ∀' (valPred (ringTerm (&(Fin.last n) : Language.ring.Term (α ⊕ Fin (n + 1)))) ⟹
      translateResidueFormulaP φ)

private lemma realize_translateResidueFormulaP {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {α : Type*} :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula α n) (v : α → A) (xs : Fin n → A),
      @BoundedFormula.Realize _ K (valStructure A) _ _ (translateResidueFormulaP φ)
          (fun a ↦ (v a : K)) (fun i ↦ (xs i : K)) ↔
        @BoundedFormula.Realize _ (ResidueField A) (RStr _) _ _ φ
          (fun a ↦ residue A (v a)) (fun i ↦ residue A (xs i))
  | _, .falsum, _, _ => Iff.rfl
  | n, .equal t₁ t₂, v, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := FirstOrder.Ring.compatibleRingOfRing A
    let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A); let _ := valStructure A
    simp only [translateResidueFormulaP, realize_isValMaximal]
    have hsub : Sum.elim (fun a ↦ (v a : K)) (fun i : Fin n ↦ (xs i : K)) =
        A.subtype ∘ Sum.elim v xs := by ext (_ | _) <;> rfl
    have hres : Sum.elim (fun a ↦ residue A (v a)) (fun i : Fin n ↦ residue A (xs i)) =
        residue A ∘ Sum.elim v xs := by ext (_ | _) <;> rfl
    set a₁ : A := @Term.realize _ A (RStr A) _ (Sum.elim v xs) t₁
    set a₂ : A := @Term.realize _ A (RStr A) _ (Sum.elim v xs) t₂
    have hK : @Term.realize _ K (RStr K) _ (Sum.elim (fun a ↦ (v a : K)) (fun i ↦ (xs i : K)))
        (t₁ + -t₂) = ((a₁ - a₂ : A) : K) := by
      rw [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, hsub,
        realize_term_ringHom A.subtype t₁, realize_term_ringHom A.subtype t₂]
      exact (sub_eq_add_neg _ _).symm
    dsimp only [BoundedFormula.Realize]
    rw [hK, hres, realize_term_ringHom (residue A) t₁, realize_term_ringHom (residue A) t₂,
      ← mem_maximalIdeal_iff_not_exists_inv A (a₁ - a₂), ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff]
  | _, .rel r _, _, _ => Empty.elim r
  | _, .imp φ₁ φ₂, v, xs => by
    let _ := valStructure A; let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A)
    simp only [translateResidueFormulaP, BoundedFormula.realize_imp]
    exact imp_congr (realize_translateResidueFormulaP A φ₁ v xs)
      (realize_translateResidueFormulaP A φ₂ v xs)
  | n, .all φ, v, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := valStructure A
    let _ := FirstOrder.Ring.compatibleRingOfRing (ResidueField A)
    simp only [translateResidueFormulaP, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_valPred]
    have hlast : ∀ b : K, @Term.realize _ K (RStr K) _
        (Sum.elim (fun a ↦ (v a : K)) (Fin.snoc (fun i ↦ (xs i : K)) b)) (&(Fin.last n)) = b :=
      fun _ ↦ by simp
    constructor
    · intro h r; obtain ⟨a, rfl⟩ := residue_surjective r; let xs' : Fin (n + 1) → A := Fin.snoc xs a
      rw [show Fin.snoc (fun i ↦ residue A (xs i)) (residue A a) = fun i ↦ residue A (xs' i) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i,
        ← realize_translateResidueFormulaP A φ v xs',
        ← show Fin.snoc (fun i ↦ (xs i : K)) (a : K) = fun i ↦ ((xs' i : A) : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i]
      exact h a.1 (by rw [hlast]; exact a.2)
    · intro h a haA; rw [hlast] at haA; let xs' : Fin (n + 1) → A := Fin.snoc xs ⟨a, haA⟩
      rw [show Fin.snoc (fun i ↦ (xs i : K)) a = fun i ↦ ((xs' i : A) : K) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i,
        realize_translateResidueFormulaP A φ v xs',
        ← show Fin.snoc (fun i ↦ residue A (xs i)) (residue A ⟨a, haA⟩) =
            fun i ↦ residue A (xs' i) by
          ext i; refine Fin.lastCases (by simp [xs']) (fun j ↦ by simp [xs']) i]
      exact h (residue A ⟨a, haA⟩)

/-- One-step elementary extension of a countable partial map between residue fields into an
`ℵ₁`-saturated valued field `(L, B)`. -/
theorem exists_residue_elemEquiv_extend
    {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {I : Type v} [Countable I] (r : I → ResidueField A) (s : I → ResidueField B)
    (hrs : @Language.ElementarilyEquivalentOnTuples Language.ring (ResidueField A) (ResidueField B)
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure
      (FirstOrder.Ring.compatibleRingOfRing (ResidueField B)).toStructure I r s)
    (r₀ : ResidueField A) :
    ∃ s₀ : ResidueField B,
      @Language.ElementarilyEquivalentOnTuples Language.ring (ResidueField A) (ResidueField B)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField B)).toStructure (I ⊕ Unit)
        (Sum.elim r (fun _ : Unit ↦ r₀)) (Sum.elim s (fun _ : Unit ↦ s₀)) := by
  let _ := valStructure B; let _ := RStr (ResidueField A); let _ := RStr (ResidueField B)
  choose b hb using fun i : I ↦ residue_surjective (s i)
  have htr : ∀ (φ : Language.ring.Formula (I ⊕ Unit)) (y : B),
      @Formula.Realize _ L (valStructure B) _ (translateResidueFormulaP φ)
          (Sum.elim (fun i ↦ (b i : L)) (fun _ ↦ (y : L))) ↔
        @Formula.Realize _ (ResidueField B) (RStr _) _ φ (Sum.elim s (fun _ ↦ residue B y)) :=
    fun φ y ↦ by
      have hv := realize_translateResidueFormulaP B φ (Sum.elim b (fun _ : Unit ↦ y)) Fin.elim0
      simp only [Formula.Realize]
      rwa [show (fun i : Fin 0 ↦ ((Fin.elim0 i : B) : L)) = default from Subsingleton.elim _ _,
        show (fun i : Fin 0 ↦ residue B (Fin.elim0 i)) =
          (@default (Fin 0 → ResidueField B) Unique.instInhabited) from Subsingleton.elim _ _,
        show (fun z : I ⊕ Unit ↦ ((Sum.elim b (fun _ : Unit ↦ y) z : B) : L)) =
          Sum.elim (fun i ↦ (b i : L)) (fun _ ↦ (y : L)) by ext (_ | _) <;> rfl,
        show (fun z : I ⊕ Unit ↦ residue B (Sum.elim b (fun _ : Unit ↦ y) z)) =
          Sum.elim s (fun _ ↦ residue B y) by
            ext z; cases z with | inl i => exact hb i | inr _ => rfl] at hv
  let J := { φ : Language.ring.Formula (I ⊕ Unit) //
    @Formula.Realize _ (ResidueField A) (RStr _) _ φ (Sum.elim r (fun _ ↦ r₀)) }
  let vpred : Language.valuedRing.Formula (I ⊕ Unit) :=
    valPred (ringTerm (Term.var (Sum.inl (Sum.inr ())) : Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0)))
  have hvreal : ∀ z : L, @Formula.Realize _ L (valStructure B) _ vpred
      (Sum.elim (fun i ↦ (b i : L)) (fun _ ↦ z)) ↔ z ∈ B := fun z ↦ by
    simpa [vpred, Formula.Realize] using realize_valPred B
      (Term.var (Sum.inl (Sum.inr ())) : Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0))
      (Sum.elim (fun i ↦ (b i : L)) (fun _ ↦ z)) default
  let Φ : Unit ⊕ J → Language.valuedRing.Formula (I ⊕ Unit) :=
    Sum.elim (fun _ ↦ vpred) (fun j ↦ translateResidueFormulaP j.1)
  obtain ⟨y, hy⟩ := exists_realize_of_finset_sat hsat (fun i ↦ (b i : L)) Φ fun t ↦ by
    let conj : Language.ring.Formula (I ⊕ Unit) :=
      BoundedFormula.iInf fun x : t ↦ match x.1 with | Sum.inl _ => ⊤ | Sum.inr j => j.1
    have hA : @Formula.Realize _ (ResidueField A) (RStr _) _ conj (Sum.elim r (fun _ ↦ r₀)) := by
      simp only [conj, Formula.Realize, BoundedFormula.realize_iInf]
      rintro ⟨x, _⟩; cases x with | inl _ => simp | inr j => exact j.2
    obtain ⟨s₀', hs₀'⟩ := (realize_ex_toBoundedFormula1 conj s).mp
      ((hrs _).mp ((realize_ex_toBoundedFormula1 conj r).mpr ⟨r₀, hA⟩))
    obtain ⟨y, hy⟩ := residue_surjective s₀'; refine ⟨y.1, fun x hx ↦ ?_⟩; rcases x with _ | j
    · exact (hvreal y.1).mpr y.2
    · refine (htr j.1 y).mpr ?_; rw [hy]
      exact (BoundedFormula.realize_iInf (f := fun x : t ↦
        match x.1 with | Sum.inl _ => ⊤ | Sum.inr j => j.1)).mp hs₀' ⟨Sum.inr j, hx⟩
  have hyB : y ∈ B := (hvreal y).mp (hy (Sum.inl ()))
  refine ⟨residue B ⟨y, hyB⟩, fun φ ↦ ?_⟩
  have h1 : ∀ ψ : Language.ring.Formula (I ⊕ Unit),
      @Formula.Realize _ (ResidueField A) (RStr _) _ ψ (Sum.elim r (fun _ ↦ r₀)) →
      @Formula.Realize _ (ResidueField B) (RStr _) _ ψ (Sum.elim s (fun _ ↦ residue B ⟨y, hyB⟩)) :=
    fun ψ hψ ↦ (htr ψ ⟨y, hyB⟩).mp (hy (Sum.inr ⟨ψ, hψ⟩))
  exact ⟨h1 φ, fun hB ↦ by_contra fun hA ↦ h1 (∼φ) hA hB⟩

private def powRingTerm {α : Type*} : ℕ → Language.ring.Term α → Language.ring.Term α
  | 0, _ => 1 | n + 1, t => t * powRingTerm n t

private lemma realize_powRingTerm {K : Type*} [_root_.CommRing K] {α : Type*}
    (n : ℕ) (t : Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (RStr K) _ v (powRingTerm n t) = (@Term.realize _ K (RStr K) _ v t) ^ n := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  induction n with
  | zero => simp [powRingTerm]
  | succ n ih => simp [powRingTerm, FirstOrder.Ring.realize_mul, ih, pow_succ']

private lemma realize_ringTerm_valStructure {K : Type*} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} (t : Language.ring.Term α) (v : α → K) :
    @Term.realize _ K (valStructure A) _ v (ringTerm t) = @Term.realize _ K (RStr K) _ v t := by
  let _ := RStr K; let _ := valStructure A; have _ := valStructure_isExpansionOn A
  exact LHom.realize_onTerm Language.valuedRing.ringLHom t v

private def exPowFormula {α : Type*} (n : ℕ) (t : Language.ring.Term (α ⊕ Fin 0)) :
    Language.valuedRing.Formula α :=
  ∃' (ringTerm (powRingTerm n (&0 : Language.ring.Term (α ⊕ Fin 1))) ='
    ringTerm (t.relabel (Sum.map id Fin.castSucc)))

private lemma realize_exPowFormula {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} (n : ℕ) (t : Language.ring.Term (α ⊕ Fin 0)) (v : α → K) :
    @Formula.Realize _ K (valStructure A) _ (exPowFormula n t) v ↔
      ∃ w : K, w ^ n = @Term.realize _ K (RStr K) _ (Sum.elim v default) t := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := valStructure A
  have hrel : ∀ w : K, (Sum.elim v (Fin.snoc (default : Fin 0 → K) w) ∘ Sum.map id Fin.castSucc) =
      Sum.elim v default :=
        fun _ ↦ funext fun x ↦ by cases x with | inl _ => rfl | inr j => exact j.elim0
  simp only [exPowFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_ringTerm_valStructure, realize_powRingTerm,
    Term.realize_relabel, hrel]; rfl

private def valLtFormula {α : Type*} (a b : Language.ring.Term (α ⊕ Fin 0)) :
    Language.valuedRing.Formula α :=
  ∃' ((ringTerm (b.relabel (Sum.map id Fin.castSucc) * (&0 : Language.ring.Term (α ⊕ Fin 1))) ='
    ringTerm (a.relabel (Sum.map id Fin.castSucc))) ⊓
    (valPred (ringTerm (&0 : Language.ring.Term (α ⊕ Fin 1))) ⊓
      isValMaximal (&0 : Language.ring.Term (α ⊕ Fin 1))))

private lemma realize_valLtFormula {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} (a b : Language.ring.Term (α ⊕ Fin 0)) (v : α → K)
    (hb : @Term.realize _ K (RStr K) _ (Sum.elim v default) b ≠ 0) :
    @Formula.Realize _ K (valStructure A) _ (valLtFormula a b) v ↔
      A.valuation (@Term.realize _ K (RStr K) _ (Sum.elim v default) a) <
      A.valuation (@Term.realize _ K (RStr K) _ (Sum.elim v default) b) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K; let _ := valStructure A
  set va := @Term.realize _ K (RStr K) _ (Sum.elim v default) a
  set vb := @Term.realize _ K (RStr K) _ (Sum.elim v default) b
  have hrel : ∀ (t : Language.ring.Term (α ⊕ Fin 0)) (z : K),
      @Term.realize _ K (RStr K) _ (Sum.elim v (Fin.snoc default z))
        (t.relabel (Sum.map id Fin.castSucc)) =
          @Term.realize _ K (RStr K) _ (Sum.elim v default) t :=
    fun t _ ↦ by
      rw [Term.realize_relabel]; congr 1
      funext x; cases x with | inl _ => rfl | inr j => exact j.elim0
  have h0 : ∀ z : K, @Term.realize _ K (RStr K) _ (Sum.elim v (Fin.snoc default z))
      (&0 : Language.ring.Term (α ⊕ Fin 1)) = z := fun _ ↦ rfl
  simp only [valLtFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_ringTerm_valStructure, FirstOrder.Ring.realize_mul,
    realize_valPred, realize_isValMaximal, hrel, h0]
  have hvb_pos : 0 < A.valuation vb := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hb)
  constructor
  · rintro ⟨z, hmul, hzA, hnu⟩
    have hzeq : z = va / vb := eq_div_of_mul_eq hb (mul_comm vb z ▸ hmul)
    have hz_lt : A.valuation z < 1 := (A.mem_nonunits_iff).mp (coe_mem_nonunits_iff.mpr
      ((mem_maximalIdeal_iff_not_exists_inv A ⟨z, hzA⟩).mpr hnu))
    rwa [hzeq, map_div₀, div_lt_one₀ hvb_pos] at hz_lt
  · intro hlt; have hdiv_lt : A.valuation (va / vb) < 1 := by rwa [map_div₀, div_lt_one₀ hvb_pos]
    have hdiv_mem : va / vb ∈ A := (A.valuation_le_one_iff _).mp hdiv_lt.le
    exact ⟨va / vb, mul_div_cancel₀ _ hb, hdiv_mem,
      (mem_maximalIdeal_iff_not_exists_inv A ⟨va / vb, hdiv_mem⟩).mp
        (coe_mem_nonunits_iff.mp ((A.mem_nonunits_iff).mpr hdiv_lt))⟩

private lemma exists_chain_of_all_pows {K : Type u} [_root_.Field K] {A : ValuationSubring K}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    {z₀ : K} (hz₀ : ∀ m : ℕ, 0 < m → ∃ w : K, w ^ m = z₀) :
    ∃ γ : ℕ → K, γ 0 = z₀ ∧ ∀ k : ℕ, (γ (k + 1)) ^ (k + 1) = γ k := by
  have hstep_ex : ∀ (x : K), (∀ n : ℕ, 0 < n → ∃ w : K, w ^ n = x) → ∀ k : ℕ, 0 < k →
      ∃ y : K, y ^ k = x ∧ ∀ m : ℕ, 0 < m → ∃ w : K, w ^ m = y := fun x hx k hk ↦ by
    let _ := valStructure A; let _ := FirstOrder.Ring.compatibleRingOfRing K
    let xT : Language.ring.Term ((PUnit.{u + 1} ⊕ Unit) ⊕ Fin 0) :=
      Term.var (Sum.inl (Sum.inl PUnit.unit))
    let yT : Language.ring.Term ((PUnit.{u + 1} ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
    let Φ : Option PNat → Language.valuedRing.Formula (PUnit.{u + 1} ⊕ Unit) := fun
      | none => ringTerm (powRingTerm k yT) =' ringTerm xT | some m => exPowFormula m.1 yT
    obtain ⟨y, hy⟩ := exists_realize_of_finset_sat hsat (fun _ : PUnit.{u + 1} ↦ x) Φ fun s ↦ by
      let M : ℕ := ∏ o ∈ s, match o with | none => 1 | some m => m.1
      have hM : 0 < M :=
        Finset.prod_pos fun o _ ↦ by cases o with | none => exact one_pos | some m => exact m.2
      obtain ⟨w, hw⟩ := hx (k * M) (Nat.mul_pos hk hM); refine ⟨w ^ M, fun o ho ↦ ?_⟩; cases o with
      | none =>
        simpa [Φ, Formula.Realize, BoundedFormula.realize_bdEqual, realize_ringTerm_valStructure,
          realize_powRingTerm, xT, yT, ← pow_mul, mul_comm] using hw
      | some m =>
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
          (fun o : Option PNat ↦ match o with | none => 1 | some m => m.1) ho
        exact (realize_exPowFormula A m.1 yT _).mpr ⟨w ^ q, by rw [← pow_mul, mul_comm, ← hq]; rfl⟩
    exact ⟨y, by simpa [Φ, Formula.Realize, BoundedFormula.realize_bdEqual,
        realize_ringTerm_valStructure, realize_powRingTerm, xT, yT] using hy none,
      fun m hm ↦ (realize_exPowFormula A m yT _).mp (hy (some ⟨m, hm⟩))⟩
  let S := { x : K // ∀ m : ℕ, 0 < m → ∃ w : K, w ^ m = x }
  let seq : ℕ → S := Nat.rec ⟨z₀, hz₀⟩ fun k s ↦
    let h := hstep_ex s.1 s.2 (k + 1) (Nat.succ_pos k)
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  exact ⟨fun k ↦ (seq k).1, rfl, fun k ↦
    (Classical.choose_spec (hstep_ex (seq k).1 (seq k).2 (k + 1) (Nat.succ_pos k))).1⟩

/-- In an `ℵ₁`-saturated valued field with divisible value group, every nonzero element `γ₀` has
the same valuation as the base of a compatible sequence of `(k + 1)`-th roots `γ : ℕ → K`. -/
theorem exists_divisible_power_chain_same_val {K : Type u} [_root_.Field K]
    {A : ValuationSubring K}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing K (valStructure A) (Order.succ ℵ₀))
    (hdiv : A.IsDivisibleValueGroup) {γ₀ : K} (hγ₀ : γ₀ ≠ 0) :
    ∃ γ : ℕ → K, A.valuation (γ 0) = A.valuation γ₀ ∧ ∀ k : ℕ, (γ (k + 1)) ^ (k + 1) = γ k := by
  let _ := valStructure A; let _ := FirstOrder.Ring.compatibleRingOfRing K
  let xT : Language.ring.Term ((PUnit.{u + 1} ⊕ Unit) ⊕ Fin 0) :=
    Term.var (Sum.inl (Sum.inl PUnit.unit))
  let yT : Language.ring.Term ((PUnit.{u + 1} ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let Φ : Fin 3 ⊕ PNat → Language.valuedRing.Formula (PUnit.{u + 1} ⊕ Unit) := fun
    | Sum.inl 0 => ∼(ringTerm yT =' ringTerm 0) | Sum.inl 1 => ∼(valLtFormula yT xT)
    | Sum.inl 2 => ∼(valLtFormula xT yT) | Sum.inr m => exPowFormula m.1 yT
  obtain ⟨z₀, hz₀⟩ := exists_realize_of_finset_sat hsat (fun _ : PUnit.{u + 1} ↦ γ₀) Φ fun s ↦ by
    let M : ℕ := ∏ o ∈ s, match o with | Sum.inl _ => 1 | Sum.inr m => m.1
    have hM : 0 < M :=
      Finset.prod_pos fun o _ ↦ by cases o with | inl _ => exact one_pos | inr m => exact m.2
    obtain ⟨h, hh⟩ := (isDivisibleValueGroup_iff.mp hdiv) M hM.ne'
      (Units.mk0 (A.valuation γ₀) (A.valuation.ne_zero_iff.mpr hγ₀))
    obtain ⟨y, hy⟩ := A.valuation_surjective (h : A.ValueGroup)
    have hval : A.valuation (y ^ M) = A.valuation γ₀ := by
      rw [map_pow, hy]; exact congrArg Units.val hh
    have hy0 : y ^ M ≠ 0 := fun h0 ↦ A.valuation.ne_zero_iff.mpr hγ₀ (by rw [← hval, h0, map_zero])
    refine ⟨y ^ M, fun o ho ↦ ?_⟩; rcases o with i | m
    · fin_cases i
      · simpa [Φ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          realize_ringTerm_valStructure, yT] using hy0
      · change ¬ @Formula.Realize _ K (valStructure A) _ (valLtFormula yT xT) _
        rw [realize_valLtFormula A yT xT _ (by simpa [xT] using hγ₀)]; exact not_lt_of_ge hval.ge
      · change ¬ @Formula.Realize _ K (valStructure A) _ (valLtFormula xT yT) _
        rw [realize_valLtFormula A xT yT _ (by simpa [yT] using hy0)]; exact not_lt_of_ge hval.le
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
        (fun o : Fin 3 ⊕ PNat ↦ match o with | Sum.inl _ => 1 | Sum.inr m => m.1) ho
      exact (realize_exPowFormula A m.1 yT _).mpr ⟨y ^ q, by rw [← pow_mul, mul_comm, ← hq]; rfl⟩
  have hz0 : z₀ ≠ 0 := by simpa [Φ, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_ringTerm_valStructure, yT] using hz₀ (Sum.inl 0)
  have h1 : ¬ A.valuation z₀ < A.valuation γ₀ := by
    have := hz₀ (Sum.inl 1)
    change ¬ @Formula.Realize _ K (valStructure A) _ (valLtFormula yT xT) _ at this
    rwa [realize_valLtFormula A yT xT _ (by simpa [xT] using hγ₀)] at this
  have h2 : ¬ A.valuation γ₀ < A.valuation z₀ := by
    have := hz₀ (Sum.inl 2)
    change ¬ @Formula.Realize _ K (valStructure A) _ (valLtFormula xT yT) _ at this
    rwa [realize_valLtFormula A xT yT _ (by simpa [yT] using hz0)] at this
  obtain ⟨γ, h0, hstep⟩ := exists_chain_of_all_pows hsat fun m hm ↦
    (realize_exPowFormula A m yT _).mp (hz₀ (Sum.inr ⟨m, hm⟩))
  exact ⟨γ, h0 ▸ le_antisymm (not_lt.mp h2) (not_lt.mp h1), hstep⟩

private lemma exists_between_of_ne_top_divisible {L : Type v} [_root_.Field L]
    {B : ValuationSubring L} (hB_ne : B ≠ ⊤) (hB_div : B.IsDivisibleValueGroup)
    (lo hi : Finset L) (hlo0 : ∀ a ∈ lo, a ≠ 0) (hhi0 : ∀ b ∈ hi, b ≠ 0)
    (hlt : ∀ a ∈ lo, ∀ b ∈ hi, B.valuation a < B.valuation b) :
    ∃ x : L, x ≠ 0 ∧ (∀ a ∈ lo, B.valuation a < B.valuation x) ∧
      (∀ b ∈ hi, B.valuation x < B.valuation b) := by
  have hex_gt1 : ∃ π : L, π ≠ 0 ∧ 1 < B.valuation π := by
    have hnot : ¬ ∀ x : L, x ∈ B :=
      fun h ↦ hB_ne (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
    push Not at hnot; obtain ⟨π, hπ⟩ := hnot
    exact ⟨π, fun h0 ↦ hπ (h0 ▸ B.zero_mem),
      lt_of_not_ge fun hle ↦ hπ ((B.valuation_le_one_iff π).mp hle)⟩
  obtain ⟨π, hπ0, hπ1⟩ := hex_gt1; rcases lo.eq_empty_or_nonempty with rfl | hlo_ne
  · rcases hi.eq_empty_or_nonempty with rfl | hhi_ne
    · exact ⟨1, one_ne_zero, by simp, by simp⟩
    · obtain ⟨b₀, hb₀, hmin⟩ := hi.exists_min_image B.valuation hhi_ne
      refine ⟨b₀ / π, div_ne_zero (hhi0 b₀ hb₀) hπ0, by simp,
        fun b hb ↦ lt_of_lt_of_le ?_ (hmin b hb)⟩
      rw [map_div₀, div_lt_iff₀ (zero_lt_one.trans hπ1)]
      exact lt_mul_of_one_lt_right (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (hhi0 b₀ hb₀))) hπ1
  · obtain ⟨a₀, ha₀, hmax⟩ := lo.exists_max_image B.valuation hlo_ne
    have ha₀0 := hlo0 a₀ ha₀; have ha₀p := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr ha₀0)
    rcases hi.eq_empty_or_nonempty with rfl | hhi_ne
    · refine ⟨a₀ * π, mul_ne_zero ha₀0 hπ0, fun a ha ↦ lt_of_le_of_lt (hmax a ha) ?_, by simp⟩
      rw [map_mul]; exact lt_mul_of_one_lt_right ha₀p hπ1
    · obtain ⟨b₀, hb₀, hmin⟩ := hi.exists_min_image B.valuation hhi_ne
      obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp hB_div) 2 (by decide)
        (Units.mk0 (B.valuation (b₀ / a₀))
          (B.valuation.ne_zero_iff.mpr (div_ne_zero (hhi0 b₀ hb₀) ha₀0)))
      obtain ⟨w, hw⟩ := B.valuation_surjective (u : B.ValueGroup)
      have hw0 : w ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hw, h0, map_zero])
      have hw_sq : B.valuation w ^ 2 = B.valuation (b₀ / a₀) := by
        rw [hw]; exact congrArg Units.val hu
      have hdiv_gt1 : 1 < B.valuation (b₀ / a₀) := by
        rw [map_div₀]; exact (one_lt_div₀ ha₀p).mpr (hlt a₀ ha₀ b₀ hb₀)
      have hw_gt1 : 1 < B.valuation w := by_contra fun hle ↦ not_lt_of_ge
        ((sq (B.valuation w)).symm ▸ (mul_le_mul' (not_lt.mp hle) (not_lt.mp hle)).trans (by simp))
        (hw_sq ▸ hdiv_gt1)
      have hw_lt : B.valuation w < B.valuation (b₀ / a₀) := by
        rw [← hw_sq, sq]; exact lt_mul_of_one_lt_right (zero_lt_one.trans hw_gt1) hw_gt1
      refine ⟨a₀ * w, mul_ne_zero ha₀0 hw0, fun a ha ↦ lt_of_le_of_lt (hmax a ha) ?_,
        fun b hb ↦ lt_of_lt_of_le ?_ (hmin b hb)⟩
      · rw [map_mul]; exact lt_mul_of_one_lt_right ha₀p hw_gt1
      · rw [map_mul]; exact (mul_lt_mul_of_pos_left hw_lt ha₀p).trans_eq (by rw [← map_mul,
        mul_div_cancel₀ _ ha₀0])

/-- In an `ℵ₁`-saturated nontrivial valued field with divisible value group, every countable
order cut in the value group is realized by the base of a compatible power chain `δ : ℕ → L`. -/
theorem exists_divisible_power_chain_cut {L : Type v} [_root_.Field L]
    {B : ValuationSubring L}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    (hB_ne : B ≠ ⊤) (hB_div : B.IsDivisibleValueGroup)
    {I : Type v} [Countable I] (c : I → L) (lo hi : Set I)
    (hlo0 : ∀ i ∈ lo, c i ≠ 0) (hhi0 : ∀ j ∈ hi, c j ≠ 0)
    (hcut : ∀ i ∈ lo, ∀ j ∈ hi, B.valuation (c i) < B.valuation (c j)) :
    ∃ δ : ℕ → L, δ 0 ≠ 0 ∧ (∀ i ∈ lo, B.valuation (c i) < B.valuation (δ 0)) ∧
      (∀ j ∈ hi, B.valuation (δ 0) < B.valuation (c j)) ∧ ∀ k : ℕ, (δ (k + 1)) ^ (k + 1) = δ k := by
  classical
  let _ := valStructure B; let _ := FirstOrder.Ring.compatibleRingOfRing L
  let yT : Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let cT : I → Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl (Sum.inl i))
  let Φ : (Unit ⊕ PNat) ⊕ (lo ⊕ hi) → Language.valuedRing.Formula (I ⊕ Unit) := fun
    | Sum.inl (Sum.inl ()) => ∼(ringTerm yT =' ringTerm 0)
    | Sum.inl (Sum.inr m) => exPowFormula m.1 yT
    | Sum.inr (Sum.inl i) => valLtFormula (cT i.1) yT
    | Sum.inr (Sum.inr j) => valLtFormula yT (cT j.1)
  obtain ⟨z₀, hz₀⟩ := exists_realize_of_finset_sat hsat c Φ fun s ↦ by
    let slo : Finset L := s.biUnion fun o ↦ match o with | Sum.inr (Sum.inl i) => {c i.1} | _ => ∅
    let shi : Finset L := s.biUnion fun o ↦ match o with | Sum.inr (Sum.inr j) => {c j.1} | _ => ∅
    have hslo : ∀ a ∈ slo, ∃ i ∈ lo, a = c i := fun a ha ↦ by
      rcases Finset.mem_biUnion.mp ha with ⟨(_ | _) | (i | _), _, h⟩
      any_goals exact (Finset.notMem_empty _ h).elim
      exact ⟨i.1, i.2, Finset.mem_singleton.mp h⟩
    have hshi : ∀ b ∈ shi, ∃ j ∈ hi, b = c j := fun b hb ↦ by
      rcases Finset.mem_biUnion.mp hb with ⟨(_ | _) | (_ | j), _, h⟩
      any_goals exact (Finset.notMem_empty _ h).elim
      exact ⟨j.1, j.2, Finset.mem_singleton.mp h⟩
    obtain ⟨x, hx0, hxlo, hxhi⟩ := exists_between_of_ne_top_divisible hB_ne hB_div slo shi
      (fun a ha ↦ by obtain ⟨i, hi, rfl⟩ := hslo a ha; exact hlo0 i hi)
      (fun b hb ↦ by obtain ⟨j, hj, rfl⟩ := hshi b hb; exact hhi0 j hj)
      (fun a ha b hb ↦ by
        obtain ⟨i, hi, rfl⟩ := hslo a ha; obtain ⟨j, hj, rfl⟩ := hshi b hb
        exact hcut i hi j hj)
    let fM : (Unit ⊕ PNat) ⊕ (lo ⊕ hi) → ℕ := fun | Sum.inl (Sum.inr m) => m.1 | _ => 1
    let M : ℕ := ∏ o ∈ s, fM o
    have hM : 0 < M := Finset.prod_pos fun o _ ↦ by
      rcases o with (_ | m) | (_ | _) <;> [exact one_pos; exact m.2; exact one_pos; exact one_pos]
    obtain ⟨u, hu⟩ := (isDivisibleValueGroup_iff.mp hB_div) M hM.ne'
      (Units.mk0 (B.valuation x) (B.valuation.ne_zero_iff.mpr hx0))
    obtain ⟨y, hy⟩ := B.valuation_surjective (u : B.ValueGroup)
    have hval : B.valuation (y ^ M) = B.valuation x := by
      rw [map_pow, hy]; exact congrArg Units.val hu
    have hy0 : y ^ M ≠ 0 := fun h0 ↦ B.valuation.ne_zero_iff.mpr hx0 (by rw [← hval, h0, map_zero])
    refine ⟨y ^ M, fun o ho ↦ ?_⟩; rcases o with (_ | m) | (i | j)
    · simpa [Φ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        realize_ringTerm_valStructure, yT] using hy0
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem fM ho
      exact (realize_exPowFormula B m.1 yT _).mpr ⟨y ^ q, by rw [← pow_mul, mul_comm, ← hq]; rfl⟩
    · exact (realize_valLtFormula B (cT i.1) yT _ (by simpa [yT] using hy0)).mpr (hval ▸
        hxlo (c i.1) (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl i), ho,
          Finset.mem_singleton_self _⟩))
    · exact (realize_valLtFormula B yT (cT j.1) _ (by simpa [cT] using hhi0 _ j.2)).mpr (hval ▸
        hxhi (c j.1) (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr j), ho,
          Finset.mem_singleton_self _⟩))
  have hz0 : z₀ ≠ 0 := by
    have h := hz₀ (Sum.inl (Sum.inl ()))
    simpa [Φ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_ringTerm_valStructure, yT] using h
  obtain ⟨δ, h0, hstep⟩ := exists_chain_of_all_pows hsat fun m hm ↦
    (realize_exPowFormula B m yT _).mp (hz₀ (Sum.inl (Sum.inr ⟨m, hm⟩)))
  exact ⟨δ, h0 ▸ hz0, fun i hi ↦ h0 ▸ (realize_valLtFormula B (cT i) yT _
      (by simpa [yT] using hz0)).mp (hz₀ (Sum.inr (Sum.inl ⟨i, hi⟩))),
    fun j hj ↦ h0 ▸ (realize_valLtFormula B yT (cT j) _
      (by simpa [cT] using hhi0 j hj)).mp (hz₀ (Sum.inr (Sum.inr ⟨j, hj⟩))), hstep⟩

/-- Every countable pseudo-Cauchy sequence in an `ℵ₁`-saturated valued field has a pseudo-limit. -/
theorem exists_pseudoLimit_of_aleph1_saturated {L : Type v} [_root_.Field L]
    {B : ValuationSubring L}
    (hsat : @Language.IsLambdaSaturated Language.valuedRing L (valStructure B) (Order.succ ℵ₀))
    {b : ℕ → L} (hb : IsPseudoCauchy B b) : ∃ y : L, IsPseudoLimit B b y := by
  let _ := valStructure B; let _ := FirstOrder.Ring.compatibleRingOfRing L
  let I := ULift.{v} ℕ; let b' : I → L := fun i ↦ b i.down
  let yT : Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let bT : ℕ → Language.ring.Term ((I ⊕ Unit) ⊕ Fin 0) := fun n ↦
    Term.var (Sum.inl (Sum.inl (ULift.up n)))
  have hd : ∀ n, b (n + 1) - b n ≠ 0 := fun n ↦
    B.valuation.ne_zero_iff.mp (hb.valuation_sub_pos (Nat.lt_succ_self n)).ne'
  obtain ⟨y, hy⟩ := exists_realize_of_finset_sat hsat b'
    (fun n : ℕ ↦ valLtFormula (yT + -bT (n + 1)) (bT (n + 1) + -bT n)) fun s ↦ by
      refine ⟨b (s.sup id + 2), fun n hn ↦ ?_⟩
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      exact (realize_valLtFormula B _ _ (Sum.elim b' (fun _ ↦ b (s.sup id + 2)))
        (by simpa [bT, b', sub_eq_add_neg] using hd n)).mpr
          (by simpa [yT, bT, b', sub_eq_add_neg] using hb (Nat.lt_succ_self n) (by omega))
  have hstep : ∀ n : ℕ, B.valuation (y - b (n + 1)) < B.valuation (b (n + 1) - b n) := fun n ↦ by
    simpa [yT, bT, b', sub_eq_add_neg] using (realize_valLtFormula B _ _ (Sum.elim b' (fun _ ↦ y))
      (by simpa [bT, b', sub_eq_add_neg] using hd n)).mp (hy n)
  have heq : ∀ n : ℕ, B.valuation (y - b n) = B.valuation (b (n + 1) - b n) := fun n ↦ by
    rw [show y - b n = (b (n + 1) - b n) + (y - b (n + 1)) by ring]
    exact B.valuation.map_add_eq_of_lt_left (hstep n)
  exact ⟨y, fun ρ σ hρσ ↦ strictAnti_nat_of_succ_lt (f := fun n ↦ B.valuation (y - b n))
    (fun n ↦ (hstep n).trans_eq (heq n).symm) hρσ⟩

end SaturationTools

end PaperLib.FirstOrder.ValuedField
