module

public import PaperLib.CategoryTheory.Functor.BurnsideRing.BurnsideRing
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Mark Homomorphisms and Prime Spectrum of the Simple Burnside Ring

This module develops the theory of mark homomorphisms on Webb's Burnside ring
`WebbBurnsideRing C` and the simple Burnside ring `SimpleBurnsideRing C` over a finite category
`C`, classifies all unital ring homomorphisms from `SimpleBurnsideRing C` into commutative
integral domains, and gives the complete description of the prime spectrum
`Spec(B^S(C))`.

## Main declarations

* `PaperLib.CategoryTheory.csetMark`: the mark map `(S, Ω) ↦ |Hom(S, Ω)| : ℤ`.
* `PaperLib.CategoryTheory.webbMark`: the unital ring homomorphism `φ_S : WebbBurnsideRing C →+* ℤ`
  associated with an indecomposable finite `C`-set `S`.
* `PaperLib.CategoryTheory.simpleMark`: the unital ring homomorphism
  `φ_S : SimpleBurnsideRing C →+* ℤ` associated with a simple `C`-set `S`, satisfying
  `simpleMark S ∘ socleRingHom C = webbMark S`.
* `PaperLib.CategoryTheory.hom_eval_injective_of_isSimpleCSet`: injectivity of evaluation at any
  element in the support of a simple `C`-set `S`.
* `PaperLib.CategoryTheory.ringHom_eq_intCast_comp_simpleMark`: every unital ring homomorphism
  `φ : SimpleBurnsideRing C →+* R` into a commutative integral domain `R` has the form
  `x ↦ (simpleMark S x : R)` for some simple `C`-set `S`.
* `PaperLib.CategoryTheory.minimalPrime`, `PaperLib.CategoryTheory.maximalPrime`,
  `PaperLib.CategoryTheory.isMaximal_maximalPrime`,
  `PaperLib.CategoryTheory.minimalPrime_lt_maximalPrime`,
  `PaperLib.CategoryTheory.isPrime_iff_eq_minimalPrime_or_maximalPrime`,
  `PaperLib.CategoryTheory.minimalPrime_eq_iff`: complete classification of prime and maximal
  ideals of `SimpleBurnsideRing C`.
-/

open CategoryTheory

public section

namespace PaperLib.CategoryTheory

universe u

section Marks

/-- The integer-valued mark `|Hom_{C-Set}(S, Ω)|` counting natural transformations from `S` to
`Ω`. -/
noncomputable def csetMark {C : Type u} [SmallCategory C] (S Ω : CSet C) : ℤ :=
  (Nat.card (S ⟶ Ω) : ℤ)

lemma csetMark_def {C : Type u} [SmallCategory C] (S Ω : CSet C) :
    csetMark S Ω = (Nat.card (S ⟶ Ω) : ℤ) := by rfl

private lemma finite_hom_cset {C : Type u} [SmallCategory C] [FinCategory C] (S Ω : CSet C) :
    Finite (S ⟶ Ω) :=
  Finite.of_injective (fun η : S ⟶ Ω => fun x : C => (η.app x : S.obj x → Ω.obj x))
    (fun _ _ h => by
      ext x a
      exact congr_fun (congr_fun h x) a)

/-- Isomorphic `C`-sets have equal mark values. -/
theorem csetMark_congr {C : Type u} [SmallCategory C] {S₁ S₂ Ω₁ Ω₂ : CSet C}
    (eS : S₁ ≅ S₂) (eΩ : Ω₁ ≅ Ω₂) :
    csetMark S₁ Ω₁ = csetMark S₂ Ω₂ := by
  simp only [csetMark_def]
  exact congrArg Nat.cast (Nat.card_congr
    { toFun := fun η => eS.inv ≫ η ≫ eΩ.hom
      invFun := fun ξ => eS.hom ≫ ξ ≫ eΩ.inv
      left_inv := fun η => by simp [Category.assoc]
      right_inv := fun ξ => by simp [Category.assoc] })

/-- Every `C`-set admits a unique natural transformation into the terminal `C`-set `unitCSet C`,
so `csetMark S (unitCSet C) = 1`. -/
@[simp] theorem csetMark_unitCSet {C : Type u} [SmallCategory C] (S : CSet C) :
    csetMark S (unitCSet C) = 1 := by
  have hSub : Subsingleton (S ⟶ unitCSet C) := ⟨fun _ _ => by ext⟩
  have hInh : Inhabited (S ⟶ unitCSet C) :=
    ⟨{ app := fun _ => FintypeCat.homMk (fun _ => PUnit.unit)
       naturality := fun _ _ _ => rfl }⟩
  simp only [csetMark_def, Nat.card_unique, Nat.cast_one]

/-- Precomposition with the socle inclusion induces a bijection
`(S ⟶ (csetSocle Ω).toCSet) ≃ (S ⟶ Ω)` for every simple `C`-set `S`, so
`csetMark S (csetSocle Ω).toCSet = csetMark S Ω`. -/
@[simp] theorem csetMark_csetSocle {C : Type u} [SmallCategory C] (S Ω : CSet C)
    [IsSimpleCSet S] :
    csetMark S (csetSocle Ω).toCSet = csetMark S Ω := by
  simp only [csetMark_def]
  exact congrArg Nat.cast (Nat.card_congr (csetSocle.homEquiv S Ω))

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- Marks are multiplicative with respect to Cartesian products of `C`-sets. -/
@[simp] theorem csetMark_prodCSet (S Ω Λ : CSet C) :
    csetMark S (prodCSet Ω Λ) = csetMark S Ω * csetMark S Λ := by
  have := finite_hom_cset S Ω
  have := finite_hom_cset S Λ
  simp only [csetMark_def]
  rw [Nat.card_congr (prodCSet.homEquiv S Ω Λ), Nat.card_prod, Nat.cast_mul]

/-- Marks out of an indecomposable `C`-set are additive with respect to disjoint unions. -/
@[simp] theorem csetMark_sumCSet_of_isIndecomposableCSet (S Ω Λ : CSet C)
    [IsIndecomposableCSet S] :
    csetMark S (sumCSet Ω Λ) = csetMark S Ω + csetMark S Λ := by
  have := finite_hom_cset S Ω
  have := finite_hom_cset S Λ
  simp only [csetMark_def]
  rw [Nat.card_congr (IsIndecomposableCSet.homSumEquiv : (S ⟶ sumCSet Ω Λ) ≃ _),
    Nat.card_sum, Nat.cast_add]

/-- The mark ring homomorphism `φ_S : WebbBurnsideRing C →+* ℤ` associated with an indecomposable
finite `C`-set `S`. -/
noncomputable def webbMark (S : CSet C) [IsIndecomposableCSet S] :
    WebbBurnsideRing C →+* ℤ :=
  WebbBurnsideRing.liftRingHom (csetMark S)
    (fun {_ _ : CSet C} ⟨e⟩ => csetMark_congr (Iso.refl S) e)
    (fun Ω Λ => csetMark_sumCSet_of_isIndecomposableCSet S Ω Λ)
    (csetMark_unitCSet S)
    (fun Ω Λ => csetMark_prodCSet S Ω Λ)

@[simp] theorem webbMark_of (S Ω : CSet C) [IsIndecomposableCSet S] :
    webbMark S (WebbBurnsideRing.of Ω) = csetMark S Ω :=
  WebbBurnsideRing.liftRingHom_of (csetMark S)
    (fun {_ _ : CSet C} ⟨e⟩ => csetMark_congr (Iso.refl S) e)
    (fun Ω₁ Ω₂ => csetMark_sumCSet_of_isIndecomposableCSet S Ω₁ Ω₂)
    (csetMark_unitCSet S)
    (fun Ω₁ Ω₂ => csetMark_prodCSet S Ω₁ Ω₂) Ω

/-- The mark ring homomorphism `φ_S : SimpleBurnsideRing C →+* ℤ` associated with a simple
`C`-set `S`. -/
noncomputable def simpleMark (S : CSet C) [IsSimpleCSet S] :
    SimpleBurnsideRing C →+* ℤ :=
  SimpleBurnsideRing.liftRingHom (fun Ω : SemisimpleCSet C => csetMark S Ω.1)
    (fun {_ _ : SemisimpleCSet C} ⟨e⟩ => csetMark_congr (Iso.refl S) e)
    (fun Ω Λ : SemisimpleCSet C => csetMark_sumCSet_of_isIndecomposableCSet S Ω.1 Λ.1)
    ((csetMark_csetSocle S (unitCSet C)).trans (csetMark_unitCSet S))
    (fun Ω Λ : SemisimpleCSet C =>
      (csetMark_csetSocle S (prodCSet Ω.1 Λ.1)).trans (csetMark_prodCSet S Ω.1 Λ.1))

@[simp] theorem simpleMark_of (S Ω : CSet C) [IsSimpleCSet S] [IsSemisimpleCSet Ω] :
    simpleMark S (SimpleBurnsideRing.of Ω) = csetMark S Ω :=
  SimpleBurnsideRing.liftRingHom_of (fun Λ : SemisimpleCSet C => csetMark S Λ.1)
    (fun {_ _ : SemisimpleCSet C} ⟨e⟩ => csetMark_congr (Iso.refl S) e)
    (fun Ω₁ Ω₂ : SemisimpleCSet C => csetMark_sumCSet_of_isIndecomposableCSet S Ω₁.1 Ω₂.1)
    ((csetMark_csetSocle S (unitCSet C)).trans (csetMark_unitCSet S))
    (fun Ω₁ Ω₂ : SemisimpleCSet C =>
      (csetMark_csetSocle S (prodCSet Ω₁.1 Ω₂.1)).trans (csetMark_prodCSet S Ω₁.1 Ω₂.1)) Ω

theorem simpleMark_ofSocle (S Ω : CSet C) [IsSimpleCSet S] :
    simpleMark S (SimpleBurnsideRing.ofSocle Ω) = csetMark S Ω := by
  rw [SimpleBurnsideRing.ofSocle_csetSocle]
  exact (simpleMark_of S (csetSocle Ω).toCSet).trans (csetMark_csetSocle S Ω)

/-- Compatibility of marks with `SimpleBurnsideRing.socleRingHom`:
`simpleMark S ∘ socleRingHom C = webbMark S`. -/
@[simp] theorem simpleMark_comp_socleRingHom (S : CSet C) [IsSimpleCSet S] :
    (simpleMark S).comp (SimpleBurnsideRing.socleRingHom C) = webbMark S := by
  ext x
  induction x using WebbBurnsideRing.induction_on with
  | h_zero => rw [RingHom.comp_apply, map_zero, map_zero, map_zero]
  | h_of Ω =>
    rw [RingHom.comp_apply, SimpleBurnsideRing.socleRingHom_of, simpleMark_ofSocle, webbMark_of]
  | h_add a b ha hb =>
    rw [RingHom.comp_apply, map_add, map_add, ← RingHom.comp_apply, ← RingHom.comp_apply, ha,
      hb, map_add]
  | h_neg a ha =>
    rw [RingHom.comp_apply, map_neg, map_neg, ← RingHom.comp_apply, ha, map_neg]

/-- The diagonal mark value `φ_S([S])` of any simple `C`-set `S` is strictly positive. -/
theorem simpleMark_self_pos (S : CSet C) [IsSimpleCSet S] :
    0 < simpleMark S (SimpleBurnsideRing.of S) := by
  have := finite_hom_cset S S
  have : Nonempty (S ⟶ S) := ⟨𝟙 S⟩
  rw [simpleMark_of, csetMark_def]
  exact Int.natCast_pos.mpr Finite.card_pos

theorem simpleMark_self_ne_zero (S : CSet C) [IsSimpleCSet S] :
    simpleMark S (SimpleBurnsideRing.of S) ≠ 0 :=
  (simpleMark_self_pos S).ne'

omit [FinCategory C] in
/-- Support-evaluation injectivity: for any simple `C`-set `S`, any `C`-set `T`, any object
`x : C`, and any element `a : S.obj x`, the evaluation map `η ↦ η.app x a` from `(S ⟶ T)` into
`T.obj x` is injective. -/
theorem hom_eval_injective_of_isSimpleCSet {S T : CSet C} [IsSimpleCSet S] {x : C}
    (a : S.obj x) :
    Function.Injective (fun η : S ⟶ T => η.app x a) := by
  intro η₁ η₂ h
  ext y b
  have hb : b ∈ (generatedSubCSet S x a).obj y := by
    rw [generatedSubCSet_eq_top x a]
    trivial
  rcases hb with ⟨α, rfl⟩
  have h1 : η₁.app y (S.map α a) = T.map α (η₁.app x a) := NatTrans.naturality_apply η₁ α a
  have h2 : η₂.app y (S.map α a) = T.map α (η₂.app x a) := NatTrans.naturality_apply η₂ α a
  exact h1.trans ((congrArg (T.map α) h).trans h2.symm)

end Marks

section DomainClassification

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- Every unital ring homomorphism `φ : SimpleBurnsideRing C →+* R` from `SimpleBurnsideRing C`
into a commutative integral domain `R` factors through the mark homomorphism `simpleMark S` of
some simple `C`-set `S`: `φ x = (simpleMark S x : R)` for all `x`. -/
theorem ringHom_eq_intCast_comp_simpleMark {R : Type*} [CommRing R] [IsDomain R]
    (φ : SimpleBurnsideRing C →+* R) :
    ∃ (S : CSet C) (_ : IsSimpleCSet S),
      φ = (Int.castRingHom R).comp (simpleMark S) := by
  classical
  let hFinCode : Fintype (SimpleCSetCode C) := Fintype.ofFinite (SimpleCSetCode C)
  let rep : SimpleCSetCode C → CSet C := fun c => Classical.choose (simpleCode_surjective c)
  have hrep : ∀ c : SimpleCSetCode C, IsSimpleCSet (rep c) :=
    fun c => (Classical.choose_spec (simpleCode_surjective c)).1
  have hrep_eq : ∀ c : SimpleCSetCode C,
      @simpleCode C _ _ (rep c) (hrep c) = c :=
    fun c => (Classical.choose_spec (simpleCode_surjective c)).2
  let candidates : Finset (SimpleCSetCode C) :=
    Finset.univ.filter fun c =>
      @OfNat.ofNat R 0 Zero.toOfNat0 ≠
        φ (@SimpleBurnsideRing.of C _ _ (rep c)
          (@IsSimpleCSet.to_isSemisimpleCSet C _ (rep c) (hrep c)))
  have hcand : candidates.Nonempty := by
    obtain ⟨n, F, hF, ⟨e⟩⟩ :=
      (isSemisimpleCSet_iff_exists_sigma_simple (csetSocle (unitCSet C)).toCSet).mp inferInstance
    have hUnit : (1 : SimpleBurnsideRing C) =
        ∑ i : Fin n, SimpleBurnsideRing.of (F i) := by
      calc
        (1 : SimpleBurnsideRing C) =
            SimpleBurnsideRing.of (SimpleBurnsideRing.unitSocleCSet C) := by rfl
        _ = SimpleBurnsideRing.of
              (sigmaCSet (fun i : ULift.{u} (Fin n) => (F i.down))) :=
          SimpleBurnsideRing.of_congr e
        _ = ∑ i : Fin n, SimpleBurnsideRing.of (F i) :=
          SimpleBurnsideRing.of_sigmaCSet F
    have hSum : (1 : R) = ∑ i : Fin n, φ (SimpleBurnsideRing.of (F i)) := by
      rw [← map_one φ, hUnit, map_sum]
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hZero : ∀ i : Fin n, φ (SimpleBurnsideRing.of (F i)) = 0 := by
      intro i
      let c := @simpleCode C _ _ (F i) (hF i)
      obtain ⟨eFi⟩ : _root_.Nonempty (F i ≅ rep c) :=
        (@simpleCode_eq_iff C _ _ (F i) (rep c) (hF i) (hrep c)).mp (hrep_eq c).symm
      have := hrep c
      have hOf : φ (SimpleBurnsideRing.of (F i)) =
          φ (SimpleBurnsideRing.of (rep c)) :=
        congrArg φ (SimpleBurnsideRing.of_congr eFi)
      by_contra hNe
      have hcMem : c ∈ candidates := by
        simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hOf]
        exact Ne.symm hNe
      rw [hEmpty] at hcMem
      exact Finset.notMem_empty c hcMem
    simp only [hZero, Finset.sum_const_zero] at hSum
    exact one_ne_zero hSum
  obtain ⟨c₀, hc₀Mem, hc₀Max⟩ :=
    Finset.exists_max_image candidates (fun c => csetOrder (rep c)) hcand
  let S : CSet C := rep c₀
  have hS : IsSimpleCSet S := hrep c₀
  have hφS : φ (SimpleBurnsideRing.of S) ≠ 0 := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀Mem
    exact hc₀Mem.symm
  have hS_max : ∀ (U : CSet C) [IsSimpleCSet U],
      φ (SimpleBurnsideRing.of U) ≠ 0 → csetOrder U ≤ csetOrder S := by
    intro U hU hφU
    let c := simpleCode U
    obtain ⟨eU⟩ : _root_.Nonempty (U ≅ rep c) :=
      (@simpleCode_eq_iff C _ _ U (rep c) hU (hrep c)).mp (hrep_eq c).symm
    have := hrep c
    have hOf : φ (SimpleBurnsideRing.of U) =
        φ (SimpleBurnsideRing.of (rep c)) :=
      congrArg φ (SimpleBurnsideRing.of_congr eU)
    have hcMem : c ∈ candidates := by
      simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hOf]
      exact Ne.symm hφU
    calc
      csetOrder U = csetOrder (rep c) := csetOrder_congr eU
      _ ≤ csetOrder S := hc₀Max c hcMem
  refine ⟨S, hS, ?_⟩
  ext x
  induction x using SimpleBurnsideRing.induction_on_simple with
  | h_zero => simp
  | h_add a b ha hb => simp [ha, hb]
  | h_neg a ha => simp [ha]
  | h_simple T =>
    obtain ⟨n, U, hU, ⟨eSoc⟩⟩ :=
      (isSemisimpleCSet_iff_exists_sigma_simple
        (csetSocle (prodCSet S T)).toCSet).mp inferInstance
    let good : Finset (Fin n) := Finset.univ.filter fun i => _root_.Nonempty (U i ≅ S)
    let m : ℕ := good.card
    have hProd : SimpleBurnsideRing.of S * SimpleBurnsideRing.of T =
        ∑ i : Fin n, SimpleBurnsideRing.of (U i) := by
      calc
        SimpleBurnsideRing.of S * SimpleBurnsideRing.of T =
            SimpleBurnsideRing.of (csetSocle (prodCSet S T)).toCSet := by
          rw [← SimpleBurnsideRing.ofSocle_csetSocle]
          exact (SimpleBurnsideRing.of_prodCSet_of_semisimple S T).symm
        _ = SimpleBurnsideRing.of (sigmaCSet (fun i : ULift.{u} (Fin n) => U i.down)) :=
          SimpleBurnsideRing.of_congr eSoc
        _ = ∑ i : Fin n, SimpleBurnsideRing.of (U i) := SimpleBurnsideRing.of_sigmaCSet U
    have hNotGood : ∀ i : Fin n, i ∉ good →
        φ (SimpleBurnsideRing.of (U i)) = 0 ∧
          simpleMark S (SimpleBurnsideRing.of (U i)) = 0 := by
      intro i hiNot
      have hNotIso : ¬ _root_.Nonempty (U i ≅ S) := by
        simpa [good] using hiNot
      let p : U i ⟶ S :=
        sigmaCSet.iota (fun k : ULift.{u} (Fin n) => U k.down) ⟨i⟩ ≫
          eSoc.inv ≫ (csetSocle (prodCSet S T)).incl ≫ prodCSet.fst S T
      have hLe : csetOrder S ≤ csetOrder (U i) :=
        csetOrder_le_of_hom_of_isSimpleCSet p IsSimpleCSet.nonempty
      have hNe : csetOrder (U i) ≠ csetOrder S := by
        intro hEq
        have := isIso_of_hom_of_csetOrder_eq hEq p
        exact hNotIso ⟨asIso p⟩
      have hLt : csetOrder S < csetOrder (U i) := lt_of_le_of_ne hLe hNe.symm
      refine ⟨?_, ?_⟩
      · by_contra hφUi
        exact (not_le_of_gt hLt) (hS_max (U i) hφUi)
      · by_contra hMarkUi
        have := finite_hom_cset S (U i)
        have hCardNe : Nat.card (S ⟶ U i) ≠ 0 := by
          intro hCard
          apply hMarkUi
          simp only [simpleMark_of, csetMark_def, hCard, Nat.cast_zero]
        obtain ⟨q⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hCardNe)
        have hGe : csetOrder (U i) ≤ csetOrder S :=
          csetOrder_le_of_hom_of_isSimpleCSet q IsSimpleCSet.nonempty
        exact (not_le_of_gt hLt) hGe
    have hφEq : φ (SimpleBurnsideRing.of T) = (m : R) := by
      have h1 : φ (SimpleBurnsideRing.of S) * φ (SimpleBurnsideRing.of T) =
          ∑ i : Fin n, φ (SimpleBurnsideRing.of (U i)) := by
        rw [← map_mul φ, hProd, map_sum]
      have h2 : (∑ i : Fin n, φ (SimpleBurnsideRing.of (U i))) =
          φ (SimpleBurnsideRing.of S) * (m : R) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n => _root_.Nonempty (U i ≅ S))]
        have hSecond :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ _root_.Nonempty (U i ≅ S)),
              φ (SimpleBurnsideRing.of (U i))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => (hNotGood i ?_).1
          simpa [good] using hi
        have hFirst : (∑ i ∈ good, φ (SimpleBurnsideRing.of (U i))) =
            φ (SimpleBurnsideRing.of S) * (m : R) := by
          have hConst : ∑ i ∈ good, φ (SimpleBurnsideRing.of (U i)) =
              ∑ _i ∈ good, φ (SimpleBurnsideRing.of S) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            obtain ⟨ei⟩ : _root_.Nonempty (U i ≅ S) := (Finset.mem_filter.mp hi).2
            exact congrArg φ (SimpleBurnsideRing.of_congr ei)
          rw [hConst, Finset.sum_const, nsmul_eq_mul, mul_comm]
        change (∑ i ∈ good, φ (SimpleBurnsideRing.of (U i))) + _ = _
        rw [hSecond, add_zero, hFirst]
      exact mul_left_cancel₀ hφS (h1.trans h2)
    have hMarkEq : simpleMark S (SimpleBurnsideRing.of T) = (m : ℤ) := by
      have h1 : simpleMark S (SimpleBurnsideRing.of S) * simpleMark S (SimpleBurnsideRing.of T) =
          ∑ i : Fin n, simpleMark S (SimpleBurnsideRing.of (U i)) := by
        rw [← map_mul (simpleMark S), hProd, map_sum]
      have h2 : (∑ i : Fin n, simpleMark S (SimpleBurnsideRing.of (U i))) =
          simpleMark S (SimpleBurnsideRing.of S) * (m : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n => _root_.Nonempty (U i ≅ S))]
        have hSecond :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ _root_.Nonempty (U i ≅ S)),
              simpleMark S (SimpleBurnsideRing.of (U i))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => (hNotGood i ?_).2
          simpa [good] using hi
        have hFirst : (∑ i ∈ good, simpleMark S (SimpleBurnsideRing.of (U i))) =
            simpleMark S (SimpleBurnsideRing.of S) * (m : ℤ) := by
          have hConst : ∑ i ∈ good, simpleMark S (SimpleBurnsideRing.of (U i)) =
              ∑ _i ∈ good, simpleMark S (SimpleBurnsideRing.of S) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            obtain ⟨ei⟩ : _root_.Nonempty (U i ≅ S) := (Finset.mem_filter.mp hi).2
            exact congrArg (simpleMark S) (SimpleBurnsideRing.of_congr ei)
          rw [hConst, Finset.sum_const, nsmul_eq_mul, mul_comm]
        change (∑ i ∈ good, simpleMark S (SimpleBurnsideRing.of (U i))) + _ = _
        rw [hSecond, add_zero, hFirst]
      exact mul_left_cancel₀ (simpleMark_self_ne_zero S) (h1.trans h2)
    change φ (SimpleBurnsideRing.of T) = ((simpleMark S (SimpleBurnsideRing.of T) : ℤ) : R)
    rw [hφEq, hMarkEq, Int.cast_natCast]

end DomainClassification

section PrimeSpectrum

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- The minimal prime ideal `p_S := ker(simpleMark S)` of `SimpleBurnsideRing C` corresponding to
a simple `C`-set `S`. -/
noncomputable def minimalPrime (S : CSet C) [IsSimpleCSet S] :
    Ideal (SimpleBurnsideRing C) :=
  RingHom.ker (simpleMark S)

@[simp] theorem mem_minimalPrime_iff (S : CSet C) [IsSimpleCSet S]
    (x : SimpleBurnsideRing C) :
    x ∈ minimalPrime S ↔ simpleMark S x = 0 :=
  RingHom.mem_ker

instance isPrime_minimalPrime (S : CSet C) [IsSimpleCSet S] :
    (minimalPrime S).IsPrime :=
  RingHom.ker_isPrime (simpleMark S)

/-- The maximal prime ideal `p_{S, p} := ker(Z →+* ZMod p ∘ simpleMark S)` of
`SimpleBurnsideRing C` corresponding to a simple `C`-set `S` and a rational prime `p`. -/
noncomputable def maximalPrime (S : CSet C) [IsSimpleCSet S] (p : ℕ) :
    Ideal (SimpleBurnsideRing C) :=
  RingHom.ker ((Int.castRingHom (ZMod p)).comp (simpleMark S))

@[simp] theorem mem_maximalPrime_iff (S : CSet C) [IsSimpleCSet S] (p : ℕ)
    (x : SimpleBurnsideRing C) :
    x ∈ maximalPrime S p ↔ ((simpleMark S x : ℤ) : ZMod p) = 0 :=
  RingHom.mem_ker

instance isPrime_maximalPrime (S : CSet C) [IsSimpleCSet S] (p : ℕ) [Fact p.Prime] :
    (maximalPrime S p).IsPrime :=
  RingHom.ker_isPrime _

/-- Every ideal `maximalPrime S p` is a maximal ideal of `SimpleBurnsideRing C`. -/
theorem isMaximal_maximalPrime (S : CSet C) [IsSimpleCSet S] (p : ℕ) [Fact p.Prime] :
    (maximalPrime S p).IsMaximal := by
  let ψ : SimpleBurnsideRing C →+* ZMod p := (Int.castRingHom (ZMod p)).comp (simpleMark S)
  have hSurj : Function.Surjective ψ := by
    intro y
    refine ⟨((y.val : ℕ) : SimpleBurnsideRing C), ?_⟩
    change ((simpleMark S ((y.val : ℕ) : SimpleBurnsideRing C) : ℤ) : ZMod p) = y
    rw [map_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact RingHom.ker_isMaximal_of_surjective ψ hSurj

/-- The strict inclusion `minimalPrime S < maximalPrime S p` for every simple `C`-set `S` and
every rational prime `p`. -/
theorem minimalPrime_lt_maximalPrime (S : CSet C) [IsSimpleCSet S] (p : ℕ) [hp : Fact p.Prime] :
    minimalPrime S < maximalPrime S p := by
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    rw [mem_maximalPrime_iff, (mem_minimalPrime_iff S x).mp hx, Int.cast_zero]
  · intro hEq
    have hIn : ((p : ℕ) : SimpleBurnsideRing C) ∈ maximalPrime S p := by
      simp [mem_maximalPrime_iff]
    rw [← hEq, mem_minimalPrime_iff, map_natCast, Nat.cast_eq_zero] at hIn
    exact hp.out.ne_zero hIn

/-- Complete classification of prime ideals of `SimpleBurnsideRing C`: an ideal `P` is prime if
and only if `P = minimalPrime S` for some simple `C`-set `S` or `P = maximalPrime S p` for
some simple `C`-set `S` and some prime `p`. -/
theorem isPrime_iff_eq_minimalPrime_or_maximalPrime (P : Ideal (SimpleBurnsideRing C)) :
    P.IsPrime ↔
      (∃ (S : CSet C) (_ : IsSimpleCSet S), P = minimalPrime S) ∨
        (∃ (S : CSet C) (_ : IsSimpleCSet S) (p : ℕ) (_ : Fact p.Prime),
          P = maximalPrime S p) := by
  refine ⟨?_, ?_⟩
  · intro hP
    let R := SimpleBurnsideRing C ⧸ P
    have : IsDomain R := Ideal.Quotient.isDomain P
    obtain ⟨S, hS, hq⟩ := ringHom_eq_intCast_comp_simpleMark (Ideal.Quotient.mk P)
    let p := ringChar R
    by_cases hp0 : p = 0
    · have : CharP R 0 := ringChar.of_eq hp0
      refine Or.inl ⟨S, hS, ?_⟩
      ext x
      rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.congr_fun hq x]
      change ((simpleMark S x : ℤ) : R) = 0 ↔ x ∈ minimalPrime S
      rw [CharP.intCast_eq_zero_iff R 0, Nat.cast_zero, zero_dvd_iff, mem_minimalPrime_iff]
    · have hpPrime : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right hp0
      have : Fact p.Prime := ⟨hpPrime⟩
      have : CharP R p := ringChar.charP R
      refine Or.inr ⟨S, hS, p, ⟨hpPrime⟩, ?_⟩
      ext x
      rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.congr_fun hq x]
      change ((simpleMark S x : ℤ) : R) = 0 ↔ x ∈ maximalPrime S p
      rw [CharP.intCast_eq_zero_iff R p, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        mem_maximalPrime_iff]
  · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, p, hp, rfl⟩)
    · exact isPrime_minimalPrime S
    · exact isPrime_maximalPrime S p

/-- Two simple `C`-sets induce the same minimal prime ideal if and only if they are naturally
isomorphic. -/
theorem minimalPrime_eq_iff (S T : CSet C) [IsSimpleCSet S] [IsSimpleCSet T] :
    minimalPrime S = minimalPrime T ↔ _root_.Nonempty (S ≅ T) := by
  refine ⟨?_, ?_⟩
  · intro hEq
    have hST : simpleMark S (SimpleBurnsideRing.of T) ≠ 0 := by
      intro hZero
      have hMem : SimpleBurnsideRing.of T ∈ minimalPrime S :=
        (mem_minimalPrime_iff S _).mpr hZero
      rw [hEq, mem_minimalPrime_iff] at hMem
      exact simpleMark_self_ne_zero T hMem
    have hTS : simpleMark T (SimpleBurnsideRing.of S) ≠ 0 := by
      intro hZero
      have hMem : SimpleBurnsideRing.of S ∈ minimalPrime T :=
        (mem_minimalPrime_iff T _).mpr hZero
      rw [← hEq, mem_minimalPrime_iff] at hMem
      exact simpleMark_self_ne_zero S hMem
    have := finite_hom_cset S T
    have := finite_hom_cset T S
    have hCard1 : Nat.card (S ⟶ T) ≠ 0 := by
      intro h0
      apply hST
      simp [simpleMark_of, csetMark_def, h0]
    have hCard2 : Nat.card (T ⟶ S) ≠ 0 := by
      intro h0
      apply hTS
      simp [simpleMark_of, csetMark_def, h0]
    obtain ⟨η⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hCard1)
    obtain ⟨ξ⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hCard2)
    have hLe1 : csetOrder T ≤ csetOrder S :=
      csetOrder_le_of_hom_of_isSimpleCSet η IsSimpleCSet.nonempty
    have hLe2 : csetOrder S ≤ csetOrder T :=
      csetOrder_le_of_hom_of_isSimpleCSet ξ IsSimpleCSet.nonempty
    have := isIso_of_hom_of_csetOrder_eq (le_antisymm hLe2 hLe1) η
    exact ⟨asIso η⟩
  · rintro ⟨e⟩
    ext x
    have hMark : simpleMark S = simpleMark T := by
      ext y
      induction y using SimpleBurnsideRing.induction_on_simple with
      | h_zero => rw [map_zero, map_zero]
      | h_simple U =>
        rw [simpleMark_of, simpleMark_of]
        exact csetMark_congr e (Iso.refl U)
      | h_add a b ha hb => rw [map_add, map_add, ha, hb]
      | h_neg a ha => rw [map_neg, map_neg, ha]
    simp only [minimalPrime, hMark]

end PrimeSpectrum

end PaperLib.CategoryTheory
