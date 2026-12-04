module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.RingTheory.KrullDimension.PowerSeries
public import PaperLib.RingTheory.WordSeries.ChainRule
public import PaperLib.RingTheory.WordSeries.CyclicSymm
public import PaperLib.RingTheory.WordSeries.Unitriangular
public import Mathlib.RingTheory.MvPowerSeries.Order

import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.Filtration

/-!
# Abelianisation Map, Closed Commutator Kernel, and Milnor-Algebra Bridge for Word Series

This module establishes the abelianisation homomorphism `toMvPowerSeries`, its closed commutator
kernel theorem, and the abelianisation bridge from formal noncommutative Jacobi algebras to
commutative Milnor algebras in `MvPowerSeries`:
1. Words of fixed commutative exponent (`FreeMonoid.wordsWithExponent`), the surjective
   abelianisation homomorphism `toMvPowerSeries`, order bounds (`le_order_toMvPowerSeries`),
   `pderiv` intertwining (`pderiv_toMvPowerSeries_eq`), and `toMvPowerSeries_mem_span_range_X_pow`.
2. Monomial permutation differences lie in `TwoSidedIdeal.commutatorIdeal`, giving
   `TwoSidedIdeal.ker toMvPowerSeries.toRingHom = filtrationClosure (commutatorIdeal _)` over any
   finite alphabet and commutative ring, together with the induced algebra isomorphism
   `closedAbelianizationEquivMvPowerSeries`.
3. Over a commutative Noetherian ring on a finite alphabet, every ideal of `MvPowerSeries ι R` is
   `(X_i)`-adically closed (`mvPowerSeries_iInf_sup_span_X_pow_eq`), whence `toMvPowerSeries` sends
   `jacobiIdeal f` into `MvPowerSeries.jacobianIdeal (toMvPowerSeries f)` and induces the
   surjective bridges `jacobiToMvMilnor` and `abelianizationJacobiToMvMilnor`, with exact kernel
   characterisation `toMvPowerSeries_mem_jacobianIdeal_iff`.
4. Under nilpotence or finite filtration containment
   `filtrationTwoSided N ≤ jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal _`,
   `abelianizationJacobiToMvMilnor` promotes to an algebra isomorphism
   `abelianizationJacobiEquivMvMilnorOfFiltrationLe`.
5. Explicit positive and negative `Fin 2` witnesses over `ℚ`.

## Main declarations
- `FreeMonoid.wordsWithExponent`
- `TauCeti.WordSeries.toMvPowerSeries`
- `TauCeti.WordSeries.toMvPowerSeries_surjective`
- `TauCeti.WordSeries.le_order_toMvPowerSeries`
- `TauCeti.WordSeries.pderiv_toMvPowerSeries_eq`
- `TauCeti.WordSeries.toMvPowerSeries_mem_span_range_X_pow`
- `TauCeti.WordSeries.monomial_sub_monomial_mem_commutatorIdeal`
- `TauCeti.WordSeries.toMvPowerSeries_eq_zero_iff_mem_filtrationClosure_commutatorIdeal`
- `TauCeti.WordSeries.ker_toMvPowerSeries_eq_filtrationClosure_commutatorIdeal`
- `TauCeti.WordSeries.closedAbelianizationEquivMvPowerSeries`
- `TauCeti.WordSeries.mvPowerSeries_iInf_sup_span_X_pow_eq`
- `TauCeti.WordSeries.toMvPowerSeries_jacobiIdeal_le`
- `TauCeti.WordSeries.toMvPowerSeries_mem_jacobianIdeal_iff`
- `TauCeti.WordSeries.jacobiToMvMilnor`
- `TauCeti.WordSeries.abelianizationJacobiToMvMilnor`
- `TauCeti.WordSeries.abelianizationJacobiEquivMvMilnorOfFiltrationLe`
- `TauCeti.WordSeries.exists_abelianMilnor_witnesses`
-/

public section

noncomputable section

namespace FreeMonoid

section WordsWithExponent
variable {ι : Type*} [DecidableEq ι]

/-- Finset of words in `FreeMonoid ι` whose abelianisation is exponent `e : ι →₀ ℕ`. -/
def wordsWithExponent (e : ι →₀ ℕ) : Finset (FreeMonoid ι) :=
  ((Classical.choose (Quotient.exists_rep (Finsupp.toMultiset e))).permutations.toFinset.map
    ⟨ofList, fun _ _ h ↦ FreeMonoid.ext_iff.mp h⟩)

theorem wordsWithExponent_def (e : ι →₀ ℕ) :
    wordsWithExponent e =
      ((Classical.choose (Quotient.exists_rep (Finsupp.toMultiset e))).permutations.toFinset.map
        ⟨ofList, fun _ _ h ↦ FreeMonoid.ext_iff.mp h⟩) := by rfl

@[simp] theorem mem_wordsWithExponent {e : ι →₀ ℕ} {w : FreeMonoid ι} :
    w ∈ wordsWithExponent e ↔ (w.toList : Multiset ι) = Finsupp.toMultiset e := by
  simp only [wordsWithExponent_def, Finset.mem_map, List.mem_toFinset, List.mem_permutations]
  have hrep : ((Classical.choose (Quotient.exists_rep (Finsupp.toMultiset e)) : List ι) :
      Multiset ι) = Finsupp.toMultiset e :=
    Classical.choose_spec (Quotient.exists_rep (Finsupp.toMultiset e))
  exact ⟨fun ⟨l, hl, hlw⟩ ↦ hlw ▸ (Multiset.coe_eq_coe.mpr hl).trans hrep,
    fun hw ↦ ⟨w.toList, Multiset.coe_eq_coe.mp (hw.trans hrep.symm), rfl⟩⟩

@[simp] theorem wordsWithExponent_zero : wordsWithExponent (0 : ι →₀ ℕ) = {1} := by
  ext w; simp [mem_wordsWithExponent, FreeMonoid.ext_iff]

@[simp] theorem wordsWithExponent_single_one (i : ι) :
    wordsWithExponent (Finsupp.single i 1) = {of i} := by
  ext w; rw [mem_wordsWithExponent, Finset.mem_singleton, Finsupp.toMultiset_single, one_smul]
  exact ⟨fun h ↦ FreeMonoid.ext (List.perm_singleton.mp (Multiset.coe_eq_coe.mp
    (by simpa using h))), fun h ↦ by simp [h]⟩

end WordsWithExponent
end FreeMonoid

namespace TauCeti.WordSeries

section AbelianisationMap
variable {ι R : Type*}

private lemma card_filter_fin_getElem {α : Type*} [DecidableEq α] (i : α) :
    ∀ l : List α, (Finset.univ.filter fun k : Fin l.length ↦ l[k] = i).card = l.count i
  | [] => by simp
  | a :: l => by
    rw [List.count_cons, Finset.card_filter]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have ih := card_filter_fin_getElem i l; rw [Finset.card_filter] at ih
    change (if a = i then 1 else 0) + ∑ k : Fin l.length, (if l[k] = i then 1 else 0) = _
    rw [ih]; by_cases ha : a = i <;> simp [ha, add_comm]

section WordsAndHom
variable [DecidableEq ι]

private lemma ne_one_of_mem_wordsWithExponent {e : ι →₀ ℕ} (he : e ≠ 0) {w : FreeMonoid ι}
    (hw : w ∈ FreeMonoid.wordsWithExponent e) : w ≠ 1 := fun h ↦ he (by
  simpa [h] using (congrArg Multiset.toFinsupp (FreeMonoid.mem_wordsWithExponent.mp hw)).symm)

omit [DecidableEq ι] in
private lemma freeMonoid_take_i_drop {u : FreeMonoid ι} {i : ι} {k : Fin u.toList.length}
    (hi : u.toList[k.1] = i) :
    FreeMonoid.ofList (u.toList.take k.1) * FreeMonoid.of i *
      FreeMonoid.ofList (u.toList.drop (k.1 + 1)) = u := by
  have hdrop := List.drop_eq_getElem_cons k.2; rw [hi] at hdrop
  exact FreeMonoid.ext (by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.append_assoc, ← hdrop])

section SemiringAbelian
variable [CommSemiring R]

/-- Abelianisation algebra homomorphism `WordSeries ι R →ₐ[R] MvPowerSeries ι R`. -/
def toMvPowerSeries : WordSeries ι R →ₐ[R] MvPowerSeries ι R where
  toFun f := (fun e ↦ ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w f : MvPowerSeries ι R)
  map_one' := MvPowerSeries.ext fun e ↦ by
    rw [MvPowerSeries.coeff_one]
    change (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (1 : WordSeries ι R)) =
      if e = 0 then 1 else 0
    by_cases he : e = 0
    · subst he; rw [FreeMonoid.wordsWithExponent_zero, Finset.sum_singleton, coeff_one,
        ite_eq_left rfl]; simp
    · rw [ite_eq_right he]; exact Finset.sum_eq_zero fun w hw ↦ by
        rw [coeff_one, ite_eq_right (ne_one_of_mem_wordsWithExponent he hw)]
  map_mul' f g := by
    let F : MvPowerSeries ι R := fun e ↦ ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w f
    let G : MvPowerSeries ι R := fun e ↦ ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w g
    let FG : MvPowerSeries ι R := fun e ↦ ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (f * g)
    change FG = F * G; refine MvPowerSeries.ext fun e ↦ ?_; rw [MvPowerSeries.coeff_mul]
    change (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (f * g)) = ∑ p ∈ Finset.antidiagonal e,
      (∑ u ∈ FreeMonoid.wordsWithExponent p.1, coeff u f) *
        (∑ v ∈ FreeMonoid.wordsWithExponent p.2, coeff v g)
    simp_rw [coeff_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ ⟨(Multiset.toFinsupp (x.2.1.toList : Multiset ι),
        Multiset.toFinsupp (x.2.2.toList : Multiset ι)), x.2⟩) (fun y ↦ ⟨y.2.1 * y.2.2, y.2⟩)
      (fun ⟨w, p⟩ hx ↦ by
        simp only [Finset.mem_sigma, FreeMonoid.mem_wordsWithExponent,
          Finset.mem_mulAntidiagonal] at hx
        refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_product.mpr
          ⟨FreeMonoid.mem_wordsWithExponent.mpr (by simp),
            FreeMonoid.mem_wordsWithExponent.mpr (by simp)⟩⟩
        rw [← Multiset.toFinsupp_add, Multiset.coe_add, ← FreeMonoid.toList_mul, hx.2, hx.1,
          Finsupp.toMultiset_toFinsupp])
      (fun ⟨p, uv⟩ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          FreeMonoid.mem_wordsWithExponent] at hy
        exact Finset.mem_sigma.mpr ⟨FreeMonoid.mem_wordsWithExponent.mpr (by
          rw [FreeMonoid.toList_mul, ← Multiset.coe_add, hy.2.1, hy.2.2, ← Finsupp.toMultiset_add,
            hy.1]), Finset.mem_mulAntidiagonal.mpr rfl⟩)
      (fun _ hx ↦ Sigma.ext (Finset.mem_mulAntidiagonal.mp (Finset.mem_sigma.mp hx).2)
        (heq_of_eq rfl))
      (fun _ hy ↦ by
        simp only [Finset.mem_sigma, Finset.mem_product, FreeMonoid.mem_wordsWithExponent] at hy
        exact Sigma.ext (Prod.ext (by rw [hy.2.1, Finsupp.toMultiset_toFinsupp])
          (by rw [hy.2.2, Finsupp.toMultiset_toFinsupp])) (heq_of_eq rfl)) (fun _ _ ↦ rfl)
  map_zero' := MvPowerSeries.ext fun e ↦ by
    change (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (0 : WordSeries ι R)) = 0; simp
  map_add' f g := MvPowerSeries.ext fun e ↦ by
    change (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (f + g)) =
      (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w f) +
        ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w g
    simp [Finset.sum_add_distrib]
  commutes' r := MvPowerSeries.ext fun e ↦ by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    change (∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w (algebraMap R (WordSeries ι R) r)) =
      if e = 0 then (algebraMap R R) r else 0
    by_cases he : e = 0
    · subst he; rw [FreeMonoid.wordsWithExponent_zero, Finset.sum_singleton, algebraMap_eq_C,
        coeff_C, ite_eq_left rfl]; rfl
    · rw [ite_eq_right he]; exact Finset.sum_eq_zero fun w hw ↦ by
        rw [algebraMap_eq_C, coeff_C, ite_eq_right (ne_one_of_mem_wordsWithExponent he hw)]

theorem toMvPowerSeries_def (f : WordSeries ι R) (e : ι →₀ ℕ) :
    MvPowerSeries.coeff e (toMvPowerSeries f) =
      ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w f := by rfl

@[simp] theorem coeff_toMvPowerSeries (f : WordSeries ι R) (e : ι →₀ ℕ) :
    MvPowerSeries.coeff e (toMvPowerSeries f) =
      ∑ w ∈ FreeMonoid.wordsWithExponent e, coeff w f := by rfl

@[simp] theorem toMvPowerSeries_X (i : ι) :
    toMvPowerSeries (X i : WordSeries ι R) = MvPowerSeries.X i := by
  refine MvPowerSeries.ext fun e ↦ ?_; rw [coeff_toMvPowerSeries, MvPowerSeries.coeff_X]
  by_cases he : e = Finsupp.single i 1
  · subst he; rw [FreeMonoid.wordsWithExponent_single_one, Finset.sum_singleton, coeff_X,
      ite_eq_left rfl]; simp
  · rw [ite_eq_right he]; refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : w ≠ FreeMonoid.of i := fun h ↦ he (by
      simpa [h, Finsupp.toMultiset_single] using
        (congrArg Multiset.toFinsupp (FreeMonoid.mem_wordsWithExponent.mp hw)).symm)
    simp [coeff_X, hne]

@[simp] theorem toMvPowerSeries_C (r : R) :
    toMvPowerSeries (C r : WordSeries ι R) = MvPowerSeries.C r := by
  rw [← algebraMap_eq_C, (toMvPowerSeries (ι := ι) (R := R)).commutes r,
    MvPowerSeries.algebraMap_apply]; rfl

@[simp] theorem toMvPowerSeries_monomial (w : FreeMonoid ι) (r : R) :
    toMvPowerSeries (monomial w r) =
      MvPowerSeries.monomial (Multiset.toFinsupp (w.toList : Multiset ι)) r := by
  refine MvPowerSeries.ext fun e ↦ ?_; rw [coeff_toMvPowerSeries, MvPowerSeries.coeff_monomial]
  by_cases he : e = Multiset.toFinsupp (w.toList : Multiset ι)
  · subst he; rw [ite_eq_left rfl]
    exact (Finset.sum_eq_single w (fun _ _ hu ↦ by simp [ite_eq_right hu])
      (fun h ↦ absurd (FreeMonoid.mem_wordsWithExponent.mpr (by simp)) h)).trans (by simp)
  · rw [ite_eq_right he]; refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ w := fun h ↦ he (by
      simpa [h] using (congrArg Multiset.toFinsupp (FreeMonoid.mem_wordsWithExponent.mp hu)).symm)
    simp [coeff_monomial, hne]

theorem toMvPowerSeries_surjective :
    Function.Surjective (toMvPowerSeries (ι := ι) (R := R)) := by
  classical
  intro φ
  let hrep (e : ι →₀ ℕ) : ∃ l : List ι, (l : Multiset ι) = Finsupp.toMultiset e :=
    Quotient.exists_rep _
  let canon (e : ι →₀ ℕ) : FreeMonoid ι := FreeMonoid.ofList (Classical.choose (hrep e))
  have hcanon (e : ι →₀ ℕ) : canon e ∈ FreeMonoid.wordsWithExponent e :=
    FreeMonoid.mem_wordsWithExponent.mpr (by simpa [canon] using Classical.choose_spec (hrep e))
  refine ⟨mk fun w ↦ if w = canon (Multiset.toFinsupp (w.toList : Multiset ι)) then
    MvPowerSeries.coeff (Multiset.toFinsupp (w.toList : Multiset ι)) φ else 0, ?_⟩
  refine MvPowerSeries.ext fun e ↦ ?_; rw [coeff_toMvPowerSeries, Finset.sum_eq_single (canon e)]
  · have he : Multiset.toFinsupp ((canon e).toList : Multiset ι) = e := by
      rw [FreeMonoid.mem_wordsWithExponent.mp (hcanon e), Finsupp.toMultiset_toFinsupp]
    rw [coeff_mk, he, ite_eq_left rfl]
  · intro w hw hne; rw [coeff_mk, ite_eq_right_iff]; intro h; exfalso; apply hne
    rwa [FreeMonoid.mem_wordsWithExponent.mp hw, Finsupp.toMultiset_toFinsupp] at h
  · exact fun h ↦ absurd (hcanon e) h

theorem le_order_toMvPowerSeries {n : ℕ} {f : WordSeries ι R} (hf : f ∈ filtration n) :
    (n : ℕ∞) ≤ (toMvPowerSeries f).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [coeff_toMvPowerSeries]; refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hlen : w.toList.length < n := by
    have h1 := congrArg Multiset.card (FreeMonoid.mem_wordsWithExponent.mp hw)
    rw [Multiset.coe_card, Finsupp.card_toMultiset] at h1
    simpa only [Finsupp.degree, Finsupp.sum_apply, id_eq] using h1 ▸ hd
  rw [mem_filtration] at hf; exact hf w hlen

/-- Exact derivative intertwining:
`∂_i (toMvPowerSeries f) = toMvPowerSeries (cyclicDeriv i f)`. -/
theorem pderiv_toMvPowerSeries_eq (i : ι) (f : WordSeries ι R) :
    MvPowerSeries.pderiv i (toMvPowerSeries f) = toMvPowerSeries (cyclicDeriv i f) := by
  refine MvPowerSeries.ext fun e ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_toMvPowerSeries, coeff_toMvPowerSeries]
  simp_rw [coeff_cyclicDeriv]; rw [Finset.sum_sigma']
  have hL : (∑ u ∈ FreeMonoid.wordsWithExponent (e + Finsupp.single i 1), coeff u f) *
        ((e i : R) + 1) =
      ∑ x ∈ (FreeMonoid.wordsWithExponent (e + Finsupp.single i 1)).sigma (fun u ↦
        Finset.univ.filter fun k : Fin u.toList.length ↦ u.toList[k] = i), coeff x.1 f := by
    rw [Finset.sum_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    dsimp only; rw [Finset.sum_const, card_filter_fin_getElem, ← Multiset.coe_count,
      FreeMonoid.mem_wordsWithExponent.mp hu, Finsupp.count_toMultiset, Finsupp.add_apply,
      Finsupp.single_apply, ite_eq_left rfl, nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]
  rw [hL]
  refine Finset.sum_nbij'
    (fun x ↦ ⟨FreeMonoid.ofList (x.1.toList.drop (x.2.1 + 1) ++ x.1.toList.take x.2.1),
      (FreeMonoid.ofList (x.1.toList.drop (x.2.1 + 1)),
        FreeMonoid.ofList (x.1.toList.take x.2.1))⟩)
    (fun y ↦ ⟨y.2.2 * FreeMonoid.of i * y.2.1,
      ⟨y.2.2.toList.length, by simp [FreeMonoid.toList_mul]⟩⟩)
    (fun ⟨u, k⟩ hx ↦ by
      simp only [Finset.mem_sigma, FreeMonoid.mem_wordsWithExponent, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.getElem_fin] at hx
      refine Finset.mem_sigma.mpr ⟨FreeMonoid.mem_wordsWithExponent.mpr ?_,
        Finset.mem_mulAntidiagonal.mpr rfl⟩
      have hdrop := List.drop_eq_getElem_cons k.2; rw [hx.2] at hdrop
      have h1 : (u.toList : Multiset ι) = (u.toList.take k.1 : Multiset ι) +
          ({i} : Multiset ι) + (u.toList.drop (k.1 + 1) : Multiset ι) := by
        conv_lhs => rw [← List.take_append_drop k.1 u.toList, hdrop]
        rw [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]
      have h2 : (u.toList : Multiset ι) = Finsupp.toMultiset e + ({i} : Multiset ι) := by
        rw [hx.1, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul]
      have h3 : (u.toList.drop (k.1 + 1) : Multiset ι) + (u.toList.take k.1 : Multiset ι) +
          ({i} : Multiset ι) = Finsupp.toMultiset e + ({i} : Multiset ι) := by rw [← h2, h1]; abel
      simpa [← Multiset.coe_add] using add_right_cancel h3)
    (fun ⟨w, p⟩ hy ↦ by
      simp only [Finset.mem_sigma, FreeMonoid.mem_wordsWithExponent,
        Finset.mem_mulAntidiagonal] at hy
      refine Finset.mem_sigma.mpr ⟨FreeMonoid.mem_wordsWithExponent.mpr ?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]⟩⟩
      have hw : (p.1.toList : Multiset ι) + (p.2.toList : Multiset ι) = Finsupp.toMultiset e := by
        rw [Multiset.coe_add, ← FreeMonoid.toList_mul, hy.2, hy.1]
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, ← Multiset.coe_add,
        ← Multiset.coe_add, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, ← hw,
        show ([i] : Multiset ι) = {i} from rfl]; abel)
    (fun ⟨u, k⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.getElem_fin] at hx
      have hu := freeMonoid_take_i_drop hx.2
      exact Sigma.ext hu ((Fin.heq_ext_iff (by dsimp only; rw [hu])).mpr (by
        dsimp only; simp [k.2.le])))
    (fun ⟨w, p⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hy
      have hw : FreeMonoid.ofList ((p.2 * FreeMonoid.of i * p.1).toList.drop
          (p.2.toList.length + 1) ++ (p.2 * FreeMonoid.of i * p.1).toList.take
          p.2.toList.length) = w := FreeMonoid.ext (by
        simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc, ← hy.2])
      exact Sigma.ext hw (heq_of_eq (Prod.ext
        (FreeMonoid.ext (by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]))
        (FreeMonoid.ext (by
          simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc])))))
    (fun ⟨u, k⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.getElem_fin] at hx
      exact congrArg (coeff · f) (freeMonoid_take_i_drop hx.2).symm)

end SemiringAbelian

theorem toMvPowerSeries_mem_span_range_X_pow [Finite ι] [CommRing R] {n : ℕ}
    {f : WordSeries ι R} (hf : f ∈ filtration n) :
    toMvPowerSeries f ∈ Ideal.span (Set.range (MvPowerSeries.X : ι → MvPowerSeries ι R)) ^ n := by
  cases nonempty_fintype ι
  rw [eq_sum_wordsOfLength_mul_tail hf, map_sum]
  refine Ideal.sum_mem _ fun u hu ↦ ?_; rw [map_mul]; refine Ideal.mul_mem_right _ _ ?_
  have hprod : ∀ l : List ι, toMvPowerSeries (monomial (FreeMonoid.ofList l) (1 : R)) ∈
      Ideal.span (Set.range (MvPowerSeries.X : ι → MvPowerSeries ι R)) ^ l.length := by
    intro l; induction l with
    | nil => simp [← one_eq_monomial_one]
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, ← one_mul (1 : R), ← monomial_mul_monomial, ← X_eq_monomial,
        map_mul, toMvPowerSeries_X, List.length_cons, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨a, rfl⟩) ih
  simpa [mem_wordsOfLength.mp hu] using hprod u.toList

end WordsAndHom
end AbelianisationMap

section CommutatorKernel

variable {ι R : Type*}

private lemma monomial_sub_monomial_mem_commutatorIdeal_of_perm [Ring R]
    {l₁ l₂ : List ι} (h : List.Perm l₁ l₂) (r : R) :
    monomial (FreeMonoid.ofList l₁) r - monomial (FreeMonoid.ofList l₂) r ∈
      TwoSidedIdeal.commutatorIdeal (WordSeries ι R) := by
  induction h with
  | nil =>
    rw [sub_self]
    exact (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)).zero_mem
  | cons x _ ih =>
    rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons]
    have h1 : ∀ l : List ι, monomial (FreeMonoid.of x * FreeMonoid.ofList l) r =
        X x * monomial (FreeMonoid.ofList l) r := fun l ↦ by
      rw [X_eq_monomial, monomial_mul_monomial, one_mul]
    rw [h1, h1, ← mul_sub]
    exact (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)).mul_mem_left _ _ ih
  | swap y x l =>
    have hmul : monomial (FreeMonoid.ofList (x :: y :: l)) r -
          monomial (FreeMonoid.ofList (y :: x :: l)) r =
        (X x * X y - X y * X x) * monomial (FreeMonoid.ofList l) r := by
      simp only [FreeMonoid.ofList_cons, X_eq_monomial, sub_mul, monomial_mul_monomial,
        one_mul, mul_assoc]
    rw [hmul]
    exact (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)).mul_mem_right _ _
      (TwoSidedIdeal.mul_sub_mul_mem_commutatorIdeal (X x) (X y))
  | trans _ _ ih₁ ih₂ =>
    have hadd := (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)).add_mem ih₁ ih₂
    simpa only [sub_add_sub_cancel] using hadd

/-- Differences of monomials whose words are permutations lie in `commutatorIdeal`. -/
theorem monomial_sub_monomial_mem_commutatorIdeal [Ring R] {u v : FreeMonoid ι}
    (h : (u.toList : Multiset ι) = (v.toList : Multiset ι)) (r : R) :
    monomial u r - monomial v r ∈ TwoSidedIdeal.commutatorIdeal (WordSeries ι R) := by
  simpa using monomial_sub_monomial_mem_commutatorIdeal_of_perm (Multiset.coe_eq_coe.mp h) r

/-- Any element in the filtration closure of `commutatorIdeal` maps to zero under
`toMvPowerSeries`. -/
theorem toMvPowerSeries_eq_zero_of_mem_filtrationClosure [DecidableEq ι] [CommRing R]
    {f : WordSeries ι R}
    (hf : f ∈ filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R))) :
    toMvPowerSeries f = 0 := by
  refine MvPowerSeries.ext fun e ↦ ?_
  rw [MvPowerSeries.coeff_zero]
  let n : ℕ := e.degree + 1
  obtain ⟨g, hg, hfg⟩ :=
    (mem_filtrationClosure_iff (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) f).mp hf n
  have hker : TwoSidedIdeal.commutatorIdeal (WordSeries ι R) ≤
      TwoSidedIdeal.ker (toMvPowerSeries (ι := ι) (R := R)).toRingHom :=
    TwoSidedIdeal.commutatorIdeal_le_ker _
  have hg0 : toMvPowerSeries g = 0 := by
    simpa [TwoSidedIdeal.mem_ker] using hker hg
  have hord : (n : ℕ∞) ≤ (toMvPowerSeries (f - g)).order := le_order_toMvPowerSeries hfg
  have he : MvPowerSeries.coeff e (toMvPowerSeries (f - g)) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _))
      hord)
  simpa [map_sub, hg0] using he

open FreeMonoid (wordsWithExponent mem_wordsWithExponent) in
/-- Over a finite alphabet, `toMvPowerSeries f = 0` iff `f` lies in the filtration closure of
`TwoSidedIdeal.commutatorIdeal`. -/
theorem toMvPowerSeries_eq_zero_iff_mem_filtrationClosure_commutatorIdeal
    [Finite ι] [DecidableEq ι] [CommRing R] (f : WordSeries ι R) :
    toMvPowerSeries f = 0 ↔
      f ∈ filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) := by
  refine ⟨fun hf ↦ ?_, toMvPowerSeries_eq_zero_of_mem_filtrationClosure⟩
  cases nonempty_fintype ι
  rw [mem_filtrationClosure_iff]
  intro n
  let eOf (u : FreeMonoid ι) : ι →₀ ℕ := Multiset.toFinsupp (u.toList : Multiset ι)
  let hrep (e : ι →₀ ℕ) : ∃ l : List ι, (l : Multiset ι) = Finsupp.toMultiset e :=
    Quotient.exists_rep _
  let canon (e : ι →₀ ℕ) : FreeMonoid ι := FreeMonoid.ofList (Classical.choose (hrep e))
  have hcanon (e : ι →₀ ℕ) : canon e ∈ wordsWithExponent e :=
    mem_wordsWithExponent.mpr (by simpa [canon] using Classical.choose_spec (hrep e))
  let g : WordSeries ι R := ∑ u ∈ wordsOfLengthLt n, coeff u f • monomial u (1 : R)
  refine ⟨g, ?_, sub_truncSum_mem_filtration n f⟩
  let g0 : WordSeries ι R :=
    ∑ u ∈ wordsOfLengthLt n, coeff u f • monomial (canon (eOf u)) (1 : R)
  have hdiff : g - g0 ∈ TwoSidedIdeal.commutatorIdeal (WordSeries ι R) := by
    dsimp only [g, g0]
    rw [← Finset.sum_sub_distrib, ← TwoSidedIdeal.mem_asIdeal]
    refine Ideal.sum_mem _ fun u _ ↦ ?_
    rw [TwoSidedIdeal.mem_asIdeal, ← smul_sub, Algebra.smul_def, algebraMap_eq_C]
    refine (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)).mul_mem_left _ _ ?_
    refine monomial_sub_monomial_mem_commutatorIdeal ?_ (1 : R)
    rw [mem_wordsWithExponent.mp (hcanon (eOf u))]
    simp [eOf]
  have hg0 : g0 = 0 := by
    dsimp only [g0]
    have hsub : ∀ u ∈ wordsOfLengthLt n, eOf u ∈ (wordsOfLengthLt n).image eOf :=
      fun u hu ↦ Finset.mem_image_of_mem eOf hu
    have hfib := Finset.sum_fiberwise_of_maps_to (s := wordsOfLengthLt n)
      (t := (wordsOfLengthLt n).image eOf)
      (f := fun u ↦ coeff u f • monomial (canon (eOf u)) (1 : R))
      hsub
    rw [← hfib]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp he
    have hlen_eq : ∀ w ∈ wordsWithExponent (eOf u0), w.toList.length = u0.toList.length := by
      intro w hw
      have hm := mem_wordsWithExponent.mp hw
      have hcard := congrArg Multiset.card hm
      simpa [eOf] using hcard
    have hfil : (wordsOfLengthLt n).filter (fun u ↦ eOf u = eOf u0) =
        wordsWithExponent (eOf u0) := by
      ext w
      simp only [Finset.mem_filter, mem_wordsOfLengthLt, mem_wordsWithExponent]
      refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · simpa [eOf] using congrArg Finsupp.toMultiset hw
      · refine ⟨?_, ?_⟩
        · have hlen := hlen_eq w (mem_wordsWithExponent.mpr hw)
          rw [hlen]
          exact mem_wordsOfLengthLt.mp hu0
        · simp [eOf, hw]
    rw [hfil]
    have hsum :
        (∑ x ∈ wordsWithExponent (eOf u0), coeff x f • monomial (canon (eOf x)) (1 : R)) =
          (∑ x ∈ wordsWithExponent (eOf u0), coeff x f) • monomial (canon (eOf u0)) (1 : R) := by
      calc
        ∑ x ∈ wordsWithExponent (eOf u0), coeff x f • monomial (canon (eOf x)) (1 : R)
          = ∑ x ∈ wordsWithExponent (eOf u0),
              coeff x f • monomial (canon (eOf u0)) (1 : R) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hx' : eOf x = eOf u0 := by
                simpa [eOf] using congrArg Multiset.toFinsupp (mem_wordsWithExponent.mp hx)
              rw [hx']
        _ = (∑ x ∈ wordsWithExponent (eOf u0), coeff x f) • monomial (canon (eOf u0)) (1 : R) :=
              Finset.sum_smul.symm
    rw [hsum, ← coeff_toMvPowerSeries, hf, MvPowerSeries.coeff_zero, zero_smul]
  rwa [hg0, sub_zero] at hdiff

/-- Exact kernel of `toMvPowerSeries` over a finite alphabet and commutative ring:
`TwoSidedIdeal.ker toMvPowerSeries.toRingHom = filtrationClosure (commutatorIdeal _)`. -/
theorem ker_toMvPowerSeries_eq_filtrationClosure_commutatorIdeal
    [Finite ι] [DecidableEq ι] [CommRing R] :
    TwoSidedIdeal.ker (toMvPowerSeries (ι := ι) (R := R)).toRingHom =
      filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) := by
  ext f
  simpa [TwoSidedIdeal.mem_ker] using
    toMvPowerSeries_eq_zero_iff_mem_filtrationClosure_commutatorIdeal f

/-- Canonical `R`-algebra isomorphism from the closed abelianisation
`WordSeries ι R ⧸ (filtrationClosure (TwoSidedIdeal.commutatorIdeal _)).asIdeal` to
`MvPowerSeries ι R`. -/
def closedAbelianizationEquivMvPowerSeries [Finite ι] [DecidableEq ι] [CommRing R] :
    (WordSeries ι R ⧸
      (filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R))).asIdeal) ≃ₐ[R]
      MvPowerSeries ι R :=
  (Ideal.quotientEquivAlgOfEq R (by
    ext x
    rw [TwoSidedIdeal.mem_asIdeal, ← ker_toMvPowerSeries_eq_filtrationClosure_commutatorIdeal,
      TwoSidedIdeal.mem_ker, RingHom.mem_ker]
    rfl)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (toMvPowerSeries (ι := ι) (R := R)))
      toMvPowerSeries_surjective)

@[simp]
theorem closedAbelianizationEquivMvPowerSeries_mk [Finite ι] [DecidableEq ι] [CommRing R]
    (f : WordSeries ι R) :
    closedAbelianizationEquivMvPowerSeries
      (Ideal.Quotient.mk
        (filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R))).asIdeal f) =
      toMvPowerSeries f := by
  simp [closedAbelianizationEquivMvPowerSeries, Ideal.quotientEquivAlgOfEq_mk]

@[simp]
theorem closedAbelianizationEquivMvPowerSeries_symm_toMvPowerSeries
    [Finite ι] [DecidableEq ι] [CommRing R] (f : WordSeries ι R) :
    closedAbelianizationEquivMvPowerSeries.symm (toMvPowerSeries f) =
      Ideal.Quotient.mk
        (filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R))).asIdeal f := by
  exact closedAbelianizationEquivMvPowerSeries.symm_apply_eq.mpr
    (closedAbelianizationEquivMvPowerSeries_mk f).symm

theorem closedAbelianizationEquivMvPowerSeries_def [Finite ι] [DecidableEq ι] [CommRing R] :
    (closedAbelianizationEquivMvPowerSeries :
      (WordSeries ι R ⧸
        (filtrationClosure (TwoSidedIdeal.commutatorIdeal (WordSeries ι R))).asIdeal) ≃ₐ[R]
        MvPowerSeries ι R) =
      (Ideal.quotientEquivAlgOfEq R (by
        ext x
        rw [TwoSidedIdeal.mem_asIdeal, ← ker_toMvPowerSeries_eq_filtrationClosure_commutatorIdeal,
          TwoSidedIdeal.mem_ker, RingHom.mem_ker]
        rfl)).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := (toMvPowerSeries (ι := ι) (R := R)))
          toMvPowerSeries_surjective) := by
  rfl

end CommutatorKernel

section MilnorBridge

variable {ι R : Type*}

/-- Over a commutative Noetherian ring and finite alphabet, every ideal of `MvPowerSeries ι R`
is separated (closed) in the `(X_i)`-adic topology. -/
theorem mvPowerSeries_iInf_sup_span_X_pow_eq [Finite ι] [CommRing R] [IsNoetherianRing R]
    (J : Ideal (MvPowerSeries ι R)) :
    (⨅ n : ℕ, J ⊔ Ideal.span (Set.range (MvPowerSeries.X : ι → MvPowerSeries ι R)) ^ n) = J := by
  let S := MvPowerSeries ι R
  let I : Ideal S := Ideal.span (Set.range (MvPowerSeries.X : ι → S))
  have hI : I ≤ Ring.jacobson S := Ideal.span_le.mpr fun x ⟨i, hi⟩ ↦
    hi ▸ MvPowerSeries.X_mem_jacobson (σ := ι) (R := R) i
  have hbot : (⨅ n : ℕ, (I ^ n • ⊤ : Submodule S (S ⧸ J))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I hI
  refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun _ ↦ le_sup_left)
  have hmem : Ideal.Quotient.mk J x ∈ ⨅ n : ℕ, (I ^ n • ⊤ : Submodule S (S ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    have hxn : x ∈ J ⊔ I ^ n := (Submodule.mem_iInf _).mp hx n
    obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hxn
    have hq : Ideal.Quotient.mk J (j + y) = y • (1 : S ⧸ J) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]
    rw [hq]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

/-- Over a commutative Noetherian ring and finite alphabet, if `toMvPowerSeries` sends a two-sided
ideal `I` of `WordSeries ι R` into `J : Ideal (MvPowerSeries ι R)`, then it also sends
`filtrationClosure I` into `J`. -/
theorem toMvPowerSeries_filtrationClosure_le [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] {I : TwoSidedIdeal (WordSeries ι R)} {J : Ideal (MvPowerSeries ι R)}
    (hIJ : ∀ x ∈ I, toMvPowerSeries x ∈ J) :
    ∀ x ∈ filtrationClosure I, toMvPowerSeries x ∈ J := by
  intro x hx
  rw [← mvPowerSeries_iInf_sup_span_X_pow_eq J, Submodule.mem_iInf]
  intro n
  obtain ⟨g, hg, hxg⟩ := (mem_filtrationClosure_iff I x).mp hx n
  have hsub : toMvPowerSeries x = toMvPowerSeries g + toMvPowerSeries (x - g) := by
    rw [map_sub, add_sub_cancel]
  rw [hsub]
  exact Submodule.add_mem _ (Ideal.mem_sup_left (hIJ g hg))
    (Ideal.mem_sup_right (toMvPowerSeries_mem_span_range_X_pow hxg))

/-- Over a commutative Noetherian ring and finite alphabet, `toMvPowerSeries` maps `jacobiIdeal f`
into `MvPowerSeries.jacobianIdeal (toMvPowerSeries f)`. -/
theorem toMvPowerSeries_jacobiIdeal_le [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] (f : WordSeries ι R) :
    ∀ x ∈ jacobiIdeal f, toMvPowerSeries x ∈ MvPowerSeries.jacobianIdeal (toMvPowerSeries f) := by
  have hspan : TwoSidedIdeal.span (Set.range fun i : ι ↦ cyclicDeriv i f) ≤
      TwoSidedIdeal.ker
        ((MvPowerSeries.mkMilnor (toMvPowerSeries f)).comp toMvPowerSeries).toRingHom := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change MvPowerSeries.mkMilnor (toMvPowerSeries f) (toMvPowerSeries (cyclicDeriv i f)) = 0
    rw [← pderiv_toMvPowerSeries_eq, RingTheory.mkMilnor_eq_zero_iff]
    exact RingTheory.derivation_mem_jacobianIdeal _ _ i
  intro x hx
  rw [jacobiIdeal_def, closedTwoSidedIdeal_def] at hx
  refine toMvPowerSeries_filtrationClosure_le
    (I := TwoSidedIdeal.span (Set.range fun i : ι ↦ cyclicDeriv i f))
    (J := MvPowerSeries.jacobianIdeal (toMvPowerSeries f)) (fun y hy ↦ ?_) x hx
  have hy' := (TwoSidedIdeal.mem_ker _).mp (hspan hy)
  change MvPowerSeries.mkMilnor (toMvPowerSeries f) (toMvPowerSeries y) = 0 at hy'
  exact RingTheory.mkMilnor_eq_zero_iff.mp hy'

/-- Exact kernel characterisation of `toMvPowerSeries` modulo `MvPowerSeries.jacobianIdeal`:
`toMvPowerSeries a ∈ jacobianIdeal (toMvPowerSeries f)` iff
`a ∈ filtrationClosure (jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R))`. -/
theorem toMvPowerSeries_mem_jacobianIdeal_iff [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] (f a : WordSeries ι R) :
    toMvPowerSeries a ∈ MvPowerSeries.jacobianIdeal (toMvPowerSeries f) ↔
      a ∈ filtrationClosure (jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have ha' : toMvPowerSeries a ∈
        Ideal.span (Set.range fun i : ι ↦ MvPowerSeries.pderiv i (toMvPowerSeries f)) := by
      rw [← RingTheory.jacobianIdeal_def]
      exact ha
    have hrange : (Set.range fun i : ι ↦ MvPowerSeries.pderiv i (toMvPowerSeries f)) =
        toMvPowerSeries '' (Set.range fun i : ι ↦ cyclicDeriv i f) := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨cyclicDeriv i f, ⟨i, rfl⟩, (pderiv_toMvPowerSeries_eq i f).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, pderiv_toMvPowerSeries_eq i f⟩
    rw [hrange] at ha'
    have himg : ∃ b ∈ TwoSidedIdeal.span (Set.range fun i : ι ↦ cyclicDeriv i f),
        toMvPowerSeries b = toMvPowerSeries a := by
      change toMvPowerSeries a ∈
        Submodule.span (MvPowerSeries ι R)
          (toMvPowerSeries '' (Set.range fun i : ι ↦ cyclicDeriv i f)) at ha'
      refine Submodule.span_induction
        (p := fun y _ ↦ ∃ b ∈ TwoSidedIdeal.span (Set.range fun i : ι ↦ cyclicDeriv i f),
          toMvPowerSeries b = y) ?_ ?_ ?_ ?_ ha'
      · rintro y ⟨b, ⟨i, rfl⟩, rfl⟩
        exact ⟨cyclicDeriv i f, TwoSidedIdeal.subset_span ⟨i, rfl⟩, rfl⟩
      · exact ⟨0, (TwoSidedIdeal.span _).zero_mem, map_zero _⟩
      · rintro x y _ _ ⟨bx, hbx, rfl⟩ ⟨by', hby, rfl⟩
        exact ⟨bx + by', (TwoSidedIdeal.span _).add_mem hbx hby, map_add _ _ _⟩
      · rintro c x _ ⟨bx, hbx, rfl⟩
        obtain ⟨c', rfl⟩ := toMvPowerSeries_surjective (ι := ι) (R := R) c
        exact ⟨c' * bx, (TwoSidedIdeal.span _).mul_mem_left _ _ hbx, map_mul _ _ _⟩
    obtain ⟨b, hb1, hb2⟩ := himg
    have hbJ : b ∈ jacobiIdeal f := by
      rw [jacobiIdeal_def, closedTwoSidedIdeal_def]
      exact le_filtrationClosure _ hb1
    have hsub0 : toMvPowerSeries (a - b) = 0 := by
      rw [map_sub, hb2, sub_self]
    have hsubC := (toMvPowerSeries_eq_zero_iff_mem_filtrationClosure_commutatorIdeal (a - b)).mp
      hsub0
    rw [mem_filtrationClosure_iff] at hsubC ⊢
    intro n
    obtain ⟨c, hc, hrest⟩ := hsubC n
    refine ⟨b + c, TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left hbJ)
      (TwoSidedIdeal.mem_sup_right hc), ?_⟩
    simpa [sub_add_eq_sub_sub] using hrest
  · refine toMvPowerSeries_filtrationClosure_le (I := jacobiIdeal f ⊔
      TwoSidedIdeal.commutatorIdeal (WordSeries ι R))
      (J := MvPowerSeries.jacobianIdeal (toMvPowerSeries f)) (fun x hx ↦ ?_) a ha
    rw [TwoSidedIdeal.mem_sup] at hx
    obtain ⟨j, hj, c, hc, rfl⟩ := hx
    have hc0 : toMvPowerSeries c = 0 :=
      toMvPowerSeries_eq_zero_of_mem_filtrationClosure (le_filtrationClosure _ hc)
    rw [map_add, hc0, add_zero]
    exact toMvPowerSeries_jacobiIdeal_le f j hj

/-- Canonical surjective `R`-algebra homomorphism `JacobiAlgebra f →ₐ[R] MilnorAlgebra (ab f)`. -/
def jacobiToMvMilnor [Finite ι] [DecidableEq ι] [CommRing R] [IsNoetherianRing R]
    (f : WordSeries ι R) :
    JacobiAlgebra f →ₐ[R] MvPowerSeries.MilnorAlgebra (toMvPowerSeries f) :=
  jacobiLift f ((MvPowerSeries.mkMilnor (toMvPowerSeries f)).comp toMvPowerSeries) fun a ha ↦ by
    rw [TwoSidedIdeal.mem_ker]
    change MvPowerSeries.mkMilnor (toMvPowerSeries f) (toMvPowerSeries a) = 0
    rw [RingTheory.mkMilnor_eq_zero_iff]
    exact toMvPowerSeries_jacobiIdeal_le f a ha

@[simp]
theorem jacobiToMvMilnor_jacobiMk [Finite ι] [DecidableEq ι] [CommRing R] [IsNoetherianRing R]
    (f a : WordSeries ι R) :
    jacobiToMvMilnor f (jacobiMk f a) =
      MvPowerSeries.mkMilnor (toMvPowerSeries f) (toMvPowerSeries a) :=
  jacobiLift_jacobiMk _ _ _ _

theorem jacobiToMvMilnor_surjective [Finite ι] [DecidableEq ι] [CommRing R] [IsNoetherianRing R]
    (f : WordSeries ι R) :
    Function.Surjective (jacobiToMvMilnor (ι := ι) (R := R) f) := by
  intro y
  obtain ⟨φ, rfl⟩ := RingTheory.mkMilnor_surjective _ _ y
  obtain ⟨a, rfl⟩ := toMvPowerSeries_surjective (ι := ι) (R := R) φ
  exact ⟨jacobiMk f a, jacobiToMvMilnor_jacobiMk f a⟩

/-- Canonical surjective `R`-algebra homomorphism from `Algebra.Abelianization (JacobiAlgebra f)`
to `MvPowerSeries.MilnorAlgebra (toMvPowerSeries f)`. -/
def abelianizationJacobiToMvMilnor [Finite ι] [DecidableEq ι] [CommRing R] [IsNoetherianRing R]
    (f : WordSeries ι R) :
    Algebra.Group.Abelianization (JacobiAlgebra f) →ₐ[R]
      MvPowerSeries.MilnorAlgebra (toMvPowerSeries f) :=
  Algebra.abelianizationLift (jacobiToMvMilnor f)

@[simp]
theorem abelianizationJacobiToMvMilnor_toAbelianization [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] (f : WordSeries ι R) (x : JacobiAlgebra f) :
    abelianizationJacobiToMvMilnor f (Algebra.toAbelianization R x) = jacobiToMvMilnor f x :=
  Algebra.abelianizationLift_toAbelianization _ _

theorem abelianizationJacobiToMvMilnor_surjective [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] (f : WordSeries ι R) :
    Function.Surjective (abelianizationJacobiToMvMilnor (ι := ι) (R := R) f) := by
  intro y
  obtain ⟨x, rfl⟩ := jacobiToMvMilnor_surjective f y
  exact ⟨Algebra.toAbelianization R x, abelianizationJacobiToMvMilnor_toAbelianization f x⟩

/-- Vanishing criterion for `abelianizationJacobiToMvMilnor`. -/
theorem abelianizationJacobiToMvMilnor_eq_zero_iff [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] (f a : WordSeries ι R) :
    abelianizationJacobiToMvMilnor f (Algebra.toAbelianization R (jacobiMk f a)) = 0 ↔
      a ∈ filtrationClosure (jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) := by
  rw [abelianizationJacobiToMvMilnor_toAbelianization, jacobiToMvMilnor_jacobiMk,
    RingTheory.mkMilnor_eq_zero_iff, toMvPowerSeries_mem_jacobianIdeal_iff]

/-- When some filtration ideal `filtrationTwoSided N` lies inside
`jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal _` (in particular whenever `JacobiAlgebra f` is
nilpotent/finite-dimensional), `abelianizationJacobiToMvMilnor` is an `R`-algebra isomorphism
`Algebra.Abelianization (JacobiAlgebra f) ≃ₐ[R] MvPowerSeries.MilnorAlgebra (toMvPowerSeries f)`. -/
def abelianizationJacobiEquivMvMilnorOfFiltrationLe [Finite ι] [DecidableEq ι] [CommRing R]
    [IsNoetherianRing R] {f : WordSeries ι R} {N : ℕ}
    (hN : filtrationTwoSided N ≤
      jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) :
    Algebra.Group.Abelianization (JacobiAlgebra f) ≃ₐ[R]
      MvPowerSeries.MilnorAlgebra (toMvPowerSeries f) :=
  AlgEquiv.ofBijective (abelianizationJacobiToMvMilnor f)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun y hy ↦ by
      obtain ⟨x, rfl⟩ := Algebra.toAbelianization_surjective (R := R) y
      obtain ⟨a, rfl⟩ := jacobiMk_surjective f x
      have ha : a ∈ filtrationClosure
          (jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R)) :=
        (abelianizationJacobiToMvMilnor_eq_zero_iff f a).mp (by simpa using hy)
      obtain ⟨g, hg, hag⟩ := (mem_filtrationClosure_iff _ a).mp ha N
      have ha_mem : a ∈ jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R) := by
        have hsub : a - g ∈ jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R) :=
          hN ((mem_filtrationTwoSided _ _).mpr hag)
        simpa using TwoSidedIdeal.add_mem _ hsub hg
      obtain ⟨j, hj, c, hc, rfl⟩ := TwoSidedIdeal.mem_sup.mp ha_mem
      have hj0 : jacobiMk f j = 0 := (jacobiMk_eq_zero_iff f _).mpr hj
      have hc0 : Algebra.toAbelianization R (jacobiMk f c) = 0 := by
        have hc' := TwoSidedIdeal.commutatorIdeal_le_ker
          ((Algebra.toAbelianization R).comp (jacobiMk f)).toRingHom hc
        exact (TwoSidedIdeal.mem_ker
          ((Algebra.toAbelianization R).comp (jacobiMk f)).toRingHom).mp hc'
      simp only [Ideal.mem_bot, map_add, hj0, zero_add, hc0]),
      abelianizationJacobiToMvMilnor_surjective f⟩

@[simp]
theorem abelianizationJacobiEquivMvMilnorOfFiltrationLe_apply [Finite ι] [DecidableEq ι]
    [CommRing R] [IsNoetherianRing R] {f : WordSeries ι R} {N : ℕ}
    (hN : filtrationTwoSided N ≤
      jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R))
    (x : Algebra.Group.Abelianization (JacobiAlgebra f)) :
    abelianizationJacobiEquivMvMilnorOfFiltrationLe hN x =
      abelianizationJacobiToMvMilnor f x := by
  unfold abelianizationJacobiEquivMvMilnorOfFiltrationLe
  exact AlgEquiv.ofBijective_apply _ _ x

@[simp]
theorem abelianizationJacobiEquivMvMilnorOfFiltrationLe_symm_apply [Finite ι] [DecidableEq ι]
    [CommRing R] [IsNoetherianRing R] {f : WordSeries ι R} {N : ℕ}
    (hN : filtrationTwoSided N ≤
      jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries ι R))
    (a : WordSeries ι R) :
    (abelianizationJacobiEquivMvMilnorOfFiltrationLe hN).symm
        (MvPowerSeries.mkMilnor (toMvPowerSeries f) (toMvPowerSeries a)) =
      Algebra.toAbelianization R (jacobiMk f a) := by
  apply (abelianizationJacobiEquivMvMilnorOfFiltrationLe hN).injective
  simp [AlgEquiv.apply_symm_apply]

end MilnorBridge

section Witnesses

private lemma X_pow_two_mem_jacobiIdeal_cube_sum (i : Fin 2) :
    (X i : WordSeries (Fin 2) ℚ) ^ 2 ∈
      jacobiIdeal ((X 0 : WordSeries (Fin 2) ℚ) ^ 3 + X 1 ^ 3) := by
  have hc := cyclicDeriv_mem_jacobiIdeal ((X 0 : WordSeries (Fin 2) ℚ) ^ 3 + X 1 ^ 3) i
  rw [map_add] at hc
  fin_cases i
  · change (X 0 : WordSeries (Fin 2) ℚ) ^ 2 ∈ jacobiIdeal (X 0 ^ 3 + X 1 ^ 3)
    change cyclicDeriv 0 (X 0 ^ 3 : WordSeries (Fin 2) ℚ) +
      cyclicDeriv 0 (X 1 ^ 3 : WordSeries (Fin 2) ℚ) ∈ jacobiIdeal (X 0 ^ 3 + X 1 ^ 3) at hc
    rw [cyclicDeriv_X_pow, cyclicDeriv_X_pow_of_ne (by decide)] at hc
    simp only [add_zero] at hc
    have hmul := (jacobiIdeal _).mul_mem_left (C ((3 : ℚ)⁻¹)) _ hc
    simpa [← algebraMap_eq_C, ← Algebra.smul_def, smul_smul] using hmul
  · change (X 1 : WordSeries (Fin 2) ℚ) ^ 2 ∈ jacobiIdeal (X 0 ^ 3 + X 1 ^ 3)
    change cyclicDeriv 1 (X 0 ^ 3 : WordSeries (Fin 2) ℚ) +
      cyclicDeriv 1 (X 1 ^ 3 : WordSeries (Fin 2) ℚ) ∈ jacobiIdeal (X 0 ^ 3 + X 1 ^ 3) at hc
    rw [cyclicDeriv_X_pow_of_ne (by decide), cyclicDeriv_X_pow, zero_add] at hc
    have hmul := (jacobiIdeal _).mul_mem_left (C ((3 : ℚ)⁻¹)) _ hc
    simpa [← algebraMap_eq_C, ← Algebra.smul_def, smul_smul] using hmul

/-- Concrete `Fin 2` rational witnesses for the closed commutator kernel and Milnor bridge on
`f = X 0 ^ 3 + X 1 ^ 3`:
1. `X 0 * X 1 - X 1 * X 0 ≠ 0` lies in `TwoSidedIdeal.ker toMvPowerSeries.toRingHom`.
2. `JacobiAlgebra f` is noncommutative (`jacobiMk f (X 0 * X 1) ≠ jacobiMk f (X 1 * X 0)`), so
   `jacobiToMvMilnor f` has nontrivial kernel.
3. Nevertheless `filtrationTwoSided 3 ≤ jacobiIdeal f ⊔ commutatorIdeal _`, so
   `Algebra.Abelianization (JacobiAlgebra f) ≃ₐ[ℚ] MilnorAlgebra (toMvPowerSeries f)` holds. -/
theorem exists_abelianMilnor_witnesses :
    let f : WordSeries (Fin 2) ℚ := X 0 ^ 3 + X 1 ^ 3
    ((X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) ≠ 0 ∧
      (X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) ∈
        TwoSidedIdeal.ker (toMvPowerSeries (ι := Fin 2) (R := ℚ)).toRingHom) ∧
    (jacobiMk f (X 0 * X 1) ≠ jacobiMk f (X 1 * X 0) ∧
      jacobiToMvMilnor f (jacobiMk f (X 0 * X 1 - X 1 * X 0)) = 0) ∧
    Nonempty (Algebra.Group.Abelianization (JacobiAlgebra f) ≃ₐ[ℚ]
      MvPowerSeries.MilnorAlgebra (toMvPowerSeries f)) := by
  intro f
  have hc01 : coeff (FreeMonoid.of 0 * FreeMonoid.of 1)
      ((X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ)) = 1 := by
    rw [sub_eq_add_neg, coeff_add, coeff_neg, X_eq_monomial, X_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_monomial, coeff_monomial,
      ite_eq_left rfl, ite_eq_right (fun h ↦ by simp [FreeMonoid.ext_iff] at h),
      neg_zero, add_zero]
  have hne0 : (X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) ≠ 0 := fun h ↦ by
    have := congrArg (coeff (FreeMonoid.of 0 * FreeMonoid.of 1)) h
    rw [hc01, coeff_zero] at this
    exact one_ne_zero this
  have hker0 : (X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) ∈
      TwoSidedIdeal.ker (toMvPowerSeries (ι := Fin 2) (R := ℚ)).toRingHom := by
    rw [TwoSidedIdeal.mem_ker]
    change toMvPowerSeries (X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) = 0
    rw [map_sub, map_mul, map_mul, mul_comm (toMvPowerSeries _), sub_self]
  let e01 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  let e12 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  let v : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ := ![e01, e12]
  have hv00 : e01 * e01 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01, Matrix.mul_apply, Fin.sum_univ_three]
  have hv11 : e12 * e12 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e12, Matrix.mul_apply, Fin.sum_univ_three]
  have hv10 : e12 * e01 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01, e12, Matrix.mul_apply, Fin.sum_univ_three]
  have hv010 : e01 * e12 * e01 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01, e12, Matrix.mul_apply, Fin.sum_univ_three]
  have hv011 : e01 * e12 * e12 = 0 := by
    rw [mul_assoc, hv11, mul_zero]
  have hvlen : ∀ u ∈ wordsOfLength (ι := Fin 2) 3, FreeMonoid.lift v u = 0 := by
    intro u hu
    rw [mem_wordsOfLength] at hu
    rcases List.length_eq_three.mp hu with ⟨a, b, c, hlist⟩
    have hu_eq : u = FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c :=
      FreeMonoid.ext (by simp [hlist, FreeMonoid.toList_mul, FreeMonoid.toList_of])
    rw [hu_eq, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      dsimp only [v] <;>
      simp [hv00, hv11, hv10, hv010, hv011]
  let φ : WordSeries (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
    evalTruncAlgHom 3 (by omega) v hvlen
  have hle_ker : jacobiIdeal f ≤ TwoSidedIdeal.ker φ.toRingHom := by
    have hspan_le : TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i f) ≤
        TwoSidedIdeal.ker φ.toRingHom := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      fin_cases i
      · change φ (cyclicDeriv 0 (X 0 ^ 3 + X 1 ^ 3)) = 0
        rw [map_add, cyclicDeriv_X_pow, cyclicDeriv_X_pow_of_ne (by decide), add_zero, map_smul,
          map_pow]
        have hX0 : φ (X 0) = e01 := evalTruncAlgHom_X 3 (by omega) v hvlen 0
        simp [hX0, pow_two, hv00]
      · change φ (cyclicDeriv 1 (X 0 ^ 3 + X 1 ^ 3)) = 0
        rw [map_add, cyclicDeriv_X_pow_of_ne (by decide), cyclicDeriv_X_pow, zero_add, map_smul,
          map_pow]
        have hX1 : φ (X 1) = e12 := evalTruncAlgHom_X 3 (by omega) v hvlen 1
        simp [hX1, pow_two, hv11]
    intro a ha
    rw [jacobiIdeal_def, closedTwoSidedIdeal_def] at ha
    obtain ⟨g, hg, hag⟩ := (mem_filtrationClosure_iff _ a).mp ha 3
    have hg0 : φ g = 0 := by simpa [TwoSidedIdeal.mem_ker] using hspan_le hg
    have hag0 : φ (a - g) = 0 := evalTruncAlgHom_eq_zero_of_mem_filtration 3 (by omega) v hvlen hag
    rw [TwoSidedIdeal.mem_ker]
    change φ a = 0
    rw [← sub_add_cancel a g, map_add, hag0, hg0, zero_add]
  have hneq_jac : jacobiMk f (X 0 * X 1) ≠ jacobiMk f (X 1 * X 0) := by
    intro heq
    have hmem : X 0 * X 1 - X 1 * X 0 ∈ jacobiIdeal f :=
      (jacobiMk_eq_zero_iff f _).mp (by rw [map_sub, sub_eq_zero]; exact heq)
    have hker : φ (X 0 * X 1 - X 1 * X 0) = 0 := by
      simpa [TwoSidedIdeal.mem_ker] using hle_ker hmem
    have hX0 : φ (X 0) = e01 := evalTruncAlgHom_X 3 (by omega) v hvlen 0
    have hX1 : φ (X 1) = e12 := evalTruncAlgHom_X 3 (by omega) v hvlen 1
    rw [map_sub, map_mul, map_mul, hX0, hX1, hv10, sub_zero] at hker
    have h02 := congrArg (fun M ↦ M 0 2) hker
    simp [e01, e12, Matrix.mul_apply, Fin.sum_univ_three] at h02
  have hmil0 : jacobiToMvMilnor f (jacobiMk f (X 0 * X 1 - X 1 * X 0)) = 0 := by
    rw [jacobiToMvMilnor_jacobiMk]
    have h0 : toMvPowerSeries (X 0 * X 1 - X 1 * X 0 : WordSeries (Fin 2) ℚ) = 0 := by
      rw [map_sub, map_mul, map_mul, mul_comm (toMvPowerSeries _), sub_self]
    rw [h0, map_zero]
  have hfilt : filtrationTwoSided 3 ≤
      jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) := by
    rw [filtrationTwoSided_le_iff_wordsOfLength]
    intro u hu
    rcases List.length_eq_three.mp (mem_wordsOfLength.mp hu) with ⟨a, b, c, hlist⟩
    have hu_eq : u = FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c :=
      FreeMonoid.ext (by simp [hlist, FreeMonoid.toList_mul, FreeMonoid.toList_of])
    have hmon : monomial u (1 : ℚ) = X a * X b * X c := by
      rw [hu_eq, X_eq_monomial, X_eq_monomial, X_eq_monomial, monomial_mul_monomial,
        monomial_mul_monomial, one_mul, one_mul]
    have hx0sq : (X 0 : WordSeries (Fin 2) ℚ) ^ 2 ∈
        jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) :=
      TwoSidedIdeal.mem_sup_left (X_pow_two_mem_jacobiIdeal_cube_sum 0)
    have hx1sq : (X 1 : WordSeries (Fin 2) ℚ) ^ 2 ∈
        jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) :=
      TwoSidedIdeal.mem_sup_left (X_pow_two_mem_jacobiIdeal_cube_sum 1)
    rw [hmon]
    fin_cases a <;> fin_cases b <;> fin_cases c
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 0) hx0sq
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 1) hx0sq
    · have hperm : monomial (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℚ) -
          monomial (FreeMonoid.of 0 * FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℚ) ∈
          jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) :=
        TwoSidedIdeal.mem_sup_right (monomial_sub_monomial_mem_commutatorIdeal (by decide) 1)
      have h001 : (X 0 : WordSeries (Fin 2) ℚ) * X 0 * X 1 ∈
          jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) := by
        simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 1) hx0sq
      have hsub := TwoSidedIdeal.add_mem _ hperm h001
      simpa [X_eq_monomial, monomial_mul_monomial] using hsub
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_left _ (X 0) _ hx1sq
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_left _ (X 1) _ hx0sq
    · have hperm : monomial (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℚ) -
          monomial (FreeMonoid.of 1 * FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℚ) ∈
          jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) :=
        TwoSidedIdeal.mem_sup_right (monomial_sub_monomial_mem_commutatorIdeal (by decide) 1)
      have h110 : (X 1 : WordSeries (Fin 2) ℚ) * X 1 * X 0 ∈
          jacobiIdeal f ⊔ TwoSidedIdeal.commutatorIdeal (WordSeries (Fin 2) ℚ) := by
        simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 0) hx1sq
      have hsub := TwoSidedIdeal.add_mem _ hperm h110
      simpa [X_eq_monomial, monomial_mul_monomial] using hsub
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 0) hx1sq
    · simpa [pow_two, mul_assoc] using TwoSidedIdeal.mul_mem_right _ _ (X 1) hx1sq
  exact ⟨⟨hne0, hker0⟩, ⟨hneq_jac, hmil0⟩,
    ⟨abelianizationJacobiEquivMvMilnorOfFiltrationLe hfilt⟩⟩

end Witnesses

end TauCeti.WordSeries
