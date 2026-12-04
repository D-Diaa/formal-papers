module

public import PaperLib.Algebra.Group.StronglyGradedMonoid.Kaluza
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Fiber Symmetrization and the Second Kaluza Criterion for Strongly Graded Monoids

This module develops the fiber-counting and symmetrization machinery associated with the canonical
graded quotient homomorphism `evalHom M : FreeMonoid (grade M 1) →* M`:

* The finite-fiber property `HasFiniteEvalFibers M` (automatic when `grade M 1` is finite under
  `HasTrivialLengthKernel M`, and also satisfied by `Multiplicative (ι →₀ ℕ)` for arbitrary `ι`).
* The fiber cardinality `fiberCard M α := Nat.card (evalHom M ⁻¹' {α})`, with positivity under
  `HasTrivialLengthKernel M` and `HasFiniteEvalFibers M`, `fiberCard M 1 = 1`, and the exact
  multinomial identification `fiberCard (Multiplicative (Fin d → ℕ)) α = Nat.multinomial ...`
  and factorial quotient formula `(∑ i, α i)! / ∏ i, (α i)!`.
* The fiber symmetrization operator `symmetrize f α := ∑' w : (evalHom M ⁻¹' {α}), f w.1`,
  which preserves local summability and is a multiplicative homomorphism for graded convolution
  (`symmetrize_gradedConv`).
* The renewal lift theorem (`symmetrize_renewalSolution_eq`): pulling back `c : M → ℝ` along
  `evalHom M` divided by `fiberCard M` lifts the `M`-renewal equation to `FreeMonoid (grade M 1)`,
  whose renewal solution symmetrizes back to `renewalSolution c`.
* The second Kaluza positivity criterion (`renewalSolution_nonneg_of_fiberCard_ineq` and its
  finite-grade-one specialization): nonnegativity of `renewalSolution c` from the four-point
  fiber-cardinality ratio inequality on `c`.

## Main declarations

- `PaperLib.StronglyGradedMonoid.HasFiniteEvalFibers`,
  `PaperLib.StronglyGradedMonoid.hasFiniteEvalFibers_iff`,
  `PaperLib.StronglyGradedMonoid.instHasFiniteEvalFibersOfFiniteGradeOne`,
  `PaperLib.StronglyGradedMonoid.instHasFiniteEvalFibersMultiplicativeFinsupp`: finite-fiber mixin
  and canonical instances.
- `PaperLib.StronglyGradedMonoid.fiberCard`, `PaperLib.StronglyGradedMonoid.fiberCard_def`,
  `PaperLib.StronglyGradedMonoid.fiberCard_one`, `PaperLib.StronglyGradedMonoid.fiberCard_pos`,
  `PaperLib.StronglyGradedMonoid.fiberCard_multiplicative_fin_eq_multinomial`,
  `PaperLib.StronglyGradedMonoid.fiberCard_multiplicative_fin_eq_factorial_div`: fiber
  cardinalities and multinomial formula.
- `PaperLib.StronglyGradedMonoid.symmetrize`, `PaperLib.StronglyGradedMonoid.symmetrize_def`,
  `PaperLib.StronglyGradedMonoid.symmetrize_apply`,
  `PaperLib.StronglyGradedMonoid.IsLocallySummable.symmetrize`,
  `PaperLib.StronglyGradedMonoid.symmetrize_deltaOne`,
  `PaperLib.StronglyGradedMonoid.symmetrize_add`,
  `PaperLib.StronglyGradedMonoid.symmetrize_gradedConv`: symmetrization operator and convolution
  homomorphism property.
- `PaperLib.StronglyGradedMonoid.fiberPullback`,
  `PaperLib.StronglyGradedMonoid.fiberPullback_def`,
  `PaperLib.StronglyGradedMonoid.fiberPullback_apply`,
  `PaperLib.StronglyGradedMonoid.isLocallySummable_fiberPullback`,
  `PaperLib.StronglyGradedMonoid.symmetrize_fiberPullback`,
  `PaperLib.StronglyGradedMonoid.symmetrize_renewalSolution_eq`,
  `PaperLib.StronglyGradedMonoid.isRenewalSolution_symmetrize_renewalSolution`: renewal lift via
  symmetrization.
- `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_of_fiberCard_ineq`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_of_fiberCard_ineq_of_finite_gradeOne`:
  second Kaluza positivity criterion for strongly graded monoids.

## References

* [T. Kaluza, *Über die Koeffizienten reziproker Potenzreihen*][kaluza_1928] (1928),
  Mathematische Zeitschrift, Springer, doi:10.1007/bf01181155.
* [W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. 1*][feller_1968]
  (1968), Wiley.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley_1999] (1999),
  Cambridge University Press, doi:10.1017/cbo9780511609589.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.StronglyGradedMonoid

/-! ### Finite Evaluation Fibers and Fiber Cardinality -/

section FiniteFibers

/-- A strongly graded monoid `M` has **finite evaluation fibers** if every fiber
`evalHom M ⁻¹' {α}` of the canonical homomorphism `FreeMonoid (grade M 1) →* M` is finite. -/
class HasFiniteEvalFibers (M : Type*) [Monoid M] [StronglyGradedMonoid M] : Prop where
  /-- Every fiber of `evalHom M` is finite. -/
  finite_fiber : ∀ α : M, (evalHom M ⁻¹' {α}).Finite

variable (M : Type*) [Monoid M] [StronglyGradedMonoid M]

/-- Characterization of `PaperLib.StronglyGradedMonoid.HasFiniteEvalFibers`. -/
@[grind =]
theorem hasFiniteEvalFibers_iff :
    HasFiniteEvalFibers M ↔ ∀ α : M, (evalHom M ⁻¹' {α}).Finite :=
  ⟨fun h ↦ h.finite_fiber, fun h ↦ ⟨h⟩⟩

/-- When `grade M 1` is finite, every fiber of `evalHom M` is finite (since it lies inside grade
`length α` of `FreeMonoid (grade M 1)`). -/
instance instHasFiniteEvalFibersOfFiniteGradeOne [Finite (grade M 1)] :
    HasFiniteEvalFibers M where
  finite_fiber α := by
    have hsub : evalHom M ⁻¹' {α} ⊆ grade (FreeMonoid (grade M 1)) (length α) := by
      intro w hw
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
      rw [mem_grade_iff, ← length_evalHom M w, hw]
    have : Finite (grade (FreeMonoid (grade M 1)) 1) := instFiniteGradeOneFreeMonoid
    exact (finite_grade_of_finite_gradeOne (length α)).subset hsub

/-- Every finitely supported multi-index monoid `Multiplicative (ι →₀ ℕ)` has finite evaluation
fibers (even when `ι` is infinite). -/
instance instHasFiniteEvalFibersMultiplicativeFinsupp {ι : Type*} :
    HasFiniteEvalFibers (Multiplicative (ι →₀ ℕ)) where
  finite_fiber α := by
    classical
    let s : Finset ι := (Multiplicative.toAdd α).support
    let embed : (Fin (length α) → s) → FreeMonoid (grade (Multiplicative (ι →₀ ℕ)) 1) :=
      fun f ↦ FreeMonoid.ofList (List.ofFn fun k ↦
        ⟨Multiplicative.ofAdd (Finsupp.single (f k).1 1), by
          rw [mem_grade_iff, length_multiplicative_finsupp]
          simp⟩)
    have hsub : evalHom (Multiplicative (ι →₀ ℕ)) ⁻¹' {α} ⊆ Set.range embed := by
      intro w hw
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
      have hlen : w.toList.length = length α := by
        rw [← length_freeMonoid, ← length_evalHom, hw]
      have hmem : ∀ x ∈ w.toList,
          ∃ i : ι, i ∈ s ∧ x.1 = Multiplicative.ofAdd (Finsupp.single i 1) := by
        intro x hx
        obtain ⟨i, hi⟩ := (length_multiplicative_finsupp_eq_one_iff x.1).mp x.2
        refine ⟨i, ?_, hi⟩
        have heval_list :
            evalHom (Multiplicative (ι →₀ ℕ)) w = (w.toList.map Subtype.val).prod := by
          have : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
          conv_lhs => rw [this]
          generalize w.toList = l
          induction l with
          | nil => simp
          | cons a l ih => rw [FreeMonoid.ofList_cons, map_mul, evalHom_of, ih, List.map_cons,
              List.prod_cons]
        have hpos : 0 < (Multiplicative.toAdd α) i := by
          rw [← hw, heval_list]
          have hmem_map : x.1 ∈ w.toList.map Subtype.val := List.mem_map_of_mem hx
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_map
          rw [hl, List.prod_append, List.prod_cons]
          change 0 < (Multiplicative.toAdd (l₁.prod * (x.1 * l₂.prod))) i
          have hadd : (Multiplicative.toAdd (l₁.prod * (x.1 * l₂.prod))) i =
              (Multiplicative.toAdd l₁.prod) i +
                ((Multiplicative.toAdd x.1) i + (Multiplicative.toAdd l₂.prod) i) := by rfl
          rw [hadd, hi]
          simp
        exact Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hpos)
      let f : Fin (length α) → s := fun k ↦
        let x := w.toList[k.1]'(by omega)
        let hx := hmem x (List.getElem_mem _)
        ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      refine ⟨f, ?_⟩
      apply FreeMonoid.ext
      simp only [embed]
      refine List.ext_getElem (by simp [hlen]) fun k h1 h2 ↦ ?_
      simp only [List.getElem_ofFn]
      apply Subtype.ext
      exact ((Classical.choose_spec (hmem (w.toList[k]'h2) (List.getElem_mem _))).2).symm
    exact (Set.finite_range embed).subset hsub

/-- The fiber cardinality `N(α) = |φ⁻¹({α})|` for `evalHom M : FreeMonoid (grade M 1) →* M`. -/
noncomputable def fiberCard (α : M) : ℕ :=
  Nat.card (evalHom M ⁻¹' {α})

/-- Definitional unfolding of `StronglyGradedMonoid.fiberCard`. -/
theorem fiberCard_def (α : M) : fiberCard M α = Nat.card (evalHom M ⁻¹' {α}) := by rfl

/-- The fiber over `1` under `evalHom M` is the singleton `{1}`. -/
@[simp]
theorem evalHom_preimage_one :
    evalHom M ⁻¹' {(1 : M)} = {1} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hlen : length w = 0 := by
      rw [← length_evalHom M w, hw, length_one]
    exact (length_eq_zero_iff w).mp hlen
  · rintro rfl
    exact map_one _

/-- The fiber cardinality over `1` is `fiberCard M 1 = 1`. -/
@[simp]
theorem fiberCard_one : fiberCard M 1 = 1 := by
  rw [fiberCard_def, evalHom_preimage_one]
  exact Nat.card_unique

/-- Under trivial length kernel and finite evaluation fibers, `0 < fiberCard M α` for all `α`. -/
theorem fiberCard_pos [HasTrivialLengthKernel M] [HasFiniteEvalFibers M] (α : M) :
    0 < fiberCard M α := by
  rw [fiberCard_def]
  have : Finite (evalHom M ⁻¹' {α}) := (HasFiniteEvalFibers.finite_fiber α).to_subtype
  obtain ⟨w, hw⟩ := evalHom_surjective M α
  have : Nonempty (evalHom M ⁻¹' {α}) := ⟨⟨w, hw⟩⟩
  exact Nat.card_pos

/-- Real-cast positivity of `fiberCard M α`. -/
theorem fiberCard_cast_pos [HasTrivialLengthKernel M] [HasFiniteEvalFibers M] (α : M) :
    (0 : ℝ) < (fiberCard M α : ℝ) :=
  Nat.cast_pos.mpr (fiberCard_pos M α)

end FiniteFibers

/-! ### Multinomial Formula for `Multiplicative (Fin d → ℕ)` -/

section MultinomialFiberCard

/-- Helper lemma: the number of lists over `Fin d` whose coordinate counts equal `α : Fin d → ℕ`
is `Nat.multinomial Finset.univ α`. -/
private theorem card_lists_with_counts {d : ℕ} (α : Fin d → ℕ) :
    Nat.card {l : List (Fin d) // ∀ i : Fin d, l.count i = α i} =
      Nat.multinomial Finset.univ α := by
  suffices h : ∀ n : ℕ, ∀ β : Fin d → ℕ, ∑ i : Fin d, β i = n →
      Nat.card {l : List (Fin d) // ∀ i : Fin d, l.count i = β i} =
        Nat.multinomial Finset.univ β by
    exact h (∑ i : Fin d, α i) α rfl
  intro n
  induction n with
  | zero =>
    intro β hβ
    have hβ0 : β = 0 := by
      ext i
      exact (Finset.sum_eq_zero_iff.mp hβ) i (Finset.mem_univ i)
    subst hβ0
    have huniq : Unique {l : List (Fin d) // ∀ i : Fin d, l.count i = 0} :=
      { default := ⟨[], by simp⟩
        uniq := fun ⟨l, hl⟩ ↦ by
          apply Subtype.ext
          cases l with
          | nil => rfl
          | cons a t =>
            have := hl a
            simp at this }
    rw [Nat.card_unique]
    simp [Nat.multinomial]
  | succ n ih =>
    intro β hβ
    -- Partition non-empty lists by their head element `i ∈ S = {i | 0 < β i}`
    let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 0 < β i)
    let predβ : Fin d → Fin d → ℕ := fun i ↦ Function.update β i (β i - 1)
    let T (γ : Fin d → ℕ) := {l : List (Fin d) // ∀ j : Fin d, l.count j = γ j}
    have hsum_pred : ∀ i ∈ S, ∑ j : Fin d, predβ i j = n := by
      intro i hi
      have hpos : 0 < β i := (Finset.mem_filter.mp hi).2
      have h1 : ∑ j : Fin d, predβ i j + 1 = ∑ j : Fin d, β j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ β (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, predβ i j =
            ∑ j ∈ Finset.univ.erase i, β j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ β
        rw [hrest]
        simp only [predβ, Function.update_self]
        omega
      omega
    -- Bijection between `T β` and `Σ i : S, T (predβ i.1)`
    let e : T β ≃ Σ i : S, T (predβ i.1) :=
      { toFun := fun ⟨l, hl⟩ ↦
          match hmatch : l with
          | [] => by
            exfalso
            have h0 : ∑ i : Fin d, β i = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simpa [hmatch] using (hl i).symm
            omega
          | a :: t =>
            have ha_pos : 0 < β a := by
              have := hl a
              rw [List.count_cons_self] at this
              omega
            ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_pos⟩⟩,
              ⟨t, fun j ↦ by
                have hj := hl j
                by_cases hja : j = a
                · subst hja
                  simp only [List.count_cons_self] at hj
                  simp only [predβ, Function.update_self]
                  omega
                · rw [List.count_cons_of_ne (Ne.symm hja)] at hj
                  simp only [predβ, Function.update_of_ne hja]
                  exact hj⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ ↦
          ⟨a :: t, fun j ↦ by
            have ha_pos : 0 < β a := (Finset.mem_filter.mp ha).2
            by_cases hja : j = a
            · subst hja
              have := ht j
              simp only [predβ, Function.update_self] at this
              rw [List.count_cons_self, this]
              omega
            · have := ht j
              simp only [predβ, Function.update_of_ne hja] at this
              rw [List.count_cons_of_ne (Ne.symm hja), this]⟩
        left_inv := fun ⟨l, hl⟩ ↦ by
          cases l with
          | nil =>
            exfalso
            have h0 : ∑ i : Fin d, β i = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simpa using (hl i).symm
            omega
          | cons a t => rfl
        right_inv := fun ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ ↦ rfl }
    have hfin_T : ∀ i : S, Finite (T (predβ i.1)) := fun i ↦ by
      have hsub : {l : List (Fin d) | ∀ j : Fin d, l.count j = predβ i.1 j} ⊆
          {l : List (Fin d) | l.length = n} := by
        intro l hl
        change l.length = n
        rw [← hsum_pred i.1 i.2]
        have hlen : l.length = ∑ j : Fin d, l.count j := by
          clear hl
          induction l with
          | nil => simp
          | cons a t ih_l =>
            simp only [List.length_cons, ih_l, List.count_cons, Finset.sum_add_distrib]
            congr 1
            have h1 : (∑ j : Fin d, if (a == j) = true then 1 else 0) =
                ∑ j : Fin d, if j = a then 1 else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                by_cases hja : j = a
                · subst hja; simp
                · simp [hja, Ne.symm hja]
            rw [h1]
            simp
        rw [hlen]
        exact Finset.sum_congr rfl fun j _ ↦ hl j
      have hfin_len : ({l : List (Fin d) | l.length = n} : Set (List (Fin d))).Finite := by
        let φ : (Fin n → Fin d) → List (Fin d) := List.ofFn
        have hsub2 : {l : List (Fin d) | l.length = n} ⊆ Set.range φ := by
          intro l hl
          have hln : l.length = n := hl
          refine ⟨fun k ↦ l[k.1]'(by omega), ?_⟩
          exact List.ext_getElem (by simp [φ, hln]) fun k _ _ ↦ by simp [φ]
        exact (Set.finite_range φ).subset hsub2
      exact (hfin_len.subset hsub).to_subtype
    have hcard_e : Nat.card (T β) = ∑ i ∈ S, Nat.card (T (predβ i)) := by
      rw [Nat.card_congr e, Nat.card_sigma, Finset.univ_eq_attach]
      exact Finset.sum_attach S fun i ↦ Nat.card (T (predβ i))
    rw [hcard_e]
    have hsum_ih : ∑ i ∈ S, Nat.card (T (predβ i)) =
        ∑ i ∈ S, Nat.multinomial Finset.univ (predβ i) :=
      Finset.sum_congr rfl fun i hi ↦ ih (predβ i) (hsum_pred i hi)
    rw [hsum_ih]
    have hprod_pos : 0 < ∏ j : Fin d, (β j)! :=
      Finset.prod_pos fun j _ ↦ Nat.factorial_pos (β j)
    refine Nat.eq_of_mul_eq_mul_left hprod_pos ?_
    rw [Nat.multinomial_spec, Finset.mul_sum]
    have hterm : ∀ i ∈ S, (∏ j : Fin d, (β j)!) * Nat.multinomial Finset.univ (predβ i) =
        β i * n ! := by
      intro i hi
      have hpos : 0 < β i := (Finset.mem_filter.mp hi).2
      have hprod_eq : ∏ j : Fin d, (β j)! = β i * ∏ j : Fin d, (predβ i j)! := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j ↦ (predβ i j)!) (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, (predβ i j)! =
            ∏ j ∈ Finset.univ.erase i, (β j)! := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [predβ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, ← mul_assoc]
        congr 1
        simp only [predβ, Function.update_self]
        exact (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hpos)).symm
      rw [hprod_eq, mul_assoc, Nat.multinomial_spec, hsum_pred i hi]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsumS : ∑ i ∈ S, β i = n + 1 := by
      rw [← hβ]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      exact hi
    rw [hsumS, hβ, Nat.factorial_succ]

/-- For `Multiplicative (Fin d → ℕ)`, the fiber cardinality `fiberCard` equals the multinomial
coefficient `Nat.multinomial Finset.univ (Multiplicative.toAdd α)`. -/
theorem fiberCard_multiplicative_fin_eq_multinomial {d : ℕ} (α : Multiplicative (Fin d → ℕ)) :
    fiberCard (Multiplicative (Fin d → ℕ)) α =
      Nat.multinomial Finset.univ (Multiplicative.toAdd α) := by
  rw [fiberCard_def, ← card_lists_with_counts (Multiplicative.toAdd α)]
  let eGrade : grade (Multiplicative (Fin d → ℕ)) 1 ≃ Fin d :=
    { toFun := fun x ↦ Classical.choose ((length_multiplicative_fin_eq_one_iff x.1).mp x.2)
      invFun := fun i ↦ ⟨stdBasisFin i, length_stdBasisFin i⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec ((length_multiplicative_fin_eq_one_iff x.1).mp x.2)).symm
      right_inv := fun i ↦ by
        have hspec := Classical.choose_spec
          ((length_multiplicative_fin_eq_one_iff (stdBasisFin i)).mp (length_stdBasisFin i))
        have heval := congrFun (congrArg Multiplicative.toAdd hspec) i
        simp only [toAdd_stdBasisFin, Pi.single_eq_same, Pi.single_apply] at heval
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at heval
        omega }
  have heGrade_val : ∀ x : grade (Multiplicative (Fin d → ℕ)) 1,
      x.1 = stdBasisFin (eGrade x) := fun x ↦
    Classical.choose_spec ((length_multiplicative_fin_eq_one_iff x.1).mp x.2)
  have heval_coord : ∀ (w : FreeMonoid (grade (Multiplicative (Fin d → ℕ)) 1)) (i : Fin d),
      (Multiplicative.toAdd (evalHom (Multiplicative (Fin d → ℕ)) w)) i =
        (w.toList.map eGrade).count i := by
    intro w i
    have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
    conv_lhs => rw [hw]
    generalize w.toList = l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [FreeMonoid.ofList_cons, map_mul, evalHom_of, List.map_cons, List.count_cons]
      change (Multiplicative.toAdd a.1) i +
          (Multiplicative.toAdd (evalHom (Multiplicative (Fin d → ℕ)) (FreeMonoid.ofList t))) i = _
      rw [ih, heGrade_val a, toAdd_stdBasisFin, Pi.single_apply]
      by_cases hia : eGrade a = i
      · subst hia; simp [add_comm]
      · simp [hia, Ne.symm hia]
  let eFiber : (evalHom (Multiplicative (Fin d → ℕ)) ⁻¹' {α}) ≃
      {l : List (Fin d) // ∀ i : Fin d, l.count i = (Multiplicative.toAdd α) i} :=
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨w.toList.map eGrade, fun i ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
          rw [← heval_coord w i, hw]⟩
      invFun := fun ⟨l, hl⟩ ↦
        ⟨FreeMonoid.ofList (l.map eGrade.symm), by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          apply Multiplicative.toAdd.injective
          ext i
          rw [heval_coord]
          simp only [List.map_map]
          have hcomp : eGrade ∘ eGrade.symm = id := funext eGrade.apply_symm_apply
          rw [hcomp, List.map_id]
          exact hl i⟩
      left_inv := fun ⟨w, _⟩ ↦ by
        apply Subtype.ext
        apply FreeMonoid.ext
        simp only [List.map_map]
        have hcomp : eGrade.symm ∘ eGrade = id := funext eGrade.symm_apply_apply
        rw [hcomp, List.map_id]
      right_inv := fun ⟨l, _⟩ ↦ by
        apply Subtype.ext
        simp only [List.map_map]
        have hcomp : eGrade ∘ eGrade.symm = id := funext eGrade.apply_symm_apply
        rw [hcomp, List.map_id] }
  exact Nat.card_congr eFiber

/-- Explicit factorial quotient form of `fiberCard` on `Multiplicative (Fin d → ℕ)`:
`fiberCard (Multiplicative (Fin d → ℕ)) α = (∑ i, α i)! / ∏ i, (α i)!`. -/
theorem fiberCard_multiplicative_fin_eq_factorial_div {d : ℕ}
    (α : Multiplicative (Fin d → ℕ)) :
    fiberCard (Multiplicative (Fin d → ℕ)) α =
      (∑ i : Fin d, (Multiplicative.toAdd α) i)! / ∏ i : Fin d, ((Multiplicative.toAdd α) i)! :=
  fiberCard_multiplicative_fin_eq_multinomial α

end MultinomialFiberCard

/-! ### Symmetrization Operator and Convolution Homomorphism -/

section Symmetrization

variable {M 𝕜 : Type*} [Monoid M] [StronglyGradedMonoid M]

/-- The **symmetrization** of a function `f : FreeMonoid (grade M 1) → 𝕜` along the fibers of
`evalHom M : FreeMonoid (grade M 1) →* M`, defined by
`(symmetrize f) α = ∑' w : (evalHom M ⁻¹' {α}), f w.1`. -/
noncomputable def symmetrize [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    (f : FreeMonoid (grade M 1) → 𝕜) (α : M) : 𝕜 :=
  ∑' w : (evalHom M ⁻¹' {α}), f w.1

/-- Definitional unfolding of `StronglyGradedMonoid.symmetrize`. -/
theorem symmetrize_def [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    (f : FreeMonoid (grade M 1) → 𝕜) :
    symmetrize f = fun α : M ↦ ∑' w : (evalHom M ⁻¹' {α}), f w.1 := by rfl

/-- Pointwise evaluation of `StronglyGradedMonoid.symmetrize`. -/
@[simp, grind =]
theorem symmetrize_apply [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    (f : FreeMonoid (grade M 1) → 𝕜) (α : M) :
    symmetrize f α = ∑' w : (evalHom M ⁻¹' {α}), f w.1 := by rfl

section SymmetrizeNormedRing

variable [NormedRing 𝕜]

/-- For a locally summable function `f` on `FreeMonoid (grade M 1)`, the fiber restriction of `‖f‖`
is summable. -/
theorem IsLocallySummable.summable_norm_fiber {f : FreeMonoid (grade M 1) → 𝕜}
    (hf : IsLocallySummable f) (α : M) :
    Summable (fun w : (evalHom M ⁻¹' {α}) ↦ ‖f w.1‖) := by
  refine hf.summable_norm_subtype (n := length α) fun w hw ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
  rw [← length_evalHom M w, hw]

/-- For a locally summable function `f` on `FreeMonoid (grade M 1)` over a complete normed ring,
`f` is summable on every fiber `evalHom M ⁻¹' {α}`. -/
theorem IsLocallySummable.summable_fiber [CompleteSpace 𝕜] {f : FreeMonoid (grade M 1) → 𝕜}
    (hf : IsLocallySummable f) (α : M) :
    Summable (fun w : (evalHom M ⁻¹' {α}) ↦ f w.1) :=
  (hf.summable_norm_fiber α).of_norm

/-- Symmetrization preserves local summability. -/
theorem IsLocallySummable.symmetrize {f : FreeMonoid (grade M 1) → 𝕜}
    (hf : IsLocallySummable f) : IsLocallySummable (symmetrize f) := by
  intro n
  let e : (Σ α : {α : M // length α ≤ n}, (evalHom M ⁻¹' {α.1})) ≃
      {w : FreeMonoid (grade M 1) // length w ≤ n} :=
    { toFun := fun ⟨α, ⟨w, hw⟩⟩ ↦
        ⟨w, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
          rw [← length_evalHom M w, hw]; exact α.2⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨⟨evalHom M w, by rw [length_evalHom]; exact hw⟩, ⟨w, rfl⟩⟩
      left_inv := fun ⟨⟨α, hα⟩, ⟨w, hw⟩⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
        subst hw
        rfl
      right_inv := fun ⟨w, hw⟩ ↦ rfl }
  have hsig : Summable (fun q : Σ α : {α : M // length α ≤ n}, (evalHom M ⁻¹' {α.1}) ↦
      ‖f q.2.1‖) := (e.summable_iff).mpr (hf n)
  have houter : Summable (fun α : {α : M // length α ≤ n} ↦
      ∑' w : (evalHom M ⁻¹' {α.1}), ‖f w.1‖) :=
    ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsig).2
  refine houter.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_
  rw [symmetrize_apply]
  exact norm_tsum_le_tsum_norm (hf.summable_norm_fiber α.1)

/-- Symmetrization of `deltaOne (FreeMonoid (grade M 1)) 𝕜` equals `deltaOne M 𝕜`. -/
@[simp]
theorem symmetrize_deltaOne :
    symmetrize (deltaOne (FreeMonoid (grade M 1)) 𝕜) = deltaOne M 𝕜 := by
  funext α
  rw [symmetrize_apply]
  by_cases hα : α = 1
  · subst hα
    rw [deltaOne_one, tsum_eq_single (⟨1, map_one (evalHom M)⟩ : evalHom M ⁻¹' {(1 : M)})]
    · exact deltaOne_one _ 𝕜
    · rintro ⟨w, hw⟩ hne
      have hw1 : w ≠ 1 := fun h ↦ hne (Subtype.ext h)
      exact deltaOne_of_ne_one 𝕜 hw1
  · rw [deltaOne_of_ne_one 𝕜 hα]
    have hzero : ∀ w : (evalHom M ⁻¹' {α}),
        deltaOne (FreeMonoid (grade M 1)) 𝕜 w.1 = 0 := by
      rintro ⟨w, hw⟩
      have hw1 : w ≠ 1 := by
        intro h
        subst h
        simp only [Set.mem_preimage, Set.mem_singleton_iff, map_one] at hw
        exact hα hw.symm
      exact deltaOne_of_ne_one 𝕜 hw1
    simp_rw [hzero, tsum_zero]

/-- Symmetrization is additive on locally summable functions over a complete normed ring. -/
theorem symmetrize_add [CompleteSpace 𝕜] {f g : FreeMonoid (grade M 1) → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) (α : M) :
    symmetrize (fun w ↦ f w + g w) α = symmetrize f α + symmetrize g α := by
  simp only [symmetrize_apply]
  exact (hf.summable_fiber α).tsum_add (hg.summable_fiber α)

private theorem summable_fiber_prod_mul [CompleteSpace 𝕜]
    {f g : FreeMonoid (grade M 1) → 𝕜} (hf : IsLocallySummable f) (hg : IsLocallySummable g)
    (β γ : M) :
    Summable (fun p : (evalHom M ⁻¹' {β}) × (evalHom M ⁻¹' {γ}) ↦ f p.1.1 * g p.2.1) := by
  have h1 : Summable (fun u : (evalHom M ⁻¹' {β}) ↦ ‖f u.1‖) := hf.summable_norm_fiber β
  have h2 : Summable (fun v : (evalHom M ⁻¹' {γ}) ↦ ‖g v.1‖) := hg.summable_norm_fiber γ
  have hprod : Summable (fun p : (evalHom M ⁻¹' {β}) × (evalHom M ⁻¹' {γ}) ↦
      ‖f p.1.1‖ * ‖g p.2.1‖) :=
    h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hnorm : Summable (fun p : (evalHom M ⁻¹' {β}) × (evalHom M ⁻¹' {γ}) ↦
      ‖f p.1.1 * g p.2.1‖) :=
    hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le (f p.1.1) (g p.2.1))
  exact hnorm.of_norm

/-- **Symmetrization is a convolution homomorphism**: for locally summable
`f, g : FreeMonoid (grade M 1) → 𝕜` over a complete normed ring,
`symmetrize (gradedConv f g) = gradedConv (symmetrize f) (symmetrize g)`. -/
theorem symmetrize_gradedConv [CompleteSpace 𝕜] {f g : FreeMonoid (grade M 1) → 𝕜}
    (hf : IsLocallySummable f) (hg : IsLocallySummable g) :
    symmetrize (gradedConv f g) = gradedConv (symmetrize f) (symmetrize g) := by
  funext α
  let S : Set (FreeMonoid (grade M 1) × FreeMonoid (grade M 1)) :=
    {p | evalHom M (p.1 * p.2) = α}
  have hS_norm : Summable (fun p : S ↦ ‖f p.1.1‖ * ‖g p.1.2‖) := by
    let ι : S → {u : FreeMonoid (grade M 1) // length u ≤ length α} ×
        {v : FreeMonoid (grade M 1) // length v ≤ length α} := fun p ↦
      (⟨p.1.1, by
          have h := congrArg length p.2
          rw [length_evalHom, length_mul] at h; omega⟩,
       ⟨p.1.2, by
          have h := congrArg length p.2
          rw [length_evalHom, length_mul] at h; omega⟩)
    have hι : Function.Injective ι := fun p q hpq ↦
      Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) hpq) (congrArg (fun z ↦ z.2.1) hpq))
    exact ((hf (length α)).mul_of_nonneg (hg (length α)) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).comp_injective hι
  have hS_summ : Summable (fun p : S ↦ f p.1.1 * g p.1.2) :=
    (hS_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _)).of_norm
  let eL : (Σ w : (evalHom M ⁻¹' {α}), decompositions w.1) ≃ S :=
    { toFun := fun ⟨w, p⟩ ↦ ⟨p.1, by change evalHom M (p.1.1 * p.1.2) = α; rw [p.2]; exact w.2⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.1 * p.2, hp⟩, ⟨p, rfl⟩⟩
      left_inv := fun ⟨⟨w, hw⟩, ⟨p, hp⟩⟩ ↦ by
        simp only [mem_decompositions_iff] at hp
        subst hp
        rfl
      right_inv := fun ⟨p, hp⟩ ↦ rfl }
  have hLHS : symmetrize (gradedConv f g) α = ∑' p : S, f p.1.1 * g p.1.2 := by
    rw [symmetrize_apply]
    simp only [gradedConv_apply]
    have hsigL : Summable (fun q : Σ w : (evalHom M ⁻¹' {α}), decompositions w.1 ↦
        f q.2.1.1 * g q.2.1.2) := (eL.summable_iff).mpr hS_summ
    rw [← hsigL.tsum_sigma' fun w ↦ hf.summable_gradedConv_terms hg w.1]
    exact eL.tsum_eq (fun p : S ↦ f p.1.1 * g p.1.2)
  let eR : (Σ d : decompositions α,
      (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2})) ≃ S :=
    { toFun := fun ⟨d, ⟨u, v⟩⟩ ↦
        ⟨(u.1, v.1), by
          change evalHom M (u.1 * v.1) = α
          rw [map_mul]
          have hu : evalHom M u.1 = d.1.1 := u.2
          have hv : evalHom M v.1 = d.1.2 := v.2
          rw [hu, hv]; exact d.2⟩
      invFun := fun ⟨⟨u, v⟩, huv⟩ ↦
        ⟨⟨(evalHom M u, evalHom M v),
          by change evalHom M u * evalHom M v = α; rwa [← map_mul]⟩,
         (⟨u, rfl⟩, ⟨v, rfl⟩)⟩
      left_inv := fun ⟨d, ⟨u, v⟩⟩ ↦ by
        rcases d with ⟨⟨β, γ⟩, hβγ⟩
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        have hβ : evalHom M u = β := hu
        have hγ : evalHom M v = γ := hv
        cases hβ
        cases hγ
        rfl
      right_inv := fun ⟨⟨u, v⟩, huv⟩ ↦ rfl }
  have hRHS : gradedConv (symmetrize f) (symmetrize g) α = ∑' p : S, f p.1.1 * g p.1.2 := by
    rw [gradedConv_apply]
    have hinnerR : ∀ d : decompositions α,
        Summable (fun p : (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}) ↦
          f p.1.1 * g p.2.1) := fun d ↦
      summable_fiber_prod_mul hf hg d.1.1 d.1.2
    have hprod_eq : ∀ d : decompositions α,
        symmetrize f d.1.1 * symmetrize g d.1.2 =
          ∑' p : (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}), f p.1.1 * g p.2.1 := fun d ↦ by
      rw [symmetrize_apply, symmetrize_apply]
      exact (hf.summable_fiber d.1.1).tsum_mul_tsum (hg.summable_fiber d.1.2) (hinnerR d)
    simp_rw [hprod_eq]
    have hsigR : Summable (fun q : Σ d : decompositions α,
        (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}) ↦
        f q.2.1.1 * g q.2.2.1) :=
      (eR.summable_iff (f := fun p : S ↦ f p.1.1 * g p.1.2)).mpr hS_summ
    have h1 : (∑' q : Σ d : decompositions α,
        (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}), f q.2.1.1 * g q.2.2.1) =
        ∑' d : decompositions α,
          ∑' p : (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}), f p.1.1 * g p.2.1 :=
      hsigR.tsum_sigma' hinnerR
    have h2 : (∑' q : Σ d : decompositions α,
        (evalHom M ⁻¹' {d.1.1}) × (evalHom M ⁻¹' {d.1.2}), f q.2.1.1 * g q.2.2.1) =
        ∑' p : S, f p.1.1 * g p.1.2 :=
      eR.tsum_eq (fun p : S ↦ f p.1.1 * g p.1.2)
    exact h1.symm.trans h2
  rw [hLHS, hRHS]

end SymmetrizeNormedRing

end Symmetrization

/-! ### Renewal Lift and Second Kaluza Criterion -/

section RenewalLift

variable {M : Type*} [Monoid M] [StronglyGradedMonoid M]

/-- The uniform fiber pullback of `c : M → ℝ` to `FreeMonoid (grade M 1)`, defined by
`fiberPullback c w = c (evalHom M w) / (fiberCard M (evalHom M w) : ℝ)`. -/
noncomputable def fiberPullback (c : M → ℝ) (w : FreeMonoid (grade M 1)) : ℝ :=
  c (evalHom M w) / (fiberCard M (evalHom M w) : ℝ)

/-- Definitional unfolding of `StronglyGradedMonoid.fiberPullback`. -/
theorem fiberPullback_def (c : M → ℝ) :
    fiberPullback c = fun w : FreeMonoid (grade M 1) ↦
      c (evalHom M w) / (fiberCard M (evalHom M w) : ℝ) := by rfl

/-- Pointwise evaluation of `StronglyGradedMonoid.fiberPullback`. -/
@[simp, grind =]
theorem fiberPullback_apply (c : M → ℝ) (w : FreeMonoid (grade M 1)) :
    fiberPullback c w = c (evalHom M w) / (fiberCard M (evalHom M w) : ℝ) := by rfl

/-- At `1`, `fiberPullback c 1 = c 1`. -/
theorem fiberPullback_one (c : M → ℝ) :
    fiberPullback c 1 = c 1 := by
  rw [fiberPullback_apply, map_one, fiberCard_one, Nat.cast_one, div_one]

section RenewalLiftAssumptions

variable [HasTrivialLengthKernel M] [HasFiniteEvalFibers M]

/-- The symmetrization of `fiberPullback c` recovers `c`. -/
@[simp]
theorem symmetrize_fiberPullback (c : M → ℝ) : symmetrize (fiberPullback c) = c := by
  funext α
  rw [symmetrize_apply]
  have : Finite (evalHom M ⁻¹' {α}) := (HasFiniteEvalFibers.finite_fiber α).to_subtype
  have : Fintype (evalHom M ⁻¹' {α}) := Fintype.ofFinite _
  rw [tsum_fintype]
  have hconst : ∀ w : (evalHom M ⁻¹' {α}),
      fiberPullback c w.1 = c α / (fiberCard M α : ℝ) := by
    intro ⟨w, hw⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    rw [fiberPullback_apply, hw]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (evalHom M ⁻¹' {α}) : ℝ) = (fiberCard M α : ℝ) := by
    rw [fiberCard_def, Nat.card_eq_fintype_card]
  rw [hcard, mul_div_cancel₀ _ (ne_of_gt (fiberCard_cast_pos M α))]

/-- If `c : M → ℝ` is locally summable, then `fiberPullback c` is locally summable on
`FreeMonoid (grade M 1)`. -/
theorem isLocallySummable_fiberPullback {c : M → ℝ} (hc : IsLocallySummable c) :
    IsLocallySummable (fiberPullback c) := by
  intro n
  let e : (Σ α : {α : M // length α ≤ n}, (evalHom M ⁻¹' {α.1})) ≃
      {w : FreeMonoid (grade M 1) // length w ≤ n} :=
    { toFun := fun ⟨α, ⟨w, hw⟩⟩ ↦
        ⟨w, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
          rw [← length_evalHom M w, hw]; exact α.2⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨⟨evalHom M w, by rw [length_evalHom]; exact hw⟩, ⟨w, rfl⟩⟩
      left_inv := fun ⟨⟨α, hα⟩, ⟨w, hw⟩⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
        subst hw
        rfl
      right_inv := fun ⟨w, hw⟩ ↦ rfl }
  rw [← e.summable_iff]
  change Summable (fun q : Σ α : {α : M // length α ≤ n}, (evalHom M ⁻¹' {α.1}) ↦
    ‖fiberPullback c q.2.1‖)
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun α ↦ ?_, ?_⟩
  · have : Finite (evalHom M ⁻¹' {α.1}) := (HasFiniteEvalFibers.finite_fiber α.1).to_subtype
    exact Summable.of_finite
  · have hfun : (fun α : {α : M // length α ≤ n} ↦
        ∑' w : (evalHom M ⁻¹' {α.1}), ‖fiberPullback c w.1‖) =
        fun α : {α : M // length α ≤ n} ↦ ‖c α.1‖ := by
      funext α
      have : Finite (evalHom M ⁻¹' {α.1}) := (HasFiniteEvalFibers.finite_fiber α.1).to_subtype
      have : Fintype (evalHom M ⁻¹' {α.1}) := Fintype.ofFinite _
      rw [tsum_fintype]
      have hterm : ∀ w : (evalHom M ⁻¹' {α.1}),
          ‖fiberPullback c w.1‖ = ‖c α.1‖ / (fiberCard M α.1 : ℝ) := by
        intro ⟨w, hw⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
        rw [fiberPullback_apply, hw, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
          abs_of_pos (fiberCard_cast_pos M α.1)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (evalHom M ⁻¹' {α.1}) : ℝ) = (fiberCard M α.1 : ℝ) := by
        rw [fiberCard_def, Nat.card_eq_fintype_card]
      rw [hcard, mul_div_cancel₀ _ (ne_of_gt (fiberCard_cast_pos M α.1))]
    rw [hfun]
    exact hc n

/-- **Symmetrization Renewal Lift Theorem**: if `c : M → ℝ` is locally summable with `c 1 = 1`,
then `symmetrize (renewalSolution (fiberPullback c))` solves the `M`-renewal equation for `c`. -/
theorem isRenewalSolution_symmetrize_renewalSolution {c : M → ℝ}
    (hc : IsLocallySummable c) (hc1 : c 1 = 1) :
    IsRenewalSolution c (symmetrize (renewalSolution (fiberPullback c))) := by
  have hf : IsLocallySummable (fiberPullback c) := isLocallySummable_fiberPullback hc
  have hf1 : fiberPullback c 1 = 1 := by rw [fiberPullback_one, hc1]
  have hg : IsRenewalSolution (fiberPullback c) (renewalSolution (fiberPullback c)) :=
    isRenewalSolution_renewalSolution hf hf1
  refine ⟨hg.1.symmetrize, fun α ↦ ?_⟩
  have heq : symmetrize (fiberPullback c) α =
      symmetrize (fun w ↦ deltaOne (FreeMonoid (grade M 1)) ℝ w +
        gradedConv (fiberPullback c) (renewalSolution (fiberPullback c)) w) α := by
    rw [symmetrize_apply, symmetrize_apply]
    exact tsum_congr fun w ↦ hg.2 w.1
  rw [symmetrize_fiberPullback,
    symmetrize_add (isLocallySummable_deltaOne _ ℝ) (hf.gradedConv hg.1) α,
    symmetrize_deltaOne, symmetrize_gradedConv hf hg.1, symmetrize_fiberPullback] at heq
  exact heq

/-- **Symmetrization Renewal Identity**: if `c : M → ℝ` is locally summable with `c 1 = 1`, then
`symmetrize (renewalSolution (fiberPullback c)) = renewalSolution c`. -/
theorem symmetrize_renewalSolution_eq {c : M → ℝ}
    (hc : IsLocallySummable c) (hc1 : c 1 = 1) :
    symmetrize (renewalSolution (fiberPullback c)) = renewalSolution c :=
  renewalSolution_unique hc hc1 (isRenewalSolution_symmetrize_renewalSolution hc hc1)

/-- **Second Kaluza Positivity Criterion for Strongly Graded Monoids**: Let `M` be a strongly
graded monoid with trivial length kernel (`HasTrivialLengthKernel`) and finite evaluation fibers
(`HasFiniteEvalFibers`). Let `c : M → ℝ` be locally summable, strictly positive, and normalized
by `c 1 = 1`. If for all `α, β, γ : M` with `length α = 1` and `length γ = 1`,
`(c (α * β) * c (β * γ)) / (c β * c (α * β * γ)) ≤
  ((fiberCard M (α * β) : ℝ) * (fiberCard M (β * γ) : ℝ)) /
    ((fiberCard M β : ℝ) * (fiberCard M (α * β * γ) : ℝ))`,
then `0 ≤ renewalSolution c α` for all `α : M`. -/
theorem renewalSolution_nonneg_of_fiberCard_ineq {c : M → ℝ}
    (hc : IsLocallySummable c) (hc1 : c 1 = 1) (hpos : ∀ α : M, 0 < c α)
    (hineq : ∀ α β γ : M, length α = 1 → length γ = 1 →
      (c (α * β) * c (β * γ)) / (c β * c (α * β * γ)) ≤
        ((fiberCard M (α * β) : ℝ) * (fiberCard M (β * γ) : ℝ)) /
          ((fiberCard M β : ℝ) * (fiberCard M (α * β * γ) : ℝ)))
    (α : M) : 0 ≤ renewalSolution c α := by
  have hf : IsLocallySummable (fiberPullback c) := isLocallySummable_fiberPullback hc
  have hf1 : fiberPullback c 1 = 1 := by rw [fiberPullback_one, hc1]
  have hfpos : ∀ w : FreeMonoid (grade M 1), 0 < fiberPullback c w := fun w ↦
    div_pos (hpos (evalHom M w)) (fiberCard_cast_pos M (evalHom M w))
  have hstep : ∀ (a b : grade M 1) (v : FreeMonoid (grade M 1)),
      fiberPullback c (FreeMonoid.of a * v) / fiberPullback c v ≤
        fiberPullback c (FreeMonoid.of a * v * FreeMonoid.of b) /
          fiberPullback c (v * FreeMonoid.of b) := by
    intro a b v
    let β : M := evalHom M v
    have hspec := hineq a.1 β b.1 a.2 b.2
    simp only [fiberPullback_apply, map_mul, evalHom_of]
    have hcb : 0 < c β := hpos _
    have hcbg : 0 < c (β * b.1) := hpos _
    have hcabg : 0 < c (a.1 * β * b.1) := hpos _
    have hNa : (0 : ℝ) < (fiberCard M (a.1 * β) : ℝ) := fiberCard_cast_pos M _
    have hNb : (0 : ℝ) < (fiberCard M β : ℝ) := fiberCard_cast_pos M _
    have hNbg : (0 : ℝ) < (fiberCard M (β * b.1) : ℝ) := fiberCard_cast_pos M _
    have hNabg : (0 : ℝ) < (fiberCard M (a.1 * β * b.1) : ℝ) := fiberCard_cast_pos M _
    change (c (a.1 * β) / (fiberCard M (a.1 * β) : ℝ)) / (c β / (fiberCard M β : ℝ)) ≤
      (c (a.1 * β * b.1) / (fiberCard M (a.1 * β * b.1) : ℝ)) /
        (c (β * b.1) / (fiberCard M (β * b.1) : ℝ))
    rw [div_div_div_eq, div_div_div_eq]
    rw [div_le_div_iff₀ (mul_pos hNa hcb) (mul_pos hNabg hcbg)]
    rw [div_le_div_iff₀ (mul_pos hcb hcabg) (mul_pos hNb hNabg)] at hspec
    linarith
  have hg_nonneg : ∀ w : FreeMonoid (grade M 1), 0 ≤ renewalSolution (fiberPullback c) w :=
    renewalSolution_nonneg_freeMonoid hf hf1 hfpos hstep
  rw [← symmetrize_renewalSolution_eq hc hc1, symmetrize_apply]
  exact tsum_nonneg fun w ↦ hg_nonneg w.1

/-- Specialization of `renewalSolution_nonneg_of_fiberCard_ineq` to strongly graded monoids with
finite grade `1` (where both `IsLocallySummable c` and `HasFiniteEvalFibers M` hold
automatically). -/
theorem renewalSolution_nonneg_of_fiberCard_ineq_of_finite_gradeOne [Finite (grade M 1)]
    {c : M → ℝ} (hc1 : c 1 = 1) (hpos : ∀ α : M, 0 < c α)
    (hineq : ∀ α β γ : M, length α = 1 → length γ = 1 →
      (c (α * β) * c (β * γ)) / (c β * c (α * β * γ)) ≤
        ((fiberCard M (α * β) : ℝ) * (fiberCard M (β * γ) : ℝ)) /
          ((fiberCard M β : ℝ) * (fiberCard M (α * β * γ) : ℝ)))
    (α : M) : 0 ≤ renewalSolution c α :=
  renewalSolution_nonneg_of_fiberCard_ineq (isLocallySummable_of_finite_gradeOne c) hc1 hpos hineq α

end RenewalLiftAssumptions

end RenewalLift

end PaperLib.StronglyGradedMonoid
