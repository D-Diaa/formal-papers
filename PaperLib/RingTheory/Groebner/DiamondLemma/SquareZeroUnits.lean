module

public import PaperLib.RingTheory.Groebner.DiamondLemma.SquareZeroGenerator
public import PaperLib.RingTheory.Groebner.DiamondLemma.SquareZeroReduction
public import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Units and Jacobson Radical of $K\langle x, y \mid x^2 = 0 \rangle$

This module characterizes the unit group and Jacobson radical of
`FreeAlgebra.SquareZeroQuotient K` ($K\langle x, y \mid x^2 = 0\rangle$) over any field `K`,
together with modular specializations over `ZMod 2` and `ZMod 3`.

## Main declarations
- `FreeAlgebra.SquareZeroQuotient.isUnit_iff`: `u` is a unit iff `u = algebraMap K _ c + q` with
  `c : Kˣ`, `q ^ 2 = 0`, `x * q = 0`, and `q * x = 0` (`U(K⟨x, y | x^2 = 0⟩) = Kˣ + (x R ∩ R x)`).
- `FreeAlgebra.SquareZeroQuotient.exists_unit_sub_algebraMap_sq_eq_zero`: every unit `u` satisfies
  `(u - algebraMap K _ c) ^ 2 = 0` for some `c : Kˣ`.
- `FreeAlgebra.SquareZeroQuotient.jacobson_eq_bot`: `Ring.jacobson (SquareZeroQuotient K) = ⊥`.
- `FreeAlgebra.SquareZeroQuotient.isUURing_zmod_two`, `two_mul_eq_zero_zmod_two`,
  `unit_sq_eq_one_zmod_two`, and `sq_sub_one_sq_eq_zero_zmod_three`: modular specializations over
  `ZMod 2` (`2 * z = 0`, `IsUURing`, `u ^ 2 = 1`) and `ZMod 3` (`(u ^ 2 - 1) ^ 2 = 0`).
-/

public section

noncomputable section

namespace FreeAlgebra

namespace SquareZeroQuotient

section FieldStructure

variable {K : Type*} [Field K]

private lemma support_add_subset {A B : MonoidAlgebra K (FreeMonoid Bool)} {W : FreeMonoid Bool}
    (hW : W ∈ (A + B).coeff.support) : W ∈ A.coeff.support ∨ W ∈ B.coeff.support := by
  rw [Finsupp.mem_support_iff] at hW
  by_contra h
  push Not at h
  apply hW
  simp [Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2]

private lemma support_sub_subset {A B : MonoidAlgebra K (FreeMonoid Bool)} {W : FreeMonoid Bool}
    (hW : W ∈ (A - B).coeff.support) : W ∈ A.coeff.support ∨ W ∈ B.coeff.support := by
  rw [Finsupp.mem_support_iff] at hW
  by_contra h
  push Not at h
  apply hW
  simp [Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2]

private lemma support_nonempty {p : MonoidAlgebra K (FreeMonoid Bool)} (hp : p ≠ 0) :
    p.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (mt MonoidAlgebra.coeff_eq_zero.mp hp)

private lemma mem_support_single_eq {W U : FreeMonoid Bool} {c : K}
    (hU : U ∈ (MonoidAlgebra.single W c).coeff.support) : U = W := by
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hU
  by_contra hne
  exact hU (Finsupp.single_eq_of_ne hne)

private lemma support_mul_exists {P Q : MonoidAlgebra K (FreeMonoid Bool)} {W : FreeMonoid Bool}
    (hW : W ∈ (P * Q).coeff.support) :
    ∃ U ∈ P.coeff.support, ∃ V ∈ Q.coeff.support, U * V = W := by
  classical
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hW
  by_contra hno
  push Not at hno
  apply hW
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro U hU
  apply Finset.sum_eq_zero
  intro V hV
  exact ite_eq_right_iff.mpr fun hUV ↦ absurd hUV (hno U hU V hV)

private lemma redMul_eq_sum_of_subset {p q : MonoidAlgebra K (FreeMonoid Bool)}
    {sp sq : Finset (FreeMonoid Bool)} (hsp : p.coeff.support ⊆ sp) (hsq : q.coeff.support ⊆ sq) :
    redMul p q = ∑ U ∈ sp, ∑ V ∈ sq,
      if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
      else MonoidAlgebra.single (U * V) (p.coeff U * q.coeff V) := by
  classical
  rw [redMul_def]
  have h1 : ∀ U ∈ p.coeff.support,
      (∑ V ∈ q.coeff.support,
        if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
        else MonoidAlgebra.single (U * V) (p.coeff U * q.coeff V)) =
      ∑ V ∈ sq,
        if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
        else MonoidAlgebra.single (U * V) (p.coeff U * q.coeff V) := by
    intro U _
    refine Finset.sum_subset hsq fun V _ hV ↦ ?_
    rw [Finsupp.notMem_support_iff] at hV
    simp [hV]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset hsp fun U _ hU ↦ ?_
  rw [Finsupp.notMem_support_iff] at hU
  simp [hU]

private lemma redMul_add_left (p₁ p₂ q : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul (p₁ + p₂) q = redMul p₁ q + redMul p₂ q := by
  classical
  have hs : (p₁ + p₂).coeff.support ⊆ p₁.coeff.support ∪ p₂.coeff.support :=
    fun _ hU ↦ Finset.mem_union.mpr (support_add_subset hU)
  rw [redMul_eq_sum_of_subset hs Finset.Subset.rfl,
    redMul_eq_sum_of_subset Finset.subset_union_left Finset.Subset.rfl,
    redMul_eq_sum_of_subset Finset.subset_union_right Finset.Subset.rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun V _ ↦ by split_ifs <;> simp [add_mul, MonoidAlgebra.single_add]

private lemma redMul_add_right (p q₁ q₂ : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul p (q₁ + q₂) = redMul p q₁ + redMul p q₂ := by
  classical
  have hs : (q₁ + q₂).coeff.support ⊆ q₁.coeff.support ∪ q₂.coeff.support :=
    fun _ hV ↦ Finset.mem_union.mpr (support_add_subset hV)
  rw [redMul_eq_sum_of_subset Finset.Subset.rfl hs,
    redMul_eq_sum_of_subset Finset.Subset.rfl (Finset.subset_union_left (s₂ := q₂.coeff.support)),
    redMul_eq_sum_of_subset Finset.Subset.rfl (Finset.subset_union_right (s₁ := q₁.coeff.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun V _ ↦ by split_ifs <;> simp [mul_add, MonoidAlgebra.single_add]

private lemma redMul_smul_left (c : K) (p q : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul (c • p) q = c • redMul p q := by
  classical
  have hs : (c • p).coeff.support ⊆ p.coeff.support := fun U hU ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hU (by simp [h0])
  rw [redMul_eq_sum_of_subset hs Finset.Subset.rfl, redMul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun V _ ↦ by split_ifs <;> simp [mul_assoc, MonoidAlgebra.smul_single]

private lemma redMul_smul_right (p : MonoidAlgebra K (FreeMonoid Bool)) (c : K)
    (q : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul p (c • q) = c • redMul p q := by
  classical
  have hs : (c • q).coeff.support ⊆ q.coeff.support := fun V hV ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hV (by simp [h0])
  rw [redMul_eq_sum_of_subset Finset.Subset.rfl hs, redMul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun V _ ↦ by
    split_ifs <;> simp [mul_left_comm, MonoidAlgebra.smul_single]

private lemma monoidAlgebra_eq_sum_single (p : MonoidAlgebra K (FreeMonoid Bool)) :
    p = ∑ U ∈ p.coeff.support, MonoidAlgebra.single U (p.coeff U) := by
  ext W
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hW : W ∈ p.coeff.support
  · rw [Finset.sum_eq_single W]
    · simp
    · intro U _ hUW; simp [hUW.symm]
    · intro hW'; exact False.elim (hW' hW)
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hW
    · intro U hU
      have hUW : U ≠ W := fun h ↦ hW (h ▸ hU)
      simp [hUW.symm]

private lemma redMul_single_one_left (q : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul (MonoidAlgebra.single 1 1) q = q := by
  classical
  have hs1 : (MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K)).coeff.support ⊆ {1} :=
    Finsupp.support_single_subset
  rw [redMul_eq_sum_of_subset hs1 (Finset.Subset.refl _)]
  simp only [Finset.sum_singleton, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    FreeMonoid.toList_one, List.getLast?_nil, reduceCtorEq, false_and, ↓reduceIte, one_mul]
  exact (monoidAlgebra_eq_sum_single q).symm

private lemma redMul_single_one_right (p : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul p (MonoidAlgebra.single 1 1) = p := by
  classical
  have hs1 : (MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K)).coeff.support ⊆ {1} :=
    Finsupp.support_single_subset
  rw [redMul_eq_sum_of_subset (Finset.Subset.refl _) hs1]
  simp only [Finset.sum_singleton, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    FreeMonoid.toList_one, List.head?_nil, reduceCtorEq, and_false, ↓reduceIte, mul_one]
  exact (monoidAlgebra_eq_sum_single p).symm

private lemma redMul_eq_mul_of_not_false {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (h : ∀ U ∈ a.coeff.support, ∀ V ∈ b.coeff.support,
      ¬(U.toList.getLast? = some false ∧ V.toList.head? = some false)) :
    redMul a b = a * b := by
  classical
  rw [redMul_def, MonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun V hV ↦ ?_
  rw [ite_eq_right (h U hU V hV)]

private lemma monoidAlgebra_mul_ne_zero {p q : MonoidAlgebra K (FreeMonoid Bool)}
    (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  classical
  let _inst : LinearOrder (FreeMonoid Bool) := FreeMonoid.DegLex.linearOrderFreeMonoid Bool
  have hpne : p.coeff.support.Nonempty := support_nonempty hp
  have hqne : q.coeff.support.Nonempty := support_nonempty hq
  let M := p.coeff.support.max' hpne
  let N := q.coeff.support.max' hqne
  have hM : M ∈ p.coeff.support := Finset.max'_mem _ hpne
  have hN : N ∈ q.coeff.support := Finset.max'_mem _ hqne
  have hlt_right : ∀ U' ∈ p.coeff.support, ∀ V' ∈ q.coeff.support,
      U' ≠ M ∨ V' ≠ N → U' * V' < M * N := by
    intro U' hU' V' hV' hne
    have hUM : U' ≤ M := Finset.le_max' _ U' hU'
    have hVN : V' ≤ N := Finset.le_max' _ V' hV'
    rcases eq_or_lt_of_le hUM with rfl | hUlt
    · have hVlt : V' < N := lt_of_le_of_ne hVN (hne.resolve_left (fun h ↦ h rfl))
      simpa using FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both M 1 hVlt
    · have h1 : U' * V' ≤ U' * N := by
        rcases eq_or_lt_of_le hVN with rfl | hVlt
        · exact le_rfl
        · exact le_of_lt (by simpa using FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both U' 1 hVlt)
      have h2 : U' * N < M * N := by
        simpa using FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both 1 N hUlt
      exact lt_of_le_of_lt h1 h2
  have hcoeff : (p * q).coeff (M * N) = p.coeff M * q.coeff N := by
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_single M]
    · rw [Finset.sum_eq_single N]
      · simp
      · intro V' hV' hVN
        have hlt := hlt_right M hM V' hV' (Or.inr hVN)
        simp [ne_of_lt hlt]
      · intro hnot; exact False.elim (hnot hN)
    · intro U' hU' hUM
      apply Finset.sum_eq_zero
      intro V' hV'
      have hlt := hlt_right U' hU' V' hV' (Or.inl hUM)
      simp [ne_of_lt hlt]
    · intro hnot; exact False.elim (hnot hM)
  intro h0
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hM) (Finsupp.mem_support_iff.mp hN) hcoeff.symm

private def filterWords (P : FreeMonoid Bool → Prop) [DecidablePred P]
    (p : MonoidAlgebra K (FreeMonoid Bool)) : MonoidAlgebra K (FreeMonoid Bool) :=
  ∑ U ∈ p.coeff.support, if P U then MonoidAlgebra.single U (p.coeff U) else 0

private lemma filterWords_coeff (P : FreeMonoid Bool → Prop) [DecidablePred P]
    (p : MonoidAlgebra K (FreeMonoid Bool)) (U : FreeMonoid Bool) :
    (filterWords P p).coeff U = if P U then p.coeff U else 0 := by
  classical
  rw [filterWords, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hU : U ∈ p.coeff.support
  · rw [Finset.sum_eq_single U]
    · split_ifs <;> simp
    · intro U' _ hU'U
      split_ifs <;> simp [hU'U.symm]
    · intro hnot; exact False.elim (hnot hU)
  · rw [Finset.sum_eq_zero]
    · have hp0 : p.coeff U = 0 := Finsupp.notMem_support_iff.mp hU
      split_ifs <;> simp [hp0]
    · intro U' hU'
      have hU'U : U' ≠ U := fun h ↦ hU (h ▸ hU')
      split_ifs <;> simp [hU'U.symm]

private lemma filterWords_support (P : FreeMonoid Bool → Prop) [DecidablePred P]
    {p : MonoidAlgebra K (FreeMonoid Bool)} {U : FreeMonoid Bool}
    (hU : U ∈ (filterWords P p).coeff.support) : U ∈ p.coeff.support ∧ P U := by
  rw [Finsupp.mem_support_iff, filterWords_coeff] at hU
  split_ifs at hU with hP
  · exact ⟨Finsupp.mem_support_iff.mpr hU, hP⟩
  · exact False.elim (hU rfl)

private lemma filterWords_add (P : FreeMonoid Bool → Prop) [DecidablePred P]
    (p q : MonoidAlgebra K (FreeMonoid Bool)) :
    filterWords P (p + q) = filterWords P p + filterWords P q := by
  ext U
  simp [filterWords_coeff]
  split_ifs <;> simp

private lemma filterWords_neg (P : FreeMonoid Bool → Prop) [DecidablePred P]
    (p : MonoidAlgebra K (FreeMonoid Bool)) :
    filterWords P (-p) = -filterWords P p := by
  ext U
  simp [filterWords_coeff]
  split_ifs <;> simp

private lemma filterWords_zero (P : FreeMonoid Bool → Prop) [DecidablePred P] :
    filterWords P (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 := by
  ext U
  simp [filterWords_coeff]

private lemma filterWords_of_mem {P : FreeMonoid Bool → Prop} [DecidablePred P]
    {p : MonoidAlgebra K (FreeMonoid Bool)} (hp : ∀ U ∈ p.coeff.support, P U) :
    filterWords P p = p := by
  ext U
  rw [filterWords_coeff]
  split_ifs with hP
  · rfl
  · by_contra h0
    exact hP (hp U (Finsupp.mem_support_iff.mpr (Ne.symm h0)))

private lemma filterWords_disjoint {P : FreeMonoid Bool → Prop} [DecidablePred P]
    {p : MonoidAlgebra K (FreeMonoid Bool)} (hp : ∀ U ∈ p.coeff.support, ¬P U) :
    filterWords P p = 0 := by
  ext U
  rw [filterWords_coeff, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hP
  · by_contra h0
    exact hp U (Finsupp.mem_support_iff.mpr h0) hP
  · rfl

private def maxLen (p : MonoidAlgebra K (FreeMonoid Bool)) : ℕ :=
  p.coeff.support.sup (fun U ↦ U.toList.length)

private lemma length_le_maxLen {p : MonoidAlgebra K (FreeMonoid Bool)} {U : FreeMonoid Bool}
    (hU : U ∈ p.coeff.support) : U.toList.length ≤ maxLen p :=
  Finset.le_sup (f := fun U : FreeMonoid Bool ↦ U.toList.length) hU

private def homogLen (d : ℕ) (p : MonoidAlgebra K (FreeMonoid Bool)) :
    MonoidAlgebra K (FreeMonoid Bool) :=
  filterWords (fun U ↦ U.toList.length = d) p

private lemma homogLen_add (d : ℕ) (p q : MonoidAlgebra K (FreeMonoid Bool)) :
    homogLen d (p + q) = homogLen d p + homogLen d q :=
  filterWords_add _ p q

private lemma homogLen_neg (d : ℕ) (p : MonoidAlgebra K (FreeMonoid Bool)) :
    homogLen d (-p) = -homogLen d p :=
  filterWords_neg _ p

private lemma homogLen_zero (d : ℕ) :
    homogLen d (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 :=
  filterWords_zero _

private lemma homogLen_eq_zero_of_maxLen_lt {d : ℕ} {p : MonoidAlgebra K (FreeMonoid Bool)}
    (hd : maxLen p < d) : homogLen d p = 0 := by
  refine filterWords_disjoint fun U hU hlen ↦ ?_
  have hle := length_le_maxLen hU
  omega

private lemma homogLen_maxLen_ne_zero {p : MonoidAlgebra K (FreeMonoid Bool)} (hp : p ≠ 0) :
    homogLen (maxLen p) p ≠ 0 := by
  have hpne : p.coeff.support.Nonempty := support_nonempty hp
  obtain ⟨U₀, hU₀, hU₀_eq⟩ :=
    Finset.exists_mem_eq_sup p.coeff.support hpne (fun U ↦ U.toList.length)
  have hlen : U₀.toList.length = maxLen p := hU₀_eq.symm
  intro h0
  have hcoeff := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff U₀) h0
  rw [homogLen, filterWords_coeff, ite_eq_left hlen, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  exact Finsupp.mem_support_iff.mp hU₀ hcoeff

private lemma homogLen_mul_top {d₁ d₂ : ℕ} {p q : MonoidAlgebra K (FreeMonoid Bool)}
    (hp : maxLen p ≤ d₁) (hq : maxLen q ≤ d₂) :
    homogLen (d₁ + d₂) (p * q) = homogLen d₁ p * homogLen d₂ q := by
  classical
  ext W
  rw [homogLen, filterWords_coeff]
  by_cases hW : W.toList.length = d₁ + d₂
  · rw [ite_eq_left hW, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hsub_p : (homogLen d₁ p).coeff.support ⊆ p.coeff.support := fun U hU ↦
      (filterWords_support _ hU).1
    have hsub_q : (homogLen d₂ q).coeff.support ⊆ q.coeff.support := fun V hV ↦
      (filterWords_support _ hV).1
    have h1 : ∀ U ∈ p.coeff.support,
        (∑ V ∈ (homogLen d₂ q).coeff.support,
          if U * V = W then (homogLen d₁ p).coeff U * (homogLen d₂ q).coeff V else 0) =
        ∑ V ∈ q.coeff.support,
          if U * V = W then (homogLen d₁ p).coeff U * (homogLen d₂ q).coeff V else 0 := by
      intro U _
      refine Finset.sum_subset hsub_q fun V _ hV ↦ ?_
      rw [Finsupp.notMem_support_iff] at hV
      simp [hV]
    have hinner : ∀ U ∈ p.coeff.support,
        (∑ V ∈ q.coeff.support, if U * V = W then p.coeff U * q.coeff V else 0) =
        ∑ V ∈ (homogLen d₂ q).coeff.support,
          if U * V = W then (homogLen d₁ p).coeff U * (homogLen d₂ q).coeff V else 0 := by
      intro U hU
      rw [h1 U hU]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      split_ifs with hUV
      · have hUle : U.toList.length ≤ d₁ := le_trans (length_le_maxLen hU) hp
        have hVle : V.toList.length ≤ d₂ := le_trans (length_le_maxLen hV) hq
        have hsum : U.toList.length + V.toList.length = d₁ + d₂ := by
          rw [← List.length_append, ← FreeMonoid.toList_mul, hUV, hW]
        have hUd : U.toList.length = d₁ := by omega
        have hVd : V.toList.length = d₂ := by omega
        simp [homogLen, filterWords_coeff, hUd, hVd]
      · rfl
    rw [Finset.sum_congr rfl hinner]
    refine (Finset.sum_subset hsub_p fun U _ hU ↦ ?_).symm
    rw [Finsupp.notMem_support_iff] at hU
    apply Finset.sum_eq_zero
    intro V _
    simp [hU]
  · rw [ite_eq_right hW]
    symm
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro U hU
    apply Finset.sum_eq_zero
    intro V hV
    rw [ite_eq_right_iff]
    intro hUV
    exfalso
    have hUeq := (filterWords_support _ hU).2
    have hVeq := (filterWords_support _ hV).2
    apply hW
    rw [← hUV, FreeMonoid.toList_mul, List.length_append, hUeq, hVeq]

private lemma homogLen_mul_lt {P Q : MonoidAlgebra K (FreeMonoid Bool)} {M : ℕ}
    (hlt : maxLen P + maxLen Q < M) : homogLen M (P * Q) = 0 := by
  refine homogLen_eq_zero_of_maxLen_lt ?_
  rw [maxLen, Finset.sup_lt_iff (by change 0 < M; omega)]
  intro W hW
  obtain ⟨U, hU, V, hV, rfl⟩ := support_mul_exists hW
  have := length_le_maxLen hU
  have := length_le_maxLen hV
  simp only [FreeMonoid.toList_mul, List.length_append]
  omega

private lemma maxLen_sub_lt {A B : MonoidAlgebra K (FreeMonoid Bool)}
    (hpos : 0 < maxLen A)
    (htop : homogLen (maxLen A) A = homogLen (maxLen A) B) (hB : maxLen B ≤ maxLen A) :
    maxLen (A - B) < maxLen A := by
  by_cases h0 : A - B = 0
  · rw [h0]; simpa [maxLen] using hpos
  · rw [maxLen, Finset.sup_lt_iff hpos]
    intro U hU
    have hle : U.toList.length ≤ maxLen A := by
      rcases support_sub_subset hU with hUA | hUB
      · exact length_le_maxLen hUA
      · exact le_trans (length_le_maxLen hUB) hB
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcoeff := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff U) htop
    simp only [homogLen, filterWords_coeff, ite_eq_left heq] at hcoeff
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff,
      sub_self] at hU
    exact hU rfl

private lemma coeff_mul_of_homog {P Q : MonoidAlgebra K (FreeMonoid Bool)} {m n : ℕ}
    (hP : ∀ U ∈ P.coeff.support, U.toList.length = m)
    (_hQ : ∀ V ∈ Q.coeff.support, V.toList.length = n)
    {U V : FreeMonoid Bool} (hU : U.toList.length = m) (_hV : V.toList.length = n) :
    (P * Q).coeff (U * V) = P.coeff U * Q.coeff V := by
  classical
  have htake_eq : ∀ {U' V' : FreeMonoid Bool}, U' ∈ P.coeff.support → U' * V' = U * V → U' = U := by
    intro U' V' hU' hmul
    have hlist := congrArg FreeMonoid.toList hmul
    simp only [FreeMonoid.toList_mul] at hlist
    have htake := congrArg (List.take m) hlist
    rw [List.take_append_of_le_length (le_of_eq (hP U' hU').symm),
      List.take_append_of_le_length (le_of_eq hU.symm),
      List.take_of_length_le (le_of_eq (hP U' hU')),
      List.take_of_length_le (le_of_eq hU)] at htake
    exact FreeMonoid.ext_iff.mpr htake
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  by_cases hUP : U ∈ P.coeff.support
  · rw [Finset.sum_eq_single U]
    · by_cases hVQ : V ∈ Q.coeff.support
      · rw [Finset.sum_eq_single V]
        · simp
        · intro V' _ hV'V
          rw [ite_eq_right_iff]
          exact fun hmul ↦ absurd (mul_left_cancel hmul) hV'V
        · intro hnot; exact False.elim (hnot hVQ)
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff.mp hVQ, mul_zero]
        · intro V' hV'
          rw [ite_eq_right_iff]
          exact fun hmul ↦ absurd (mul_left_cancel hmul ▸ hV') hVQ
    · intro U' hU' hU'U
      apply Finset.sum_eq_zero; intro V' _
      rw [ite_eq_right_iff]
      exact fun hmul ↦ absurd (htake_eq hU' hmul) hU'U
    · intro hnot; exact False.elim (hnot hUP)
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff.mp hUP, zero_mul]
    · intro U' hU'
      apply Finset.sum_eq_zero; intro V' _
      rw [ite_eq_right_iff]
      exact fun hmul ↦ absurd (htake_eq hU' hmul ▸ hU') hUP

private lemma homog_factorization {C D E F : MonoidAlgebra K (FreeMonoid Bool)}
    {a b d : ℕ} (hd : 1 ≤ d)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0) (hE_ne : E ≠ 0)
    (hC_len : ∀ U ∈ C.coeff.support, U.toList.length = a + d)
    (hD_len : ∀ V ∈ D.coeff.support, V.toList.length = b)
    (hE_len : ∀ U ∈ E.coeff.support, U.toList.length = a)
    (hF_len : ∀ V ∈ F.coeff.support, V.toList.length = b + d)
    (hC_last : ∀ U ∈ C.coeff.support, U.toList.getLast? = some false)
    (hF_head : ∀ V ∈ F.coeff.support, V.toList.head? = some false)
    (heq : C * D = E * F) :
    ∃ H : MonoidAlgebra K (FreeMonoid Bool),
      H ≠ 0 ∧
      (∀ W ∈ H.coeff.support, W.toList.length = d ∧
        W.toList.head? = some false ∧ W.toList.getLast? = some false) ∧
      C = E * H ∧ F = H * D := by
  classical
  obtain ⟨U₀, hU₀⟩ := support_nonempty hE_ne
  obtain ⟨V₀, hV₀⟩ := support_nonempty hD_ne
  have hEU₀ : E.coeff U₀ ≠ 0 := Finsupp.mem_support_iff.mp hU₀
  have hDV₀ : D.coeff V₀ ≠ 0 := Finsupp.mem_support_iff.mp hV₀
  have hU₀len : U₀.toList.length = a := hE_len U₀ hU₀
  have hV₀len : V₀.toList.length = b := hD_len V₀ hV₀
  let S_W : Finset (FreeMonoid Bool) :=
    C.coeff.support.image (fun X ↦ FreeMonoid.ofList (X.toList.drop a)) ∪
    F.coeff.support.image (fun Y ↦ FreeMonoid.ofList (Y.toList.take d))
  let H : MonoidAlgebra K (FreeMonoid Bool) :=
    ∑ W ∈ S_W, MonoidAlgebra.single W ((D.coeff V₀)⁻¹ * F.coeff (W * V₀))
  have hS_W_len : ∀ W ∈ S_W, W.toList.length = d := by
    intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp h1
      have hXlen := hC_len X hX
      simp [List.length_drop, hXlen]
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h2
      have hYlen := hF_len Y hY
      simp only [List.length_take, hYlen]
      omega
  have hH_coeff : ∀ W : FreeMonoid Bool, W.toList.length = d →
      H.coeff W = (D.coeff V₀)⁻¹ * F.coeff (W * V₀) := by
    intro W hW
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hWS : W ∈ S_W
    · rw [Finset.sum_eq_single W]
      · simp
      · intro W' _ hW'W; simp [hW'W.symm]
      · intro hnot; exact False.elim (hnot hWS)
    · rw [Finset.sum_eq_zero]
      · have hnotF : W * V₀ ∉ F.coeff.support := by
          intro hmem
          apply hWS
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W * V₀, hmem, ?_⟩)
          apply FreeMonoid.ext_iff.mpr
          simp [FreeMonoid.toList_mul, List.take_append_of_le_length (le_of_eq hW.symm), hW]
        rw [Finsupp.notMem_support_iff.mp hnotF, mul_zero]
      · intro W' hW'
        have hW'W : W' ≠ W := fun h ↦ hWS (h ▸ hW')
        simp [hW'W.symm]
  have hH_len : ∀ W ∈ H.coeff.support, W.toList.length = d := by
    intro W hW
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hW
    by_contra hne
    apply hW
    apply Finset.sum_eq_zero
    intro W' hW'
    have hW'W : W' ≠ W := fun h ↦ hne (h ▸ hS_W_len W' hW')
    simp [hW'W.symm]
  have hcoeff_id : ∀ U W V : FreeMonoid Bool,
      U.toList.length = a → W.toList.length = d → V.toList.length = b →
      C.coeff (U * W) * D.coeff V = E.coeff U * F.coeff (W * V) := by
    intro U W V hU hW hV
    have h1 := coeff_mul_of_homog hC_len hD_len
      (show (U * W).toList.length = a + d by simp [FreeMonoid.toList_mul, hU, hW]) hV
    have h2 := coeff_mul_of_homog hE_len hF_len hU
      (show (W * V).toList.length = b + d by simp [FreeMonoid.toList_mul, hW, hV]; omega)
    rw [← h1, ← h2, mul_assoc, heq]
  have hCEH : C = E * H := by
    ext X
    by_cases hX : X.toList.length = a + d
    · let U := FreeMonoid.ofList (X.toList.take a)
      let W := FreeMonoid.ofList (X.toList.drop a)
      have hUlen : U.toList.length = a := by simp [U, List.length_take, hX]
      have hWlen : W.toList.length = d := by simp [W, List.length_drop, hX]
      have hXeq : U * W = X := FreeMonoid.ext_iff.mpr (by simp [U, W])
      rw [← hXeq, coeff_mul_of_homog hE_len hH_len hUlen hWlen, hH_coeff W hWlen]
      have hid := hcoeff_id U W V₀ hUlen hWlen hV₀len
      calc
        C.coeff (U * W) = (C.coeff (U * W) * D.coeff V₀) * (D.coeff V₀)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hDV₀, mul_one]
        _ = (E.coeff U * F.coeff (W * V₀)) * (D.coeff V₀)⁻¹ := by rw [hid]
        _ = E.coeff U * ((D.coeff V₀)⁻¹ * F.coeff (W * V₀)) := by ring
    · have hC0 : C.coeff X = 0 := by
        by_contra h0
        exact hX (hC_len X (Finsupp.mem_support_iff.mpr h0))
      have hEH0 : (E * H).coeff X = 0 := by
        by_contra h0
        obtain ⟨U, hU, W, hW, hUW⟩ := support_mul_exists (Finsupp.mem_support_iff.mpr h0)
        apply hX
        rw [← hUW, FreeMonoid.toList_mul, List.length_append, hE_len U hU, hH_len W hW]
      rw [hC0, hEH0]
  have hH_ne : H ≠ 0 := by
    intro hH0
    rw [hH0, mul_zero] at hCEH
    exact hC_ne hCEH
  have hFHD : F = H * D := by
    have hmul0 : E * (H * D - F) = 0 := by
      rw [mul_sub, ← mul_assoc, ← hCEH, heq, sub_self]
    by_contra hne
    exact monoidAlgebra_mul_ne_zero hE_ne (sub_ne_zero.mpr (Ne.symm hne)) hmul0
  refine ⟨H, hH_ne, fun W hW ↦ ⟨hH_len W hW, ?_, ?_⟩, hCEH, hFHD⟩
  · have hWlen := hH_len W hW
    rw [Finsupp.mem_support_iff, hH_coeff W hWlen] at hW
    have hF0 : F.coeff (W * V₀) ≠ 0 := right_ne_zero_of_mul hW
    have hFmem : W * V₀ ∈ F.coeff.support := Finsupp.mem_support_iff.mpr hF0
    have hWne : W.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
    cases hWl : W.toList with
    | nil => exact absurd hWl hWne
    | cons c l =>
      have hFh := hF_head (W * V₀) hFmem
      simpa [FreeMonoid.toList_mul, hWl] using hFh
  · have hWlen := hH_len W hW
    have hHW0 : H.coeff W ≠ 0 := Finsupp.mem_support_iff.mp hW
    have hC0 : C.coeff (U₀ * W) ≠ 0 := by
      rw [hCEH, coeff_mul_of_homog hE_len hH_len hU₀len hWlen]
      exact mul_ne_zero hEU₀ hHW0
    have hCmem : U₀ * W ∈ C.coeff.support := Finsupp.mem_support_iff.mpr hC0
    have hWne : W.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hClast := hC_last (U₀ * W) hCmem
    rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hWne] at hClast
    exact hClast

private lemma exists_word_of_mul_ne_zero_head_last
    {P Q : MonoidAlgebra K (FreeMonoid Bool)} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPlen : ∀ U ∈ P.coeff.support, 1 ≤ U.toList.length)
    (hQlen : ∀ V ∈ Q.coeff.support, 1 ≤ V.toList.length)
    (hPend : ∀ U ∈ P.coeff.support, U.toList.getLast? = some true)
    (hQstart : ∀ V ∈ Q.coeff.support, V.toList.head? = some true)
    {n : ℕ} (hPlen_eq : ∀ U ∈ P.coeff.support, U.toList.length = n) :
    ∃ W ∈ (P * Q).coeff.support,
      W.toList.length ≥ n + 1 ∧ W.toList[n - 1]? = some true ∧ W.toList[n]? = some true := by
  have hPQ : P * Q ≠ 0 := monoidAlgebra_mul_ne_zero hP hQ
  obtain ⟨W, hW⟩ := support_nonempty hPQ
  obtain ⟨U, hU, V, hV, rfl⟩ := support_mul_exists hW
  have hUlen := hPlen_eq U hU
  have hUge := hPlen U hU
  have hVge := hQlen V hV
  refine ⟨U * V, hW, ?_, ?_, ?_⟩
  · simp [FreeMonoid.toList_mul, hUlen]; omega
  · have hlast := hPend U hU
    rw [List.getLast?_eq_getElem?, hUlen] at hlast
    rw [FreeMonoid.toList_mul, List.getElem?_append_left (by omega)]
    exact hlast
  · have hhead := hQstart V hV
    have hVne : V.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
    cases hVl : V.toList with
    | nil => exact absurd hVl hVne
    | cons b l =>
      simp only [hVl, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [FreeMonoid.toList_mul, List.getElem?_append_right (by omega), hUlen, Nat.sub_self, hVl]
      simp

private lemma eq_one_yy_impossible :
    ∀ N : ℕ, ∀ A B f h : MonoidAlgebra K (FreeMonoid Bool),
      maxLen A + maxLen B ≤ N →
      f ≠ 0 → h ≠ 0 →
      (∀ U ∈ A.coeff.support, U.toList.head? = some true ∧ U.toList.getLast? = some false) →
      (∀ V ∈ B.coeff.support, V.toList.head? = some false ∧ V.toList.getLast? = some true) →
      (∀ U ∈ f.coeff.support, U.toList.head? = some true ∧ U.toList.getLast? = some true) →
      (∀ V ∈ h.coeff.support, V.toList.head? = some true ∧ V.toList.getLast? = some true) →
      A * h + f * B + f * h + f + h = 0 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A B f h hN hf_ne hh_ne hA_sup hB_sup hf_sup hh_sup heq
    have hf_len1 : ∀ U ∈ f.coeff.support, 1 ≤ U.toList.length := fun U hU ↦ by
      cases hUl : U.toList with
      | nil => have := (hf_sup U hU).1; simp [hUl] at this
      | cons _ _ => simp
    have hh_len1 : ∀ V ∈ h.coeff.support, 1 ≤ V.toList.length := fun V hV ↦ by
      cases hVl : V.toList with
      | nil => have := (hh_sup V hV).1; simp [hVl] at this
      | cons _ _ => simp
    have hf_pos : 1 ≤ maxLen f := by
      obtain ⟨U, hU⟩ := support_nonempty hf_ne
      exact le_trans (hf_len1 U hU) (length_le_maxLen hU)
    have hh_pos : 1 ≤ maxLen h := by
      obtain ⟨V, hV⟩ := support_nonempty hh_ne
      exact le_trans (hh_len1 V hV) (length_le_maxLen hV)
    let Mf := maxLen f
    let Mh := maxLen h
    let MA := maxLen A
    let MB := maxLen B
    have hf_top : homogLen Mf f ≠ 0 := homogLen_maxLen_ne_zero hf_ne
    have hh_top : homogLen Mh h ≠ 0 := homogLen_maxLen_ne_zero hh_ne
    have h_homog : ∀ M, Mf + Mh ≤ M →
        homogLen M (A * h) + homogLen M (f * B) + homogLen M (f * h) = 0 := by
      intro M hM
      have h0 := congrArg (homogLen M) heq
      rw [homogLen_add, homogLen_add, homogLen_add, homogLen_add, homogLen_zero] at h0
      have hf0 : homogLen M f = 0 := homogLen_eq_zero_of_maxLen_lt (by dsimp [Mf] at *; omega)
      have hh0 : homogLen M h = 0 := homogLen_eq_zero_of_maxLen_lt (by dsimp [Mh] at *; omega)
      rwa [hf0, hh0, add_zero, add_zero] at h0
    have hBh_ne : homogLen Mh B + homogLen Mh h ≠ 0 := fun hsum0 ↦ by
      obtain ⟨V, hV⟩ := support_nonempty hh_top
      have hBV0 : (homogLen Mh B).coeff V = 0 := by
        by_contra hBne
        have h1 := (hh_sup V (filterWords_support _ hV).1).1
        have h2 := (hB_sup V (filterWords_support _ (Finsupp.mem_support_iff.mpr hBne)).1).1
        rw [h1] at h2; simp at h2
      have hc := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff V) hsum0
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hBV0, zero_add,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact Finsupp.mem_support_iff.mp hV hc
    have hAf_ne : homogLen Mf A + homogLen Mf f ≠ 0 := fun hsum0 ↦ by
      obtain ⟨U, hU⟩ := support_nonempty hf_top
      have hAU0 : (homogLen Mf A).coeff U = 0 := by
        by_contra hAne
        have h1 := (hf_sup U (filterWords_support _ hU).1).2
        have h2 := (hA_sup U (filterWords_support _ (Finsupp.mem_support_iff.mpr hAne)).1).2
        rw [h1] at h2; simp at h2
      have hc := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff U) hsum0
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hAU0, zero_add,
        MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact Finsupp.mem_support_iff.mp hU hc
    have hA_ne : A ≠ 0 := by
      intro hA0
      have heq' : f * (B + h) + f + h = 0 := by
        rw [hA0, zero_mul, zero_add] at heq; simpa [mul_add, add_assoc] using heq
      have hBh0 : B + h ≠ 0 := fun h0 ↦ by
        obtain ⟨V, hV⟩ := support_nonempty hh_ne
        have hBV0 : B.coeff V = 0 := by
          by_contra hBne
          have h1 := (hh_sup V hV).1
          have h2 := (hB_sup V (Finsupp.mem_support_iff.mpr hBne)).1
          exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
        have hc := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff V) h0
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hBV0, zero_add,
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        exact Finsupp.mem_support_iff.mp hV hc
      have hMh_le : Mh ≤ maxLen (B + h) := by
        obtain ⟨V, hV⟩ := support_nonempty hh_top
        have hVlen := (filterWords_support _ hV).2
        have hBV0 : B.coeff V = 0 := by
          by_contra hBne
          have h1 := (hh_sup V (filterWords_support _ hV).1).1
          have h2 := (hB_sup V (Finsupp.mem_support_iff.mpr hBne)).1
          exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
        have hVmem : V ∈ (B + h).coeff.support := by
          rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply, hBV0, zero_add]
          exact Finsupp.mem_support_iff.mp (filterWords_support _ hV).1
        exact hVlen ▸ length_le_maxLen hVmem
      have h0 := congrArg (homogLen (Mf + maxLen (B + h))) heq'
      have hf0 : homogLen (Mf + maxLen (B + h)) f = 0 :=
        homogLen_eq_zero_of_maxLen_lt (by dsimp [Mf, Mh] at *; omega)
      have hh0 : homogLen (Mf + maxLen (B + h)) h = 0 :=
        homogLen_eq_zero_of_maxLen_lt (by dsimp [Mf, Mh] at *; omega)
      rw [homogLen_add, homogLen_add, homogLen_zero,
        homogLen_mul_top (p := f) (q := B + h) le_rfl le_rfl,
        hf0, hh0, add_zero, add_zero] at h0
      exact monoidAlgebra_mul_ne_zero hf_top (homogLen_maxLen_ne_zero hBh0) h0
    have hB_ne : B ≠ 0 := by
      intro hB0
      have heq' : (A + f) * h + f + h = 0 := by
        rw [hB0, mul_zero, add_zero] at heq; simpa [add_mul, add_assoc] using heq
      have hAf0 : A + f ≠ 0 := fun h0 ↦ by
        obtain ⟨U, hU⟩ := support_nonempty hf_ne
        have hAU0 : A.coeff U = 0 := by
          by_contra hAne
          have h1 := (hf_sup U hU).2
          have h2 := (hA_sup U (Finsupp.mem_support_iff.mpr hAne)).2
          exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
        have hc := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff U) h0
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hAU0, zero_add,
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
        exact Finsupp.mem_support_iff.mp hU hc
      have hMf_le : Mf ≤ maxLen (A + f) := by
        obtain ⟨U, hU⟩ := support_nonempty hf_top
        have hUlen := (filterWords_support _ hU).2
        have hAU0 : A.coeff U = 0 := by
          by_contra hAne
          have h1 := (hf_sup U (filterWords_support _ hU).1).2
          have h2 := (hA_sup U (Finsupp.mem_support_iff.mpr hAne)).2
          exact Bool.noConfusion (Option.some.inj (h1.symm.trans h2))
        have hUmem : U ∈ (A + f).coeff.support := by
          rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply, hAU0, zero_add]
          exact Finsupp.mem_support_iff.mp (filterWords_support _ hU).1
        exact hUlen ▸ length_le_maxLen hUmem
      have h0 := congrArg (homogLen (maxLen (A + f) + Mh)) heq'
      have hf0 : homogLen (maxLen (A + f) + Mh) f = 0 :=
        homogLen_eq_zero_of_maxLen_lt (by dsimp [Mf, Mh] at *; omega)
      have hh0 : homogLen (maxLen (A + f) + Mh) h = 0 :=
        homogLen_eq_zero_of_maxLen_lt (by dsimp [Mf, Mh] at *; omega)
      rw [homogLen_add, homogLen_add, homogLen_zero,
        homogLen_mul_top (p := A + f) (q := h) le_rfl le_rfl,
        hf0, hh0, add_zero, add_zero] at h0
      exact monoidAlgebra_mul_ne_zero (homogLen_maxLen_ne_zero hAf0) hh_top h0
    have hA_top : homogLen MA A ≠ 0 := homogLen_maxLen_ne_zero hA_ne
    have hB_top : homogLen MB B ≠ 0 := homogLen_maxLen_ne_zero hB_ne
    have hMA_gt : Mf < MA := by
      by_contra hle
      have hMAle : MA ≤ Mf := Nat.le_of_not_lt hle
      rcases lt_trichotomy MB Mh with hBlt | hBeq | hBgt
      · have hM := h_homog (Mf + Mh) le_rfl
        have hfb0 : homogLen (Mf + Mh) (f * B) = 0 :=
          homogLen_mul_lt (by dsimp [Mf, Mh, MB] at *; omega)
        rw [homogLen_mul_top (p := A) (q := h) hMAle le_rfl, hfb0, add_zero,
          homogLen_mul_top (p := f) (q := h) le_rfl le_rfl, ← add_mul] at hM
        exact monoidAlgebra_mul_ne_zero hAf_ne hh_top hM
      · have hM := h_homog (Mf + Mh) le_rfl
        rw [homogLen_mul_top (p := f) (q := B) le_rfl (le_of_eq hBeq),
          homogLen_mul_top (p := f) (q := h) le_rfl le_rfl] at hM
        by_cases hMAeq : MA = Mf
        · rw [homogLen_mul_top (p := A) (q := h) (le_of_eq hMAeq) le_rfl] at hM
          obtain ⟨W, hW, _, hWm1, hWm⟩ := exists_word_of_mul_ne_zero_head_last hf_top hh_top
            (fun U hU ↦ hf_len1 U (filterWords_support _ hU).1)
            (fun V hV ↦ hh_len1 V (filterWords_support _ hV).1)
            (fun U hU ↦ (hf_sup U (filterWords_support _ hU).1).2)
            (fun V hV ↦ (hh_sup V (filterWords_support _ hV).1).1)
            (fun U hU ↦ (filterWords_support _ hU).2)
          have hcoeff := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff W) hM
          have hAh0 : (homogLen Mf A * homogLen Mh h).coeff W = 0 := by
            by_contra hne0
            obtain ⟨U, hU, V, _, hUV⟩ := support_mul_exists (Finsupp.mem_support_iff.mpr hne0)
            have hUlen := (filterWords_support _ hU).2
            have hUlast := (hA_sup U (filterWords_support _ hU).1).2
            rw [List.getLast?_eq_getElem?, hUlen] at hUlast
            have hW1 : W.toList[Mf - 1]? = some false := by
              rw [← hUV, FreeMonoid.toList_mul, List.getElem?_append_left (by omega)]
              exact hUlast
            rw [hWm1] at hW1; simp at hW1
          have hfB0 : (homogLen Mf f * homogLen Mh B).coeff W = 0 := by
            by_contra hne0
            obtain ⟨U, hU, V, hV, hUV⟩ := support_mul_exists (Finsupp.mem_support_iff.mpr hne0)
            have hUlen := (filterWords_support _ hU).2
            have hVhd := (hB_sup V (filterWords_support _ hV).1).1
            have hVlen := (filterWords_support _ hV).2
            have hVne : V.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
            cases hVl : V.toList with
            | nil => exact absurd hVl hVne
            | cons b l =>
              simp only [hVl, List.head?_cons, Option.some.injEq] at hVhd; subst hVhd
              have hW2 : W.toList[Mf]? = some false := by
                rw [← hUV, FreeMonoid.toList_mul, List.getElem?_append_right (by omega), hUlen,
                  Nat.sub_self, hVl]; simp
              rw [hWm] at hW2; simp at hW2
          rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, hAh0, hfB0, zero_add, zero_add, MonoidAlgebra.coeff_zero,
            Finsupp.zero_apply] at hcoeff
          exact Finsupp.mem_support_iff.mp hW hcoeff
        · have hAh0 : homogLen (Mf + Mh) (A * h) = 0 :=
            homogLen_mul_lt (by dsimp [MA, Mf, Mh] at *; omega)
          rw [hAh0, zero_add, ← mul_add] at hM
          exact monoidAlgebra_mul_ne_zero hf_top hBh_ne hM
      · have hM := h_homog (Mf + MB) (by dsimp [Mf, Mh, MB] at *; omega)
        have hAh0 : homogLen (Mf + MB) (A * h) = 0 :=
          homogLen_mul_lt (by dsimp [MA, MB, Mf, Mh] at *; omega)
        have hfh0 : homogLen (Mf + MB) (f * h) = 0 :=
          homogLen_mul_lt (by dsimp [Mf, MB, Mh] at *; omega)
        rw [hAh0, hfh0, zero_add, add_zero, homogLen_mul_top (p := f) (q := B) le_rfl le_rfl] at hM
        exact monoidAlgebra_mul_ne_zero hf_top hB_top hM
    have hMB_gt : Mh < MB := by
      by_contra hle
      have hMBle : MB ≤ Mh := Nat.le_of_not_lt hle
      have hM := h_homog (MA + Mh) (by dsimp [MA, Mf, Mh] at *; omega)
      have hfB0 : homogLen (MA + Mh) (f * B) = 0 :=
        homogLen_mul_lt (by dsimp [MA, MB, Mf, Mh] at *; omega)
      have hfh0 : homogLen (MA + Mh) (f * h) = 0 :=
        homogLen_mul_lt (by dsimp [MA, Mf, Mh] at *; omega)
      rw [homogLen_mul_top (p := A) (q := h) le_rfl le_rfl, hfB0, hfh0, add_zero, add_zero] at hM
      exact monoidAlgebra_mul_ne_zero hA_top hh_top hM
    rcases lt_trichotomy (MA + Mh) (Mf + MB) with hlt | heqdeg | hgt
    · have hM := h_homog (Mf + MB) (by dsimp [Mf, Mh, MB] at *; omega)
      have hAh0 : homogLen (Mf + MB) (A * h) = 0 :=
        homogLen_mul_lt (by dsimp [MA, MB, Mf, Mh] at *; omega)
      have hfh0 : homogLen (Mf + MB) (f * h) = 0 :=
        homogLen_mul_lt (by dsimp [Mf, MB, Mh] at *; omega)
      rw [hAh0, hfh0, zero_add, add_zero, homogLen_mul_top (p := f) (q := B) le_rfl le_rfl] at hM
      exact monoidAlgebra_mul_ne_zero hf_top hB_top hM
    · have hM := h_homog (MA + Mh) (by dsimp [MA, Mf, Mh] at *; omega)
      have hfh0 : homogLen (MA + Mh) (f * h) = 0 :=
        homogLen_mul_lt (by dsimp [MA, Mf, Mh] at *; omega)
      rw [homogLen_mul_top (p := A) (q := h) le_rfl le_rfl,
        show MA + Mh = Mf + MB from heqdeg,
        homogLen_mul_top (p := f) (q := B) le_rfl le_rfl,
        ← show MA + Mh = Mf + MB from heqdeg, hfh0, add_zero] at hM
      have hprod_eq : homogLen MA A * homogLen Mh h = homogLen Mf f * (-homogLen MB B) := by
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left hM
      let d := MA - Mf
      have hd : 1 ≤ d := by dsimp [d]; omega
      have hMA_eq : MA = Mf + d := by dsimp [d]; omega
      have hMB_eq : MB = Mh + d := by dsimp [d]; omega
      have hnegB_ne : -homogLen MB B ≠ 0 := neg_ne_zero.mpr hB_top
      obtain ⟨H, hH_ne, hH_sup, hA_fac, hB_fac⟩ := homog_factorization hd hA_top hh_top hf_top
        (fun U hU ↦ (filterWords_support _ hU).2.trans hMA_eq)
        (fun V hV ↦ (filterWords_support _ hV).2)
        (fun U hU ↦ (filterWords_support _ hU).2)
        (fun V hV ↦ by
          have hV' : V ∈ (homogLen MB B).coeff.support := by simpa using hV
          exact (filterWords_support _ hV').2.trans hMB_eq)
        (fun U hU ↦ (hA_sup U (filterWords_support _ hU).1).2)
        (fun V hV ↦ by
          have hV' : V ∈ (homogLen MB B).coeff.support := by simpa using hV
          exact (hB_sup V (filterWords_support _ hV').1).1)
        hprod_eq
      let A' := A - f * H
      let B' := B + H * h
      have hH_max : maxLen H ≤ d := by
        rw [maxLen, Finset.sup_le_iff]
        intro W hW
        exact le_of_eq (hH_sup W hW).1
      have hH_homog : homogLen d H = H :=
        filterWords_of_mem fun W hW ↦ (hH_sup W hW).1
      have hA'_sup : ∀ U ∈ A'.coeff.support,
          U.toList.head? = some true ∧ U.toList.getLast? = some false := by
        intro U hU
        rcases support_sub_subset hU with hUA | hUfH
        · exact hA_sup U hUA
        · obtain ⟨U₁, hU₁, W, hW, rfl⟩ := support_mul_exists hUfH
          have hU₁ne : U₁.toList ≠ [] := List.ne_nil_of_length_pos (hf_len1 U₁ hU₁)
          have hWne : W.toList ≠ [] := List.ne_nil_of_length_pos (by have := (hH_sup W hW).1; omega)
          refine ⟨?_, ?_⟩
          · rw [FreeMonoid.toList_mul, List.head?_append_of_ne_nil _ hU₁ne]; exact (hf_sup U₁ hU₁).1
          · rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hWne]
            exact (hH_sup W hW).2.2
      have hB'_sup : ∀ V ∈ B'.coeff.support,
          V.toList.head? = some false ∧ V.toList.getLast? = some true := by
        intro V hV
        rcases support_add_subset hV with hVB | hHHh
        · exact hB_sup V hVB
        · obtain ⟨W, hW, V₁, hV₁, rfl⟩ := support_mul_exists hHHh
          have hWne : W.toList ≠ [] := List.ne_nil_of_length_pos (by have := (hH_sup W hW).1; omega)
          have hV₁ne : V₁.toList ≠ [] := List.ne_nil_of_length_pos (hh_len1 V₁ hV₁)
          refine ⟨?_, ?_⟩
          · rw [FreeMonoid.toList_mul, List.head?_append_of_ne_nil _ hWne]
            exact (hH_sup W hW).2.1
          · rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hV₁ne]
            exact (hh_sup V₁ hV₁).2
      have hA'_top : homogLen MA A = homogLen MA (f * H) := by
        rw [hMA_eq, homogLen_mul_top le_rfl hH_max, hH_homog, ← hMA_eq, ← hA_fac]
      have hA'_maxLen : maxLen (f * H) ≤ MA := by
        rw [maxLen, Finset.sup_le_iff]
        intro U hU
        obtain ⟨U₁, hU₁, W, hW, rfl⟩ := support_mul_exists hU
        have := length_le_maxLen hU₁
        have := (hH_sup W hW).1
        simp only [FreeMonoid.toList_mul, List.length_append]
        change U₁.toList.length + W.toList.length ≤ MA
        omega
      have hB'_top : homogLen MB B = homogLen MB (-(H * h)) := by
        conv_rhs =>
          rw [homogLen_neg, hMB_eq, add_comm Mh d, homogLen_mul_top hH_max le_rfl,
            hH_homog, ← hB_fac, neg_neg]
      have hB'_maxLen : maxLen (-(H * h)) ≤ MB := by
        rw [maxLen, Finset.sup_le_iff]
        intro V hV
        have hV' : V ∈ (H * h).coeff.support := by simpa using hV
        obtain ⟨W, hW, V₁, hV₁, rfl⟩ := support_mul_exists hV'
        have := (hH_sup W hW).1
        have := length_le_maxLen hV₁
        simp only [FreeMonoid.toList_mul, List.length_append]
        change W.toList.length + V₁.toList.length ≤ MB
        omega
      have hA'_lt : maxLen A' < MA := maxLen_sub_lt (by omega) hA'_top hA'_maxLen
      have hB'_lt : maxLen B' < MB := by
        have hsub : B - (-(H * h)) = B' := by simp [B']
        rw [← hsub]
        exact maxLen_sub_lt (by omega) hB'_top hB'_maxLen
      have heq' : A' * h + f * B' + f * h + f + h = 0 := by
        dsimp [A', B']
        calc
          (A - f * H) * h + f * (B + H * h) + f * h + f + h
              = A * h + f * B + f * h + f + h := by noncomm_ring
          _ = 0 := heq
      exact ih (maxLen A' + maxLen B') (by omega) A' B' f h le_rfl hf_ne hh_ne hA'_sup hB'_sup
        hf_sup hh_sup heq'
    · have hM := h_homog (MA + Mh) (by dsimp [MA, Mf, Mh] at *; omega)
      have hfB0 : homogLen (MA + Mh) (f * B) = 0 :=
        homogLen_mul_lt (by dsimp [MA, MB, Mf, Mh] at *; omega)
      have hfh0 : homogLen (MA + Mh) (f * h) = 0 :=
        homogLen_mul_lt (by dsimp [MA, Mf, Mh] at *; omega)
      rw [homogLen_mul_top (p := A) (q := h) le_rfl le_rfl, hfB0, hfh0, add_zero, add_zero] at hM
      exact monoidAlgebra_mul_ne_zero hA_top hh_top hM

private lemma eq_zero_of_single_add_mul_eq_single
    {p q : MonoidAlgebra K (FreeMonoid Bool)}
    (hp : ∀ U ∈ p.coeff.support, 1 ≤ U.toList.length)
    (hq : ∀ V ∈ q.coeff.support, 1 ≤ V.toList.length)
    (hmul : (MonoidAlgebra.single 1 1 + p) * (MonoidAlgebra.single 1 1 + q) =
      MonoidAlgebra.single 1 1) :
    p = 0 ∧ q = 0 := by
  let P := MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K) + p
  let Q := MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K) + q
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff 1) h0
    have hp1 : p.coeff 1 = 0 := by
      by_contra hne
      have := hp 1 (Finsupp.mem_support_iff.mpr hne)
      simp at this
    simp [P, hp1] at h1
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff 1) h0
    have hq1 : q.coeff 1 = 0 := by
      by_contra hne
      have := hq 1 (Finsupp.mem_support_iff.mpr hne)
      simp at this
    simp [Q, hq1] at h1
  have hmaxP : maxLen P = 0 := by
    by_contra hpos
    have htop := homogLen_mul_top (p := P) (q := Q) le_rfl le_rfl
    rw [hmul] at htop
    have hzero : homogLen (maxLen P + maxLen Q)
        (MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K)) = 0 := by
      refine filterWords_disjoint fun U hU hlen ↦ ?_
      have hU1 : U = 1 := by
        rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hU
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at hU
        exact hU rfl
      subst hU1
      simp at hlen
      omega
    rw [hzero] at htop
    exact monoidAlgebra_mul_ne_zero (homogLen_maxLen_ne_zero hP0)
      (homogLen_maxLen_ne_zero hQ0) htop.symm
  have hp0 : p = 0 := by
    by_contra hpne
    obtain ⟨U, hU⟩ := support_nonempty hpne
    have hUlen := hp U hU
    have hU1 : U ≠ 1 := by
      intro rfl
      simp at hUlen
    have hUP : U ∈ P.coeff.support := by
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hU1, zero_add]
      exact Finsupp.mem_support_iff.mp hU
    have hle := length_le_maxLen hUP
    omega
  have hq0 : q = 0 := by
    rw [hp0, add_zero, MonoidAlgebra.one_def.symm, one_mul] at hmul
    simpa [MonoidAlgebra.one_def.symm] using hmul
  exact ⟨hp0, hq0⟩

private lemma decomp_four (p : MonoidAlgebra K (FreeMonoid Bool))
    (hp : ∀ U ∈ p.coeff.support, 1 ≤ U.toList.length) :
    p = filterWords (fun U ↦ U.toList.head? = some false ∧ U.toList.getLast? = some false) p +
        filterWords (fun U ↦ U.toList.head? = some false ∧ U.toList.getLast? = some true) p +
        filterWords (fun U ↦ U.toList.head? = some true ∧ U.toList.getLast? = some false) p +
        filterWords (fun U ↦ U.toList.head? = some true ∧ U.toList.getLast? = some true) p := by
  classical
  ext U
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, filterWords_coeff]
  by_cases hU : U ∈ p.coeff.support
  · have hne : U.toList ≠ [] := List.ne_nil_of_length_pos (hp U hU)
    cases h1 : U.toList.head? with
    | none => simp [List.head?_eq_none_iff.mp h1] at hne
    | some b1 =>
      cases h2 : U.toList.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp h2] at hne
      | some b2 => cases b1 <;> cases b2 <;> simp
  · rw [Finsupp.notMem_support_iff.mp hU]
    simp

private def blk (b1 b2 : Bool) (r : MonoidAlgebra K (FreeMonoid Bool)) :
    MonoidAlgebra K (FreeMonoid Bool) :=
  filterWords (fun W ↦ W.toList.head? = some b1 ∧ W.toList.getLast? = some b2) r

private lemma blk_add (b1 b2 : Bool) (r₁ r₂ : MonoidAlgebra K (FreeMonoid Bool)) :
    blk b1 b2 (r₁ + r₂) = blk b1 b2 r₁ + blk b1 b2 r₂ :=
  filterWords_add _ r₁ r₂

private lemma blk_support {b1 b2 : Bool} {r : MonoidAlgebra K (FreeMonoid Bool)}
    {W : FreeMonoid Bool} (hW : W ∈ (blk b1 b2 r).coeff.support) :
    W.toList.head? = some b1 ∧ W.toList.getLast? = some b2 :=
  (filterWords_support _ hW).2

private lemma blk_of_forall {P : MonoidAlgebra K (FreeMonoid Bool)} {b1 b2 c1 c2 : Bool}
    (hP : ∀ W ∈ P.coeff.support, W.toList.head? = some b1 ∧ W.toList.getLast? = some b2) :
    blk c1 c2 P = if b1 = c1 ∧ b2 = c2 then P else 0 := by
  split_ifs with hbc
  · rcases hbc with ⟨rfl, rfl⟩
    exact filterWords_of_mem hP
  · refine filterWords_disjoint fun W hW ⟨h1, h2⟩ ↦ hbc ?_
    have hPW := hP W hW
    exact ⟨Option.some.inj (hPW.1.symm.trans h1), Option.some.inj (hPW.2.symm.trans h2)⟩

private lemma mul_blk_support {X Y : MonoidAlgebra K (FreeMonoid Bool)} {a1 a2 b1 b2 : Bool}
    (hX : ∀ U ∈ X.coeff.support, U.toList.head? = some a1 ∧ U.toList.getLast? = some a2)
    (hY : ∀ V ∈ Y.coeff.support, V.toList.head? = some b1 ∧ V.toList.getLast? = some b2) :
    ∀ W ∈ (X * Y).coeff.support, W.toList.head? = some a1 ∧ W.toList.getLast? = some b2 := by
  intro W hW
  obtain ⟨U, hU, V, hV, rfl⟩ := support_mul_exists hW
  have hUne : U.toList ≠ [] := fun h ↦ by have := (hX U hU).1; simp [h] at this
  have hVne : V.toList ≠ [] := fun h ↦ by have := (hY V hV).2; simp [h] at this
  exact ⟨by rw [FreeMonoid.toList_mul, List.head?_append_of_ne_nil _ hUne]; exact (hX U hU).1,
    by rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hVne]; exact (hY V hV).2⟩

private lemma blk_blk_mul_eq {a1 a2 b1 b2 c1 c2 : Bool}
    (X Y : MonoidAlgebra K (FreeMonoid Bool)) :
    blk c1 c2 (blk a1 a2 X * blk b1 b2 Y) =
      if a1 = c1 ∧ b2 = c2 then blk a1 a2 X * blk b1 b2 Y else 0 :=
  blk_of_forall (mul_blk_support (fun _ h ↦ blk_support h) (fun _ h ↦ blk_support h))

private lemma one_add_blk_ne_zero {X : MonoidAlgebra K (FreeMonoid Bool)} {b1 b2 : Bool}
    (hX : ∀ W ∈ X.coeff.support, W.toList.head? = some b1 ∧ W.toList.getLast? = some b2) :
    MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K) + X ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun z : MonoidAlgebra K (FreeMonoid Bool) ↦ z.coeff 1) h0
  have hnot : (1 : FreeMonoid Bool) ∉ X.coeff.support := fun h ↦ by
    have := (hX 1 h).1; simp at this
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hnot, add_zero,
    MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero h1

private lemma redMul_decomp_four {p q : MonoidAlgebra K (FreeMonoid Bool)}
    (hp : ∀ U ∈ p.coeff.support, 1 ≤ U.toList.length)
    (hq : ∀ V ∈ q.coeff.support, 1 ≤ V.toList.length) :
    redMul p q =
      (blk false false p * blk true false q + blk false false p * blk true true q) +
      (blk false true p * blk false false q + blk false true p * blk false true q +
        blk false true p * blk true false q + blk false true p * blk true true q) +
      (blk true false p * blk true false q + blk true false p * blk true true q) +
      (blk true true p * blk false false q + blk true true p * blk false true q +
        blk true true p * blk true false q + blk true true p * blk true true q) := by
  have hp_d : p = blk false false p + blk false true p + blk true false p + blk true true p :=
    decomp_four p hp
  have hq_d : q = blk false false q + blk false true q + blk true false q + blk true true q :=
    decomp_four q hq
  have hq_g : q =
      (blk false false q + blk false true q) + (blk true false q + blk true true q) := by
    conv_lhs => rw [hq_d]
    abel
  have hq_f : ∀ V ∈ (blk false false q + blk false true q).coeff.support,
      V.toList.head? = some false := fun V hV ↦ by
    rcases support_add_subset hV with h | h <;> exact (blk_support h).1
  have hq_t : ∀ V ∈ (blk true false q + blk true true q).coeff.support,
      V.toList.head? = some true := fun V hV ↦ by
    rcases support_add_subset hV with h | h <;> exact (blk_support h).1
  have h_r : ∀ {X : MonoidAlgebra K (FreeMonoid Bool)},
      (∀ U ∈ X.coeff.support, U.toList.getLast? = some false) →
      redMul X q = X * blk true false q + X * blk true true q := fun hX ↦ by
    conv_lhs => rw [hq_g]
    rw [redMul_add_right, redMul_coeff_eq_zero_of_forall_false hX hq_f, zero_add,
      redMul_eq_mul_of_not_false fun _ _ V hV ⟨_, hr⟩ ↦ by rw [hq_t V hV] at hr; simp at hr,
      mul_add]
  have h_l : ∀ {X : MonoidAlgebra K (FreeMonoid Bool)},
      (∀ U ∈ X.coeff.support, U.toList.getLast? = some true) →
      redMul X q = X * blk false false q + X * blk false true q +
        X * blk true false q + X * blk true true q := fun hX ↦ by
    rw [redMul_eq_mul_of_not_false fun U hU _ _ ⟨hl, _⟩ ↦ by rw [hX U hU] at hl; simp at hl]
    conv_lhs => rw [hq_d]
    simp only [mul_add]
  conv_lhs => rw [hp_d]
  rw [redMul_add_left, redMul_add_left, redMul_add_left,
    h_r (fun _ h ↦ (blk_support h).2), h_l (fun _ h ↦ (blk_support h).2),
    h_r (fun _ h ↦ (blk_support h).2), h_l (fun _ h ↦ (blk_support h).2)]

private lemma head_and_last_eq_false_of_redMul_eq_one
    {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (hab : redMul a b = MonoidAlgebra.single 1 1) :
    ∀ U ∈ a.coeff.support, U ≠ 1 →
      U.toList.head? = some false ∧ U.toList.getLast? = some false := by
  have hc : a.coeff 1 * b.coeff 1 = 1 := by
    rw [← redMul_coeff_one, hab, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have ha1 : a.coeff 1 ≠ 0 := left_ne_zero_of_mul_eq_one hc
  let c : K := a.coeff 1
  let a₀ := c⁻¹ • a
  let b₀ := c • b
  have ha₀b₀ : redMul a₀ b₀ = MonoidAlgebra.single 1 1 := by
    rw [redMul_smul_left, redMul_smul_right, smul_smul, inv_mul_cancel₀ ha1, one_smul, hab]
  let p := a₀ - MonoidAlgebra.single 1 1
  let q := b₀ - MonoidAlgebra.single 1 1
  have hpq_eq : p + q + redMul p q = 0 := by
    have h1 := ha₀b₀
    rw [show a₀ = MonoidAlgebra.single 1 1 + p from (add_sub_cancel _ _).symm,
      show b₀ = MonoidAlgebra.single 1 1 + q from (add_sub_cancel _ _).symm,
      redMul_add_left, redMul_single_one_left, redMul_add_right, redMul_single_one_right,
      add_assoc] at h1
    have h2 := congrArg (fun z ↦ z - MonoidAlgebra.single (1 : FreeMonoid Bool) (1 : K)) h1
    simp only [add_sub_cancel_left, sub_self] at h2
    rw [← h2]; abel
  have hp_ne1 : ∀ U ∈ p.coeff.support, 1 ≤ U.toList.length := fun U hU ↦ by
    have hU1 : U ≠ 1 := by
      intro rfl
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, inv_mul_cancel₀ ha1, sub_self] at hU
      exact hU rfl
    exact List.length_pos_iff.mpr (fun he ↦ hU1 (FreeMonoid.ext_iff.mpr he))
  have hq_ne1 : ∀ V ∈ q.coeff.support, 1 ≤ V.toList.length := fun V hV ↦ by
    have hV1 : V ≠ 1 := by
      intro rfl
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, show c * b.coeff 1 = 1 from hc, sub_self] at hV
      exact hV rfl
    exact List.length_pos_iff.mpr (fun he ↦ hV1 (FreeMonoid.ext_iff.mpr he))
  let pff := blk false false p; let pft := blk false true p
  let ptf := blk true false p; let ptt := blk true true p
  let qff := blk false false q; let qft := blk false true q
  let qtf := blk true false q; let qtt := blk true true q
  have hred_expand := redMul_decomp_four hp_ne1 hq_ne1
  have h_yy_eq : ptf * qtt + ptt * qft + ptt * qtt + ptt + qtt = 0 := by
    have hred_yy : blk true true (redMul p q) = ptf * qtt + ptt * qft + ptt * qtt := by
      rw [hred_expand]
      simp only [blk_add, blk_blk_mul_eq, Bool.false_eq_true, and_self, and_true, true_and,
        ↓reduceIte, zero_add, add_assoc]
      rfl
    have h0 := congrArg (blk true true) hpq_eq
    rw [blk_add, blk_add, show blk true true (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 from
      filterWords_zero _, hred_yy] at h0
    rw [← h0]; dsimp only [ptt, qtt]; abel
  have hptt0 : ptt = 0 := by
    by_contra hptt_ne
    by_cases hqtt0 : qtt = 0
    · simp only [hqtt0, mul_zero, zero_add, add_zero] at h_yy_eq
      exact monoidAlgebra_mul_ne_zero hptt_ne
        (one_add_blk_ne_zero (X := qft) fun _ h ↦ blk_support h)
        (by rw [mul_add, MonoidAlgebra.one_def.symm, mul_one, add_comm]; exact h_yy_eq)
    · exact eq_one_yy_impossible (maxLen ptf + maxLen qft) ptf qft ptt qtt le_rfl hptt_ne hqtt0
        (fun _ h ↦ blk_support h) (fun _ h ↦ blk_support h)
        (fun _ h ↦ blk_support h) (fun _ h ↦ blk_support h) h_yy_eq
  have hqtt0 : qtt = 0 := by
    by_contra hqtt_ne
    simp only [hptt0, zero_mul, add_zero] at h_yy_eq
    exact monoidAlgebra_mul_ne_zero
      (one_add_blk_ne_zero (X := ptf) fun _ h ↦ blk_support h) hqtt_ne
      (by rw [add_mul, MonoidAlgebra.one_def.symm, one_mul, add_comm]; exact h_yy_eq)
  have mul_eq_zero_of_proj : ∀ {c1 c2 : Bool} {X Y : MonoidAlgebra K (FreeMonoid Bool)},
      X = blk c1 c2 p → Y = blk c1 c2 q → X + Y + X * Y = 0 → X = 0 ∧ Y = 0 := by
    rintro c1 c2 X Y rfl rfl hsum
    refine eq_zero_of_single_add_mul_eq_single
      (fun U hU ↦ hp_ne1 U (filterWords_support _ hU).1)
      (fun V hV ↦ hq_ne1 V (filterWords_support _ hV).1) ?_
    rw [← MonoidAlgebra.one_def]
    calc
      (1 + blk c1 c2 p) * (1 + blk c1 c2 q)
          = 1 + (blk c1 c2 p + blk c1 c2 q + blk c1 c2 p * blk c1 c2 q) := by
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]; abel
      _ = 1 := by rw [hsum, add_zero]
  have hptt0' : blk true true p = 0 := hptt0
  have hqtt0' : blk true true q = 0 := hqtt0
  have h_ft_eq : pft + qft + pft * qft = 0 := by
    have hred_ft : blk false true (redMul p q) = pft * qft := by
      rw [hred_expand, hptt0', hqtt0']
      simp only [zero_mul, mul_zero, add_zero, blk_add, blk_blk_mul_eq, Bool.true_eq_false,
        Bool.false_eq_true, true_and, and_self, ↓reduceIte, zero_add]
      rfl
    have h0 := congrArg (blk false true) hpq_eq
    rw [blk_add, blk_add, show blk false true (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 from
      filterWords_zero _, hred_ft] at h0
    exact h0
  obtain ⟨hpft0, hqft0⟩ := mul_eq_zero_of_proj rfl rfl h_ft_eq
  have h_tf_eq : ptf + qtf + ptf * qtf = 0 := by
    have hred_tf : blk true false (redMul p q) = ptf * qtf := by
      rw [hred_expand, hptt0', hqtt0', hpft0, hqft0]
      simp only [zero_mul, mul_zero, add_zero, blk_add, blk_blk_mul_eq,
        Bool.false_eq_true, false_and, and_self, ↓reduceIte, zero_add]
      rfl
    have h0 := congrArg (blk true false) hpq_eq
    rw [blk_add, blk_add, show blk true false (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 from
      filterWords_zero _, hred_tf] at h0
    exact h0
  obtain ⟨hptf0, _⟩ := mul_eq_zero_of_proj rfl rfl h_tf_eq
  have hp_ff : p = pff := by
    conv_lhs => rw [decomp_four p hp_ne1]
    change blk false false p + blk false true p + blk true false p + blk true true p = pff
    rw [hpft0, hptf0, hptt0', add_zero, add_zero, add_zero]
  intro U hU hU1
  have hU_p : U ∈ p.coeff.support := by
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hU1, sub_zero]
    exact mul_ne_zero (inv_ne_zero ha1) (Finsupp.mem_support_iff.mp hU)
  rw [hp_ff] at hU_p
  exact blk_support hU_p

/-- Characterization of the unit group of `SquareZeroQuotient K` over a field `K`:
`u` is a unit if and only if `u = algebraMap K _ c + q` for some `c : Kˣ` and `q` with
`q ^ 2 = 0`, `x * q = 0`, and `q * x = 0` (`U(K⟨x, y | x^2 = 0⟩) = Kˣ + (x R ∩ R x)`). -/
theorem isUnit_iff (u : SquareZeroQuotient K) :
    IsUnit u ↔ ∃ (c : Kˣ) (q : SquareZeroQuotient K),
      u = algebraMap K (SquareZeroQuotient K) (c : K) + q ∧
      q ^ 2 = 0 ∧ x * q = 0 ∧ q * x = 0 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hred : redMul (normalForm u) (normalForm v) = MonoidAlgebra.single 1 1 := by
      rw [← normalForm_mul, huv, normalForm_one]
    have hc : (normalForm u).coeff 1 * (normalForm v).coeff 1 = 1 := by
      rw [← redMul_coeff_one, hred, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hc0 : (normalForm u).coeff 1 ≠ 0 := left_ne_zero_of_mul_eq_one hc
    let c : Kˣ := Units.mk0 ((normalForm u).coeff 1) hc0
    let q := u - algebraMap K (SquareZeroQuotient K) (c : K)
    have hq_sup : ∀ U ∈ (normalForm q).coeff.support,
        U.toList.head? = some false ∧ U.toList.getLast? = some false := by
      intro U hU
      have hU1 : U ≠ 1 := by
        intro rfl
        rw [Finsupp.mem_support_iff, map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          normalForm_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hU
        exact hU (sub_self _)
      have hUu : U ∈ (normalForm u).coeff.support := by
        rw [Finsupp.mem_support_iff, map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          normalForm_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hU1,
          sub_zero] at hU
        exact Finsupp.mem_support_iff.mpr hU
      exact head_and_last_eq_false_of_redMul_eq_one hred U hUu hU1
    refine ⟨c, q, (add_sub_cancel _ _).symm, ?_, ?_, ?_⟩
    · apply normalForm_injective
      rw [sq, normalForm_mul, map_zero]
      exact redMul_coeff_eq_zero_of_forall_false
        (fun U hU ↦ (hq_sup U hU).2) (fun V hV ↦ (hq_sup V hV).1)
    · apply normalForm_injective
      rw [normalForm_mul, normalForm_x, map_zero]
      exact redMul_coeff_eq_zero_of_forall_false
        (fun U hU ↦ by simp [mem_support_single_eq hU]) (fun V hV ↦ (hq_sup V hV).1)
    · apply normalForm_injective
      rw [normalForm_mul, normalForm_x, map_zero]
      exact redMul_coeff_eq_zero_of_forall_false
        (fun U hU ↦ (hq_sup U hU).2) (fun V hV ↦ by simp [mem_support_single_eq hV])
  · rintro ⟨c, q, rfl, hq2, _, _⟩
    let cA := algebraMap K (SquareZeroQuotient K) (c : K)
    let cInv := algebraMap K (SquareZeroQuotient K) ((c⁻¹ : Kˣ) : K)
    have hc1 : cA * cInv = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have hc2 : cInv * cA = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have hcommA : q * cA = cA * q := (Algebra.commutes _ q).symm
    have hcomm : q * cInv = cInv * q := (Algebra.commutes _ q).symm
    have hcomm2 : q * cInv ^ 2 = cInv ^ 2 * q := Commute.pow_right (Algebra.commutes _ q).symm 2
    have hq_sq : q * q = 0 := by simpa [sq] using hq2
    have hca : cA * (cInv ^ 2 * q) = (cA * cInv) * (cInv * q) := by
      rw [sq, mul_assoc cInv cInv q, ← mul_assoc cA cInv (cInv * q)]
    refine ⟨⟨cA + q, cInv - cInv ^ 2 * q, ?_, ?_⟩, rfl⟩
    · calc
        (cA + q) * (cInv - cInv ^ 2 * q)
            = cA * cInv - cA * (cInv ^ 2 * q) + q * cInv - q * (cInv ^ 2 * q) := by
          simp only [add_mul, mul_sub]; abel
        _ = 1 - 1 * (cInv * q) + cInv * q - (cInv ^ 2 * q) * q := by
          rw [hcomm, ← mul_assoc q (cInv ^ 2) q, hcomm2, hca, hc1]
        _ = 1 := by rw [one_mul, mul_assoc, hq_sq, mul_zero, sub_zero, sub_add_cancel]
    · calc
        (cInv - cInv ^ 2 * q) * (cA + q)
            = cInv * cA + cInv * q - (cInv ^ 2 * q) * cA - (cInv ^ 2 * q) * q := by
          simp only [sub_mul, mul_add]; abel
        _ = 1 + cInv * q - cInv ^ 2 * (cA * q) - cInv ^ 2 * (q * q) := by
          rw [hc2, mul_assoc, hcommA, mul_assoc]
        _ = 1 + cInv * q - cInv * ((cInv * cA) * q) - 0 := by
          rw [hq_sq, mul_zero, sq]; simp only [mul_assoc]
        _ = 1 := by rw [sub_zero, hc2, one_mul, add_sub_cancel_right]

/-- Every unit `u` of `SquareZeroQuotient K` differs from a nonzero scalar `c : Kˣ` by a
square-zero element. -/
theorem exists_unit_sub_algebraMap_sq_eq_zero (u : (SquareZeroQuotient K)ˣ) :
    ∃ c : Kˣ,
      ((u : SquareZeroQuotient K) - algebraMap K (SquareZeroQuotient K) (c : K)) ^ 2 = 0 := by
  obtain ⟨c, q, hEq, hq2, _, _⟩ := (isUnit_iff (u : SquareZeroQuotient K)).mp u.isUnit
  exact ⟨c, by rw [hEq, add_sub_cancel_left, hq2]⟩

/-- `SquareZeroQuotient K` is semiprimitive (`Ring.jacobson (SquareZeroQuotient K) = ⊥`) for every
field `K`. -/
theorem jacobson_eq_bot : Ring.jacobson (SquareZeroQuotient K) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  have hunit : IsUnit (1 + y * z) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz y
  obtain ⟨c, q, hEq, hq2, hxq, _⟩ := (isUnit_iff (1 + y * z)).mp hunit
  have hq1 : (normalForm q).coeff 1 = 0 := by
    have h0 : (normalForm (q ^ 2)).coeff 1 = 0 := by simp [hq2]
    rw [sq, normalForm_mul, redMul_coeff_one] at h0
    exact mul_self_eq_zero.mp h0
  have hyz_nf : normalForm (y * z) =
      MonoidAlgebra.single (FreeMonoid.of true) 1 * normalForm z := by
    rw [normalForm_mul, normalForm_y]
    exact redMul_eq_mul_of_not_false fun U hU _ _ ⟨hUlast, _⟩ ↦ by
      simp [mem_support_single_eq hU] at hUlast
  have hyz1 : (normalForm (y * z)).coeff 1 = 0 := by
    rw [hyz_nf]
    by_contra h0
    obtain ⟨U, hU, _, _, hUV⟩ := support_mul_exists (Finsupp.mem_support_iff.mpr h0)
    have hlen := congrArg (fun W : FreeMonoid Bool ↦ W.toList.length) hUV
    simp [mem_support_single_eq hU, FreeMonoid.toList_mul] at hlen
  have hc1 : (c : K) = 1 := by
    have hnf := congrArg (fun w ↦ (normalForm w).coeff 1) hEq
    rw [map_add, map_add, normalForm_one, normalForm_algebraMap, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, hyz1, hq1, add_zero, add_zero,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hnf
    exact hnf.symm
  have hqy : q = y * z := by
    have hEq' := hEq
    rw [hc1, map_one] at hEq'
    exact (add_left_cancel hEq').symm
  have hxyz : x * (y * z) = 0 := hqy ▸ hxq
  have hxyz_nf : normalForm (x * (y * z)) =
      MonoidAlgebra.single (FreeMonoid.of false) 1 *
        (MonoidAlgebra.single (FreeMonoid.of true) 1 * normalForm z) := by
    rw [normalForm_mul, normalForm_x, hyz_nf]
    refine redMul_eq_mul_of_not_false fun _ _ V hV ⟨_, hVhd⟩ ↦ ?_
    obtain ⟨U₁, hU₁, _, _, rfl⟩ := support_mul_exists hV
    simp [mem_support_single_eq hU₁, FreeMonoid.toList_mul] at hVhd
  have hmul0 : (MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : K)) *
      normalForm z = 0 := by
    have h0 : normalForm (x * (y * z)) = 0 := by simp [hxyz]
    rwa [hxyz_nf, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul] at h0
  have hnfz : normalForm z = 0 := by
    by_contra hne
    have hsne : (MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : K)) ≠ 0 :=
      fun h0 ↦ by
        have hc0 := congrArg (fun p : MonoidAlgebra K (FreeMonoid Bool) ↦
          p.coeff (FreeMonoid.of false * FreeMonoid.of true)) h0
        simp at hc0
    exact monoidAlgebra_mul_ne_zero hsne hne hmul0
  exact normalForm_injective (by simp [hnfz])

end FieldStructure

section ModularSpecializations

private lemma zmod3_sq_eq_one_of_ne_zero : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide

/-- Every element of `SquareZeroQuotient (ZMod 2)` satisfies `2 * z = 0`. -/
theorem two_mul_eq_zero_zmod_two (z : SquareZeroQuotient (ZMod 2)) : 2 * z = 0 := by
  have h2 : (2 : SquareZeroQuotient (ZMod 2)) = 0 := by
    change ((2 : ℕ) : SquareZeroQuotient (ZMod 2)) = 0
    rw [← map_natCast (algebraMap (ZMod 2) _) 2, show ((2 : ℕ) : ZMod 2) = 0 from by decide,
      map_zero]
  rw [h2, zero_mul]

/-- `SquareZeroQuotient (ZMod 2)` is a `UU` ring: every unit is unipotent (`(u - 1) ^ 2 = 0`). -/
theorem isUURing_zmod_two : PaperLib.Ring.IsUURing (SquareZeroQuotient (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [PaperLib.Ring.isUURing_iff]
  intro u hu
  rcases hu with ⟨u', rfl⟩
  obtain ⟨c, hsq⟩ := exists_unit_sub_algebraMap_sq_eq_zero u'
  have hc : (c : ZMod 2) = 1 := by simp [Subsingleton.elim c 1]
  rw [hc, map_one] at hsq
  exact ⟨2, hsq⟩

/-- Every unit `u` of `SquareZeroQuotient (ZMod 2)` is an involution (`u ^ 2 = 1`). -/
theorem unit_sq_eq_one_zmod_two (u : (SquareZeroQuotient (ZMod 2))ˣ) :
    (u : SquareZeroQuotient (ZMod 2)) ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hsq⟩ := exists_unit_sub_algebraMap_sq_eq_zero u
  have hc : (c : ZMod 2) = 1 := by simp [Subsingleton.elim c 1]
  rw [hc, map_one] at hsq
  have h2 : 2 * ((u : SquareZeroQuotient (ZMod 2)) - 1) = 0 := two_mul_eq_zero_zmod_two _
  have hdiff : (u : SquareZeroQuotient (ZMod 2)) ^ 2 - 1 =
      ((u : SquareZeroQuotient (ZMod 2)) - 1) ^ 2 +
        2 * ((u : SquareZeroQuotient (ZMod 2)) - 1) := by
    rw [sq, sq, two_mul, sub_mul, mul_sub, mul_sub, mul_one, mul_one, one_mul]; abel
  exact sub_eq_zero.mp (by rw [hdiff, hsq, h2, add_zero])

/-- Every unit `u` of `SquareZeroQuotient (ZMod 3)` satisfies `(u ^ 2 - 1) ^ 2 = 0`. -/
theorem sq_sub_one_sq_eq_zero_zmod_three (u : (SquareZeroQuotient (ZMod 3))ˣ) :
    ((u : SquareZeroQuotient (ZMod 3)) ^ 2 - 1) ^ 2 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c, hsq⟩ := exists_unit_sub_algebraMap_sq_eq_zero u
  let q := (u : SquareZeroQuotient (ZMod 3)) - algebraMap (ZMod 3) _ (c : ZMod 3)
  let cA := algebraMap (ZMod 3) (SquareZeroQuotient (ZMod 3)) (c : ZMod 3)
  have hu : (u : SquareZeroQuotient (ZMod 3)) = cA + q := (add_sub_cancel _ _).symm
  have hc2 : (c : ZMod 3) ^ 2 = 1 := zmod3_sq_eq_one_of_ne_zero (c : ZMod 3) c.ne_zero
  have hcA2 : cA ^ 2 = 1 := by dsimp [cA]; rw [← map_pow, hc2, map_one]
  have hcomm : q * cA = cA * q := (Algebra.commutes _ q).symm
  have hq2 : q * q = 0 := by simpa [sq, q] using hsq
  have hpow : (u : SquareZeroQuotient (ZMod 3)) ^ 2 - 1 = 2 * cA * q := by
    rw [hu, sq]
    calc
      (cA + q) * (cA + q) - 1 = cA * cA + cA * q + q * cA + q * q - 1 := by
        rw [add_mul, mul_add, mul_add]; abel
      _ = 1 + cA * q + cA * q + 0 - 1 := by rw [← sq, hcA2, hcomm, hq2]
      _ = 2 * cA * q := by rw [add_zero, two_mul, add_mul]; abel
  rw [hpow, sq]
  have hq2c : q * (2 * cA) = 2 * cA * q := by
    have := (Algebra.commutes (2 * (c : ZMod 3)) q).symm
    simpa [cA, map_mul, map_ofNat] using this
  calc
    (2 * cA * q) * (2 * cA * q) = (2 * cA) * (q * (2 * cA)) * q := by simp only [mul_assoc]
    _ = (2 * cA) * (2 * cA * q) * q := by rw [hq2c]
    _ = (2 * cA * (2 * cA)) * (q * q) := by simp only [mul_assoc]
    _ = 0 := by rw [hq2, mul_zero]

end ModularSpecializations

end SquareZeroQuotient

end FreeAlgebra

end
