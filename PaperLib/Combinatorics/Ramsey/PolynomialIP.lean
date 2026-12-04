module

public import PaperLib.Algebra.Group.GroupPolynomial
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Data.PNat.Basic

import PaperLib.Algebra.Group.ForwardDifference
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Multiset.DershowitzManna

/-!
# Multidimensional Polynomial IP Sets and Thick-Preimage Recurrence

This module proves the **multidimensional polynomial IP van der Waerden theorem** for arbitrary
group polynomials `M → H` between abelian groups, together with its thick-preimage IP recurrence
corollary (`Combinatorics.exists_poly_mem_finset_sum_of_isAddThickSet_iUnion`) and shifted
index-bound variant:

1. **`GroupPolynomial` extensions**: Constant characterization at degree `0`
   (`GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff_const`), vanishing of zero-constant
   degree-`0` group polynomials (`GroupPolynomial.eq_zero_of_isGroupPolynomialOfDegLe_zero`), strict
   positivity of `GroupPolynomial.groupPolynomialDegree` for nonzero zero-constant group polynomials
   (`GroupPolynomial.groupPolynomialDegree_pos_of_ne_zero`), degree-`0` reduction of `d`-increment
   forward differences (`GroupPolynomial.isGroupPolynomialOfDegLe_fwdDiffList`), monomial bounds
   (`GroupPolynomial.isGroupPolynomialOfDegLe_eval_pow`), and polynomial evaluation over commutative
   rings (`GroupPolynomial.isGroupPolynomial_eval_poly`).
2. **Walters color-focusing induction and Dershowitz--Manna descent**: For finite families of
   nonzero zero-constant group polynomials `M → H`, we descend on the multiset of
   `GroupPolynomial.groupPolynomialDegree` values of distinct `(degree, leading-difference map)`
   classes via `Multiset.wellFounded_isDershowitzMannaLT` and prove the quantitative finite-palette
   IP theorem `Combinatorics.exists_mono_groupPolynomial_finset_sum`.
3. **Thick-preimage polynomial IP recurrence**: Whenever a finite union of left-translation
   preimages `⋃ b ∈ S₀, Set.leftAddPreimageSet b A` is additively thick in `H`, we extract a shift
   `a : H` and nonempty `H_idx : Finset ℕ+` (and arbitrarily large index sets `∀ t ∈ H_idx, m < t`)
   with `a + P (∑ t ∈ H_idx, f t) ∈ A` simultaneously for all `f ∈ F` and zero-constant `P ∈ T`
   (`Combinatorics.exists_poly_mem_finset_sum_of_isAddThickSet_iUnion`,
   `Combinatorics.exists_poly_mem_finset_sum_gt_of_isAddThickSet_iUnion`).
4. **Concrete positive and sharpness witnesses on `ℤ`**: Applying the recurrence to `x ↦ x ^ 2`
   and the non-thick even integers `2ℤ` (`Combinatorics.exists_sq_finset_sum_mem_even_int`), and
   verifying sharpness of the zero-constant condition `P 0 = 0`
   (`Combinatorics.not_exists_mono_groupPolynomial_const_one`) and of the thick-preimage hypothesis
   on `{1 : ℤ}` (`Combinatorics.not_isAddThickSet_iUnion_leftAddPreimageSet_singleton_one`,
   `Combinatorics.not_exists_linear_pair_finset_sum_mem_singleton_one`).

## Main declarations

- `GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff_const`,
  `GroupPolynomial.eq_zero_of_isGroupPolynomialOfDegLe_zero`,
  `GroupPolynomial.groupPolynomialDegree_pos_of_ne_zero`,
  `GroupPolynomial.isGroupPolynomialOfDegLe_fwdDiffList`,
  `GroupPolynomial.isGroupPolynomialOfDegLe_eval_pow`,
  `GroupPolynomial.isGroupPolynomial_eval_poly`: degree-`0`, forward-difference, monomial, and
  ring-polynomial bridges for group polynomials.
- `Combinatorics.exists_mono_groupPolynomial_finset_sum`: multidimensional polynomial IP
  van der Waerden theorem with uniform finite basepoint box and index cutoff.
- `Combinatorics.exists_poly_mem_finset_sum_of_isAddThickSet_iUnion`,
  `Combinatorics.exists_poly_mem_finset_sum_gt_of_isAddThickSet_iUnion`: multidimensional
  polynomial IP recurrence for subsets with a thick finite union of left-translation preimages.
- `Combinatorics.exists_sq_finset_sum_mem_even_int`,
  `Combinatorics.not_exists_mono_groupPolynomial_const_one`,
  `Combinatorics.not_isAddThickSet_iUnion_leftAddPreimageSet_singleton_one`,
  `Combinatorics.not_exists_linear_pair_finset_sum_mem_singleton_one`: concrete positive and
  sharpness witnesses on `ℤ`.
-/

@[expose] public section

open scoped Finset

/-! ### 1. GroupPolynomial extensions -/

namespace GroupPolynomial

open scoped fwdDiff

/-- A function `ψ : Y → G` from an additive commutative monoid to an abelian group is a group
polynomial of degree at most `0` if and only if it is constant (`∀ y : Y, ψ y = ψ 0`). -/
theorem isGroupPolynomialOfDegLe_zero_iff_const {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {ψ : Y → G} :
    IsGroupPolynomialOfDegLe 0 ψ ↔ ∀ y : Y, ψ y = ψ 0 := by
  rw [isGroupPolynomialOfDegLe_zero_iff]
  constructor
  · intro h y
    have hy := congr_fun (h y) 0
    rw [fwdDiff_apply, zero_add, Pi.zero_apply, sub_eq_zero] at hy
    exact hy
  · intro hconst h
    ext y
    rw [fwdDiff_apply, Pi.zero_apply, hconst (y + h), hconst y, sub_self]

/-- A group polynomial of degree at most `0` vanishing at `0` is identically zero. -/
theorem eq_zero_of_isGroupPolynomialOfDegLe_zero {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe 0 ψ) (h0 : ψ 0 = 0) :
    ψ = 0 := by
  ext y
  rw [isGroupPolynomialOfDegLe_zero_iff_const.mp hψ y, h0, Pi.zero_apply]

/-- Every nonzero group polynomial vanishing at `0` has strictly positive degree. -/
theorem groupPolynomialDegree_pos_of_ne_zero {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {p : Y → G}
    (hp : IsGroupPolynomial p) (hp0 : p 0 = 0) (hne : p ≠ 0) :
    0 < groupPolynomialDegree p := by
  by_contra hle
  have hd0 : groupPolynomialDegree p = 0 := Nat.eq_zero_of_not_pos hle
  have hdeg0 : IsGroupPolynomialOfDegLe 0 p :=
    hd0 ▸ hp.isGroupPolynomialOfDegLe_degree
  exact hne (eq_zero_of_isGroupPolynomialOfDegLe_zero hdeg0 hp0)

/-- Taking a `d`-increment multi-increment forward difference of a group polynomial of degree at
most `d` produces a group polynomial of degree at most `0` (hence a constant function). -/
theorem isGroupPolynomialOfDegLe_fwdDiffList {Y G : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {d : ℕ} {ψ : Y → G}
    (hψ : IsGroupPolynomialOfDegLe d ψ) (hs : List Y) (hlen : hs.length = d) :
    IsGroupPolynomialOfDegLe 0 (TauCeti.fwdDiffList hs ψ) := by
  induction d generalizing hs ψ with
  | zero =>
    cases hs with
    | nil =>
      rw [TauCeti.fwdDiffList_nil]
      exact hψ
    | cons _ _ => cases hlen
  | succ d ih =>
    cases hs with
    | nil => cases hlen
    | cons h tl =>
      rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiff_fwdDiffList_comm]
      exact ih (isGroupPolynomialOfDegLe_succ_iff.mp hψ h) tl (Nat.succ.inj hlen)

private lemma isGroupPolynomialOfDegLe_finset_sum {Y G ι : Type*}
    [AddCommMonoid Y] [AddCommGroup G] {n : ℕ} (s : Finset ι) (f : ι → Y → G)
    (hf : ∀ i ∈ s, IsGroupPolynomialOfDegLe n (f i)) :
    IsGroupPolynomialOfDegLe n (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isGroupPolynomialOfDegLe_zero n
  | @insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y
      rw [Pi.add_apply, Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On any commutative ring `R`, the monomial map `x ↦ x ^ n` is a group polynomial of degree at
most `n`. -/
theorem isGroupPolynomialOfDegLe_eval_pow {R : Type*} [CommRing R] (n : ℕ) :
    IsGroupPolynomialOfDegLe n (fun x : R ↦ x ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa using isGroupPolynomialOfDegLe_const 0 (1 : R)
    | succ n =>
      rw [isGroupPolynomialOfDegLe_succ_iff]
      intro h
      have hdiff : Δ_[h] (fun x : R ↦ x ^ (n + 1)) =
          fun x ↦ ∑ k ∈ Finset.range (n + 1),
            (h ^ (n + 1 - k) * ((n + 1).choose k : R)) • (fun y : R ↦ y ^ k) x := by
        ext x
        rw [fwdDiff_apply, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [smul_eq_mul, mul_comm, mul_assoc]
      rw [hdiff]
      refine isGroupPolynomialOfDegLe_finset_sum (Finset.range (n + 1)) _ fun k hk ↦ ?_
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk_lt
      exact ((ih k hk_lt).mono hk_le).smul (h ^ (n + 1 - k) * ((n + 1).choose k : R))

/-- On any commutative ring `R`, evaluating a univariate polynomial `p : Polynomial R` yields a
group polynomial `x ↦ p.eval x`. -/
theorem isGroupPolynomial_eval_poly {R : Type*} [CommRing R] (p : Polynomial R) :
    IsGroupPolynomial (fun x : R ↦ p.eval x) := by
  refine ⟨p.natDegree, ?_⟩
  have heq : (fun x : R ↦ p.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i) • (fun y : R ↦ y ^ i) x := by
    ext x
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul]
  rw [heq]
  refine isGroupPolynomialOfDegLe_finset_sum (Finset.range (p.natDegree + 1)) _ fun i hi ↦ ?_
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact ((isGroupPolynomialOfDegLe_eval_pow i).mono hi_le).smul (p.coeff i)

end GroupPolynomial

/-! ### 2. Multiset descent on group-polynomial leading differences -/

namespace Combinatorics

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hpos : 0 < (N - M).count k₀ := by
      rw [Multiset.count_sub]
      omega
    have hmem : k₀ ∈ N - M := Multiset.count_pos.mp hpos
    rw [hZ] at hmem
    exact Multiset.notMem_zero k₀ hmem
  · ext k
    rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  · ext k
    rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  · intro y hy
    have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    refine ⟨k₀, ?_, hlt⟩
    exact Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)

private lemma map_fst_count_eq_card {β : Type*} (s : Finset (ℕ × β)) (k : ℕ) :
    (s.val.map Prod.fst).count k = (s.filter (fun x ↦ x.1 = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : a.1 = k
    · have ha' : a ∉ s.filter (fun x ↦ x.1 = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private noncomputable def leadFun {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    (d : ℕ) (p : M → H) (l : List M) : H :=
  if l.length = d then TauCeti.fwdDiffList l p 0 else 0

private def shiftSubPoly {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    (q p : M → H) (s y : M) : H :=
  p (y + s) - p s - q y

private noncomputable def leadSet {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    (F : Finset (M → H)) : Finset (ℕ × (List M → H)) := by
  classical
  exact (F.filter (· ≠ 0)).image
    (fun p ↦ (GroupPolynomial.groupPolynomialDegree p,
      leadFun (GroupPolynomial.groupPolynomialDegree p) p))

private noncomputable def leadVecs {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    (F : Finset (M → H)) (k : ℕ) : Finset (List M → H) := by
  classical
  exact (F.filter (fun p ↦ p ≠ 0 ∧ GroupPolynomial.groupPolynomialDegree p = k)).image
    (fun p ↦ leadFun k p)

private noncomputable def polyWeight {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    (F : Finset (M → H)) : Multiset ℕ :=
  (leadSet F).val.map Prod.fst

private lemma leadFun_eq_zero_of_lt {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    {p : M → H} {d : ℕ} (hp : GroupPolynomial.IsGroupPolynomial p)
    (hlt : GroupPolynomial.groupPolynomialDegree p < d) :
    leadFun d p = 0 := by
  funext l
  simp only [leadFun, Pi.zero_apply]
  split_ifs with hl
  · have hdeg : GroupPolynomial.IsGroupPolynomialOfDegLe (d - 1) p :=
      hp.isGroupPolynomialOfDegLe_degree.mono (by omega)
    have hlen : l.length = (d - 1) + 1 := by omega
    rw [hdeg l hlen, Pi.zero_apply]
  · rfl

private lemma leadFun_degree_ne_zero {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    {p : M → H} (hp : GroupPolynomial.IsGroupPolynomial p) (hp0 : p 0 = 0)
    (hne : p ≠ 0) :
    leadFun (GroupPolynomial.groupPolynomialDegree p) p ≠ 0 := by
  set d := GroupPolynomial.groupPolynomialDegree p
  have hd_pos : 0 < d := GroupPolynomial.groupPolynomialDegree_pos_of_ne_zero hp hp0 hne
  intro hlead
  have hdeg : GroupPolynomial.IsGroupPolynomialOfDegLe (d - 1) p := by
    intro l hl
    have hlen : l.length = d := by omega
    have hconst : GroupPolynomial.IsGroupPolynomialOfDegLe 0 (TauCeti.fwdDiffList l p) :=
      GroupPolynomial.isGroupPolynomialOfDegLe_fwdDiffList
        hp.isGroupPolynomialOfDegLe_degree l hlen
    ext y
    rw [GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff_const.mp hconst y, Pi.zero_apply]
    have h0 := congrFun hlead l
    simpa [leadFun, hlen] using h0
  have hle : d ≤ d - 1 := hdeg.groupPolynomialDegree_le
  omega

private lemma groupPolynomialDegree_eq_of_le_of_leadFun_ne_zero {M H : Type*}
    [AddCommMonoid M] [AddCommGroup H] {p : M → H} {d : ℕ}
    (hp : GroupPolynomial.IsGroupPolynomial p)
    (hle : GroupPolynomial.groupPolynomialDegree p ≤ d) (hne : leadFun d p ≠ 0) :
    GroupPolynomial.groupPolynomialDegree p = d := by
  by_contra hne_deg
  exact hne (leadFun_eq_zero_of_lt hp (lt_of_le_of_ne hle hne_deg))

private lemma shiftSubPoly_eval_zero {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    {q p : M → H} (hq0 : q 0 = 0) (s : M) :
    shiftSubPoly q p s 0 = 0 := by
  simp [shiftSubPoly, hq0]

private lemma shiftSubPoly_isGroupPolynomialOfDegLe {M H : Type*}
    [AddCommGroup M] [AddCommGroup H] {d₁ d₂ : ℕ} {q p : M → H}
    (hp : GroupPolynomial.IsGroupPolynomialOfDegLe d₁ p)
    (hq : GroupPolynomial.IsGroupPolynomialOfDegLe d₂ q) (s : M) :
    GroupPolynomial.IsGroupPolynomialOfDegLe (max d₁ d₂) (shiftSubPoly q p s) := by
  have heq : shiftSubPoly q p s = ((fun y ↦ p (y + s)) - fun _ ↦ p s) - q := rfl
  rw [heq]
  exact (((hp.shift s).sub (GroupPolynomial.isGroupPolynomialOfDegLe_const d₁ (p s))).mono
    (le_max_left d₁ d₂)).sub (hq.mono (le_max_right d₁ d₂))

private lemma shiftSubPoly_isGroupPolynomial {M H : Type*}
    [AddCommGroup M] [AddCommGroup H] {q p : M → H}
    (hp : GroupPolynomial.IsGroupPolynomial p)
    (hq : GroupPolynomial.IsGroupPolynomial q) (s : M) :
    GroupPolynomial.IsGroupPolynomial (shiftSubPoly q p s) :=
  (shiftSubPoly_isGroupPolynomialOfDegLe
    hp.isGroupPolynomialOfDegLe_degree hq.isGroupPolynomialOfDegLe_degree s).isGroupPolynomial

private lemma groupPolynomialDegree_shiftSubPoly_le {M H : Type*}
    [AddCommGroup M] [AddCommGroup H] {q p : M → H}
    (hp : GroupPolynomial.IsGroupPolynomial p)
    (hq : GroupPolynomial.IsGroupPolynomial q) (s : M) :
    GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) ≤
      max (GroupPolynomial.groupPolynomialDegree p) (GroupPolynomial.groupPolynomialDegree q) :=
  (shiftSubPoly_isGroupPolynomialOfDegLe
    hp.isGroupPolynomialOfDegLe_degree
    hq.isGroupPolynomialOfDegLe_degree s).groupPolynomialDegree_le

private lemma leadFun_shiftSubPoly {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    {q p : M → H} {d : ℕ} (hd : 0 < d)
    (hp : GroupPolynomial.IsGroupPolynomialOfDegLe d p) (s : M) :
    leadFun d (shiftSubPoly q p s) = leadFun d p - leadFun d q := by
  funext l
  simp only [leadFun, Pi.sub_apply]
  split_ifs with hl
  · have hne : l ≠ [] := fun h ↦ by rw [h, List.length_nil] at hl; omega
    have heq : shiftSubPoly q p s = ((fun y ↦ p (y + s)) - fun _ ↦ p s) - q := rfl
    rw [heq, TauCeti.fwdDiffList_sub, TauCeti.fwdDiffList_sub, Pi.sub_apply, Pi.sub_apply,
      TauCeti.fwdDiffList_shift, TauCeti.fwdDiffList_const_of_ne_nil hne, Pi.zero_apply,
      sub_zero]
    dsimp only
    rw [zero_add]
    have hconst : GroupPolynomial.IsGroupPolynomialOfDegLe 0 (TauCeti.fwdDiffList l p) :=
      GroupPolynomial.isGroupPolynomialOfDegLe_fwdDiffList hp l hl
    rw [GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff_const.mp hconst s]
  · rw [sub_self]

private lemma shiftSubPoly_of_gt {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    {q p : M → H} (s : M)
    (hp : GroupPolynomial.IsGroupPolynomial p) (hp0 : p 0 = 0) (hp_ne : p ≠ 0)
    (hq : GroupPolynomial.IsGroupPolynomial q)
    (hlt : GroupPolynomial.groupPolynomialDegree q < GroupPolynomial.groupPolynomialDegree p) :
    GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) =
      GroupPolynomial.groupPolynomialDegree p ∧
    leadFun (GroupPolynomial.groupPolynomialDegree p) (shiftSubPoly q p s) =
      leadFun (GroupPolynomial.groupPolynomialDegree p) p := by
  set d := GroupPolynomial.groupPolynomialDegree p
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hle : GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) ≤ d := by
    simpa [d, Nat.max_eq_left (le_of_lt hlt)] using groupPolynomialDegree_shiftSubPoly_le hp hq s
  have hlead : leadFun d (shiftSubPoly q p s) = leadFun d p := by
    rw [leadFun_shiftSubPoly hd_pos hp.isGroupPolynomialOfDegLe_degree s,
      leadFun_eq_zero_of_lt hq hlt, sub_zero]
  have hdeg : GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) = d :=
    groupPolynomialDegree_eq_of_le_of_leadFun_ne_zero
      (shiftSubPoly_isGroupPolynomial hp hq s) hle (hlead ▸ leadFun_degree_ne_zero hp hp0 hp_ne)
  exact ⟨hdeg, hlead⟩

private lemma shiftSubPoly_of_eq {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    {q p : M → H} (s : M)
    (hp : GroupPolynomial.IsGroupPolynomial p) (hq : GroupPolynomial.IsGroupPolynomial q)
    (hq_pos : 0 < GroupPolynomial.groupPolynomialDegree q)
    (heq : GroupPolynomial.groupPolynomialDegree p = GroupPolynomial.groupPolynomialDegree q) :
    GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) ≤
      GroupPolynomial.groupPolynomialDegree q ∧
    leadFun (GroupPolynomial.groupPolynomialDegree q) (shiftSubPoly q p s) =
      leadFun (GroupPolynomial.groupPolynomialDegree q) p -
        leadFun (GroupPolynomial.groupPolynomialDegree q) q := by
  set k₀ := GroupPolynomial.groupPolynomialDegree q
  have hle : GroupPolynomial.groupPolynomialDegree (shiftSubPoly q p s) ≤ k₀ := by
    simpa [k₀, heq] using groupPolynomialDegree_shiftSubPoly_le hp hq s
  have hlead : leadFun k₀ (shiftSubPoly q p s) = leadFun k₀ p - leadFun k₀ q :=
    leadFun_shiftSubPoly hq_pos (heq ▸ hp.isGroupPolynomialOfDegLe_degree) s
  exact ⟨hle, hlead⟩

private lemma polyWeight_count_eq_card_leadVecs {M H : Type*} [AddCommMonoid M] [AddCommGroup H]
    (F : Finset (M → H)) (k : ℕ) :
    (polyWeight F).count k = (leadVecs F k).card := by
  classical
  rw [polyWeight, map_fst_count_eq_card]
  have himg : ((leadSet F).filter (fun x ↦ x.1 = k)).image Prod.snd = leadVecs F k := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, leadSet, leadVecs, Prod.exists]
    constructor
    · rintro ⟨d, w, ⟨⟨p, ⟨hpF, hpne⟩, hp_eq⟩, rfl⟩, rfl⟩
      rcases Prod.mk.inj hp_eq with ⟨hdeg, hlead⟩
      exact ⟨p, ⟨hpF, hpne, hdeg⟩, hdeg ▸ hlead⟩
    · rintro ⟨p, ⟨hpF, hpne, hdeg⟩, rfl⟩
      exact ⟨k, leadFun k p, ⟨⟨p, ⟨hpF, hpne⟩, by simp [hdeg]⟩, rfl⟩, rfl⟩
  rw [← himg]
  symm
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact Prod.ext (hx'.trans hy'.symm) hxy

private lemma polyWeight_shiftSub_lt {M H : Type*} [AddCommGroup M] [AddCommGroup H]
    {F : Finset (M → H)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0)
    {q : M → H} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F,
      GroupPolynomial.groupPolynomialDegree q ≤ GroupPolynomial.groupPolynomialDegree p)
    (S : Finset M) [DecidableEq (M → H)] :
    let G := ((F ×ˢ S).image (fun ps ↦ shiftSubPoly q ps.1 ps.2)).erase 0
    Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) := by
  classical
  set G := ((F ×ˢ S).image (fun ps ↦ shiftSubPoly q ps.1 ps.2)).erase 0
  set k₀ := GroupPolynomial.groupPolynomialDegree q
  have hq_ne : q ≠ 0 := (hF q hqF).1
  have hq_poly : GroupPolynomial.IsGroupPolynomial q := (hF q hqF).2.1
  have hq_zero : q 0 = 0 := (hF q hqF).2.2
  have hq_pos : 0 < k₀ :=
    GroupPolynomial.groupPolynomialDegree_pos_of_ne_zero hq_poly hq_zero hq_ne
  refine isDershowitzMannaLT_of_count_lt (k₀ := k₀) ?_ ?_
  · rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    have hq_mem : leadFun k₀ q ∈ leadVecs F k₀ := by
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
      exact ⟨q, ⟨hqF, hq_ne, rfl⟩, rfl⟩
    have hsub : (leadVecs G k₀).image (fun v ↦ v + leadFun k₀ q) ⊆
        (leadVecs F k₀).erase (leadFun k₀ q) := by
      intro w hw
      simp only [Finset.mem_image, leadVecs, Finset.mem_filter] at hw
      rcases hw with ⟨v, ⟨g, ⟨hgG, hg_ne, hg_deg⟩, rfl⟩, rfl⟩
      have hg_img := (Finset.mem_erase.mp hgG).2
      rw [Finset.mem_image] at hg_img
      rcases hg_img with ⟨⟨p, s⟩, hps, rfl⟩
      have hpF : p ∈ F := (Finset.mem_product.mp hps).1
      have hp_ne : p ≠ 0 := (hF p hpF).1
      have hp_poly : GroupPolynomial.IsGroupPolynomial p := (hF p hpF).2.1
      have hp_zero : p 0 = 0 := (hF p hpF).2.2
      have hp_deg_eq : GroupPolynomial.groupPolynomialDegree p = k₀ := by
        rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
        · have hdeg := (shiftSubPoly_of_gt s hp_poly hp_zero hp_ne hq_poly hlt).1
          dsimp only at hg_deg
          omega
        · exact heq.symm
      have hshift := shiftSubPoly_of_eq s hp_poly hq_poly hq_pos hp_deg_eq
      have hv_eq : leadFun k₀ (shiftSubPoly q p s) + leadFun k₀ q = leadFun k₀ p := by
        rw [hshift.2, sub_add_cancel]
      rw [hv_eq, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hpeq
        have hzero : leadFun k₀ (shiftSubPoly q p s) = 0 := by rw [hshift.2, hpeq, sub_self]
        have hg_poly := shiftSubPoly_isGroupPolynomial hp_poly hq_poly s
        have hg_zero : shiftSubPoly q p s 0 = 0 := shiftSubPoly_eval_zero hq_zero s
        exact leadFun_degree_ne_zero hg_poly hg_zero hg_ne (hg_deg.symm ▸ hzero)
      · simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
        exact ⟨p, ⟨hpF, hp_ne, hp_deg_eq⟩, rfl⟩
    have hcard_le : (leadVecs G k₀).card ≤ ((leadVecs F k₀).erase (leadFun k₀ q)).card := by
      rw [← Finset.card_image_of_injective (leadVecs G k₀) (add_left_injective (leadFun k₀ q))]
      exact Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hq_mem)
  · intro k hk
    rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    refine Finset.card_le_card ?_
    intro v hv
    simp only [leadVecs, Finset.mem_image, Finset.mem_filter] at hv ⊢
    rcases hv with ⟨g, ⟨hgG, -, hg_deg⟩, rfl⟩
    have hg_img := (Finset.mem_erase.mp hgG).2
    rw [Finset.mem_image] at hg_img
    rcases hg_img with ⟨⟨p, s⟩, hps, rfl⟩
    have hpF : p ∈ F := (Finset.mem_product.mp hps).1
    have hp_ne : p ≠ 0 := (hF p hpF).1
    have hp_poly : GroupPolynomial.IsGroupPolynomial p := (hF p hpF).2.1
    have hp_zero : p 0 = 0 := (hF p hpF).2.2
    rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
    · obtain ⟨hdeg, hlead⟩ := shiftSubPoly_of_gt s hp_poly hp_zero hp_ne hq_poly hlt
      dsimp only at hg_deg
      have hp_deg : GroupPolynomial.groupPolynomialDegree p = k := hdeg.symm.trans hg_deg
      refine ⟨p, ⟨hpF, hp_ne, hp_deg⟩, ?_⟩
      rw [← hp_deg, ← hlead, hp_deg]
    · have hle := (shiftSubPoly_of_eq s hp_poly hq_poly hq_pos heq.symm).1
      dsimp only at hg_deg
      omega

/-! ### 3. Color-focusing induction and polynomial IP van der Waerden theorem -/

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂
  refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h.symm (hx i)
  · intro i h
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd h (hx i)
  · intro i₁ i₂ h
    simp only [Fin.snoc_castSucc] at h
    exact congrArg Fin.castSucc (hf h)

private lemma color_focusing_induction.{u} {M H : Type*}
    [AddCommGroup M] [AddCommGroup H]
    {F : Finset (M → H)}
    (hF : ∀ p ∈ F, p ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0)
    {q : M → H} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F,
      GroupPolynomial.groupPolynomialDegree q ≤ GroupPolynomial.groupPolynomialDegree p)
    {κ : Type u} [Finite κ]
    (hIH : ∀ (G : Finset (M → H)),
      Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) →
      (∀ g ∈ G, g ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial g ∧ g 0 = 0) →
      ∀ (κ' : Type u) [Finite κ'] (v' : ℕ → M),
        ∃ (Box : Finset H) (K : ℕ), 1 ≤ K ∧ ∀ C : H → κ',
          ∃ a ∈ Box, ∃ (α : Finset ℕ) (col : κ'),
            α.Nonempty ∧ (∀ n ∈ α, n < K) ∧
            C a = col ∧ ∀ g ∈ G, C (a + g (∑ n ∈ α, v' n)) = col)
    (v : ℕ → M) (t : ℕ) :
    ∃ (Box : Finset H) (K : ℕ), 1 ≤ K ∧ ∀ c : H → κ,
      (∃ a ∈ Box, ∃ (α : Finset ℕ) (col : κ),
        α.Nonempty ∧ (∀ n ∈ α, n < K) ∧
        c a = col ∧ ∀ p ∈ F, c (a + p (∑ n ∈ α, v n)) = col) ∨
      (∃ a ∈ Box, ∃ (α : Fin t → Finset ℕ) (cols : Fin t → κ),
        (∀ i, (α i).Nonempty) ∧ (∀ i, ∀ n ∈ α i, n < K) ∧
        Function.Injective cols ∧
        ∀ i, ∀ p ∈ F, c (a + p (∑ n ∈ α i, v n)) = cols i) := by
  classical
  induction t with
  | zero =>
    refine ⟨{0}, 1, le_rfl, fun _ ↦
      Or.inr ⟨0, Finset.mem_singleton_self 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ t ih =>
    obtain ⟨Box_t, K_t, hK_t, hFocus_t⟩ := ih
    let S_t : Finset M := (Finset.range K_t).powerset.image (fun α ↦ ∑ n ∈ α, v n)
    let G_t : Finset (M → H) :=
      ((F ×ˢ S_t).image (fun ps ↦ shiftSubPoly q ps.1 ps.2)).erase 0
    have hG_wf : Multiset.IsDershowitzMannaLT (polyWeight G_t) (polyWeight F) :=
      polyWeight_shiftSub_lt hF hqF hq_min S_t
    have hG_zero : ∀ g ∈ G_t, g ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial g ∧ g 0 = 0 := by
      intro g hg
      refine ⟨(Finset.mem_erase.mp hg).1, ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.mem_erase.mp hg).2 with ⟨⟨p, s⟩, hps, rfl⟩
        exact shiftSubPoly_isGroupPolynomial
          (hF p (Finset.mem_product.mp hps).1).2.1 (hF q hqF).2.1 s
      · rcases Finset.mem_image.mp (Finset.mem_erase.mp hg).2 with ⟨⟨p, s⟩, -, rfl⟩
        exact shiftSubPoly_eval_zero (hF q hqF).2.2 s
    let R_t : Finset H :=
      Box_t ∪ (Box_t ×ˢ F ×ˢ S_t).image (fun x ↦ x.1 + x.2.1 x.2.2)
    let e : Fin R_t.card ≃ ↥R_t := R_t.equivFin.symm
    have hPal_fin : Finite (Fin R_t.card → κ) := Pi.finite
    obtain ⟨Box_G, K_G, hK_G, hG_ramsey⟩ :=
      hIH G_t hG_wf hG_zero (Fin R_t.card → κ) (fun n ↦ v (n + K_t))
    let Box_new : Finset H :=
      (Box_G ×ˢ Box_t).image (fun ba ↦ ba.1 + ba.2) ∪
        ((Box_G ×ˢ Box_t) ×ˢ (Finset.range K_G).powerset).image
          (fun x ↦ x.1.1 + x.1.2 - q (∑ n ∈ x.2, v (n + K_t)))
    refine ⟨Box_new, K_t + K_G, by omega, fun c ↦ ?_⟩
    let C : H → (Fin R_t.card → κ) := fun x j ↦ c (x + (e j).1)
    obtain ⟨b, hb, β, colC, hβ_ne, hβ_lt, hCb, hCg⟩ := hG_ramsey C
    let y : M := ∑ n ∈ β, v (n + K_t)
    have hShiftEq : ∀ p ∈ F, ∀ z ∈ S_t, ∀ u ∈ R_t,
        c (b + shiftSubPoly q p z y + u) = c (b + u) := by
      intro p hp z hz u hu
      let j : Fin R_t.card := e.symm ⟨u, hu⟩
      have hej : (e j).1 = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
      by_cases h0 : shiftSubPoly q p z = 0
      · simp [h0]
      · have hmem : shiftSubPoly q p z ∈ G_t :=
          Finset.mem_erase.mpr
            ⟨h0, Finset.mem_image.mpr ⟨⟨p, z⟩, Finset.mem_product.mpr ⟨hp, hz⟩, rfl⟩⟩
        have hEqj := congrFun ((hCg _ hmem).trans hCb.symm) j
        simpa [C, hej, y] using hEqj
    rcases hFocus_t (fun x ↦ c (b + x)) with
      ⟨a', ha', α, col, hα_ne, hα_lt, hca', hcp⟩ |
      ⟨a', ha', α, cols, hα_ne, hα_lt, hcols_inj, hcs⟩
    · refine Or.inl ⟨b + a', Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(b, a'), Finset.mem_product.mpr ⟨hb, ha'⟩, rfl⟩),
        α, col, hα_ne, fun n hn ↦ by have := hα_lt n hn; omega, hca',
        fun p hp ↦ by simpa [add_assoc] using hcp p hp⟩
    · by_cases hhit : ∃ i : Fin t, cols i = c (b + a')
      · obtain ⟨i, hi⟩ := hhit
        refine Or.inl ⟨b + a', Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(b, a'), Finset.mem_product.mpr ⟨hb, ha'⟩, rfl⟩),
          α i, c (b + a'), hα_ne i, fun n hn ↦ by have := hα_lt i n hn; omega, rfl,
          fun p hp ↦ by simpa [add_assoc, hi] using hcs i p hp⟩
      · push Not at hhit
        let β' : Finset ℕ := β.image (· + K_t)
        have hβ'_ne : β'.Nonempty := hβ_ne.image (· + K_t)
        have hβ'_lt : ∀ n ∈ β', n < K_t + K_G := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have := hβ_lt m hm
          omega
        have hy_eq : ∑ m ∈ β', v m = y := by
          rw [Finset.sum_image]
          intro m₁ _ m₂ _ hm
          exact add_right_cancel hm
        have hdisj : ∀ i : Fin t, Disjoint β' (α i) := by
          intro i
          rw [Finset.disjoint_left]
          intro m hmβ hmα
          rcases Finset.mem_image.mp hmβ with ⟨n, _, rfl⟩
          have := hα_lt i (n + K_t) hmα
          omega
        let a_new : H := b + a' - q y
        let α_new : Fin (t + 1) → Finset ℕ := Fin.snoc (fun i ↦ β' ∪ α i) β'
        let cols_new : Fin (t + 1) → κ := Fin.snoc cols (c (b + a'))
        have ha_new_mem : a_new ∈ Box_new := by
          refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨((b, a'), β), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb, ha'⟩,
              Finset.mem_powerset.mpr fun n hn ↦ Finset.mem_range.mpr (hβ_lt n hn)⟩, rfl⟩)
        refine Or.inr ⟨a_new, ha_new_mem, α_new, cols_new, ?_, ?_,
          fin_snoc_injective hcols_inj hhit, ?_⟩
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simp only [α_new, Fin.snoc_last]; exact hβ'_ne
          · intro i; simp only [α_new, Fin.snoc_castSucc]
            exact hβ'_ne.mono Finset.subset_union_left
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · intro n hn'
            simp only [α_new, Fin.snoc_last] at hn'
            exact hβ'_lt n hn'
          · intro i n hn'
            simp only [α_new, Fin.snoc_castSucc, Finset.mem_union] at hn'
            rcases hn' with hnβ | hnα
            · exact hβ'_lt n hnβ
            · have := hα_lt i n hnα
              omega
        · intro k p hp
          refine Fin.lastCases ?_ ?_ k
          · simp only [α_new, cols_new, Fin.snoc_last]
            have ha'_R : a' ∈ R_t := Finset.mem_union_left _ ha'
            have h0_mem : (0 : M) ∈ S_t :=
              Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
            have hp0 : p 0 = 0 := (hF p hp).2.2
            have hpt : a_new + p (∑ n ∈ β', v n) = b + shiftSubPoly q p 0 y + a' := by
              rw [hy_eq]
              simp only [a_new, shiftSubPoly, add_zero, hp0, sub_zero]
              abel
            rw [hpt]
            exact hShiftEq p hp 0 h0_mem a' ha'_R
          · intro i
            simp only [α_new, cols_new, Fin.snoc_castSucc]
            let d_i : M := ∑ n ∈ α i, v n
            have hd_mem : d_i ∈ S_t :=
              Finset.mem_image.mpr ⟨α i, Finset.mem_powerset.mpr
                fun n hn ↦ Finset.mem_range.mpr (hα_lt i n hn), rfl⟩
            have hu_R : a' + p d_i ∈ R_t :=
              Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(a', p, d_i), Finset.mem_product.mpr
                  ⟨ha', Finset.mem_product.mpr ⟨hp, hd_mem⟩⟩, rfl⟩)
            have hsum : ∑ n ∈ β' ∪ α i, v n = y + d_i := by
              rw [Finset.sum_union (hdisj i), hy_eq]
            have hpt : a_new + p (∑ n ∈ β' ∪ α i, v n) =
                b + shiftSubPoly q p d_i y + (a' + p d_i) := by
              rw [hsum]
              simp only [a_new, shiftSubPoly]
              abel
            rw [hpt, hShiftEq p hp d_i hd_mem (a' + p d_i) hu_R]
            exact hcs i p hp

private lemma exists_mono_groupPolynomial_finset_sum_nonzero.{u} {M H : Type*}
    [AddCommGroup M] [AddCommGroup H]
    (F : Finset (M → H))
    (hF : ∀ p ∈ F, p ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0)
    (κ : Type u) [Finite κ] (v : ℕ → M) :
    ∃ (Box : Finset H) (K : ℕ), 1 ≤ K ∧ ∀ c : H → κ,
      ∃ a ∈ Box, ∃ (α : Finset ℕ) (col : κ),
        α.Nonempty ∧ (∀ n ∈ α, n < K) ∧ c a = col ∧
        ∀ p ∈ F, c (a + p (∑ n ∈ α, v n)) = col := by
  classical
  let P : Multiset ℕ → Prop := fun w ↦
    ∀ (F : Finset (M → H)),
      polyWeight F = w →
      (∀ p ∈ F, p ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0) →
      ∀ (κ' : Type u) [Finite κ'] (v' : ℕ → M),
        ∃ (Box : Finset H) (K : ℕ), 1 ≤ K ∧ ∀ c : H → κ',
          ∃ a ∈ Box, ∃ (α : Finset ℕ) (col : κ'),
            α.Nonempty ∧ (∀ n ∈ α, n < K) ∧ c a = col ∧
            ∀ p ∈ F, c (a + p (∑ n ∈ α, v' n)) = col
  have hmain : ∀ w, P w := by
    intro w
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) w ?_
    intro w ih F rfl hF κ' _ v'
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{0}, 1, le_rfl, fun c ↦
        ⟨0, Finset.mem_singleton_self 0, {0}, c 0, Finset.singleton_nonempty 0,
          fun n hn ↦ by simp only [Finset.mem_singleton] at hn; omega, rfl, ?_⟩⟩
      intro p hp
      exact absurd hp (Finset.notMem_empty p)
    · obtain ⟨q, hqF, hq_min⟩ :=
        Finset.exists_min_image F GroupPolynomial.groupPolynomialDegree hne
      let instFintype : Fintype κ' := Fintype.ofFinite κ'
      obtain ⟨Box, K, hK, hFocus⟩ :=
        color_focusing_induction (κ := κ') hF hqF hq_min
          (fun G hG_lt hG_zero κ'' _ v'' ↦ ih (polyWeight G) hG_lt G rfl hG_zero κ'' v'')
          v' (Fintype.card κ' + 1)
      refine ⟨Box, K, hK, fun c ↦ ?_⟩
      rcases hFocus c with hWin | ⟨_, _, _, cols, _, _, hcols_inj, _⟩
      · exact hWin
      · have hle := Fintype.card_le_of_injective cols hcols_inj
        rw [Fintype.card_fin] at hle
        omega
  exact hmain (polyWeight F) F rfl hF κ v

/-- **Multidimensional polynomial IP van der Waerden theorem**: for any abelian groups `M, H`,
finite color type `κ`, finite family `F` of zero-constant group polynomials `M → H`, and sequence
`v : ℕ → M`, there exist a finite basepoint set `Box : Finset H` and an index cutoff `K ≥ 1` such
that every coloring `c : H → κ` admits `a ∈ Box`, a nonempty `α : Finset ℕ` with all elements
`< K`, and `col : κ` such that `c a = col` and `c (a + p (∑ n ∈ α, v n)) = col` for all
`p ∈ F`. -/
theorem exists_mono_groupPolynomial_finset_sum {M H κ : Type*}
    [AddCommGroup M] [AddCommGroup H] [Finite κ]
    (F : Finset (M → H))
    (hF : ∀ p ∈ F, GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0)
    (v : ℕ → M) :
    ∃ (Box : Finset H) (K : ℕ), 1 ≤ K ∧ ∀ c : H → κ,
      ∃ a ∈ Box, ∃ (α : Finset ℕ) (col : κ),
        α.Nonempty ∧ (∀ n ∈ α, n < K) ∧ c a = col ∧
        ∀ p ∈ F, c (a + p (∑ n ∈ α, v n)) = col := by
  classical
  have hF0 : ∀ p ∈ F.erase 0, p ≠ 0 ∧ GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0 :=
    fun p hp ↦ ⟨(Finset.mem_erase.mp hp).1, hF p (Finset.mem_erase.mp hp).2⟩
  obtain ⟨Box, K, hK, hmono⟩ :=
    exists_mono_groupPolynomial_finset_sum_nonzero (F.erase 0) hF0 κ v
  refine ⟨Box, K, hK, fun c ↦ ?_⟩
  obtain ⟨a, ha, α, col, hα_ne, hα_lt, hca, hcp⟩ := hmono c
  refine ⟨a, ha, α, col, hα_ne, hα_lt, hca, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    simpa using hca
  · exact hcp p (Finset.mem_erase.mpr ⟨hp0, hp⟩)

/-! ### 4. Thick-preimage polynomial IP recurrence -/

/-- **Thick-preimage multidimensional polynomial IP recurrence**: if `A ⊆ H` has a finite set of
translates `S₀ : Finset H` whose left-preimage union `⋃ b ∈ S₀, Set.leftAddPreimageSet b A` is
additively thick in `H`, then for every finite family `F` of sequences `ℕ+ → G` and every finite
family `T` of zero-constant group polynomials `G → H`, there exist `a : H` and a nonempty finite
set `H_idx : Finset ℕ+` such that `a + P (∑ t ∈ H_idx, f t) ∈ A` for all `f ∈ F` and `P ∈ T`. -/
theorem exists_poly_mem_finset_sum_of_isAddThickSet_iUnion
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} {S₀ : Finset H}
    (hW : Set.IsAddThickSet (⋃ b ∈ S₀, Set.leftAddPreimageSet b A))
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A := by
  classical
  let M := (↥F → G)
  let v : ℕ → M := fun n f ↦ f.1 (Nat.succPNat n)
  let F' : Finset (M → H) :=
    (F.attach ×ˢ T).image (fun fP x ↦ fP.2 (x fP.1))
  have hF' : ∀ p ∈ F', GroupPolynomial.IsGroupPolynomial p ∧ p 0 = 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨f, P⟩, hfP, rfl⟩
    have hPT : P ∈ T := (Finset.mem_product.mp hfP).2
    refine ⟨?_, (hT P hPT).2⟩
    exact (hT P hPT).1.comp_addMonoidHom (Pi.evalAddMonoidHom (fun _ : ↥F ↦ G) f)
  obtain ⟨Box, _, _, hmono⟩ :=
    exists_mono_groupPolynomial_finset_sum (M := M) (H := H) (κ := Option ↥S₀) F' hF' v
  obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hW Box
  let c : H → Option ↥S₀ := fun x ↦
    if h : ∃ b : ↥S₀, (b : H) + (x + s) ∈ A then some (Classical.choose h) else none
  obtain ⟨a', ha', α, col, hα_ne, _, hca', hcp⟩ := hmono c
  have ha'W : a' + s ∈ ⋃ b ∈ S₀, Set.leftAddPreimageSet b A := hs a' ha'
  rcases Set.mem_iUnion₂.mp ha'W with ⟨b₁, hb₁, hb₁A⟩
  rw [Set.mem_leftAddPreimageSet_iff] at hb₁A
  have hex : ∃ b : ↥S₀, (b : H) + (a' + s) ∈ A := ⟨⟨b₁, hb₁⟩, hb₁A⟩
  have hc_a' : ∃ b₀ : ↥S₀, col = some b₀ := by
    refine ⟨Classical.choose hex, ?_⟩
    rw [← hca']
    dsimp only [c]
    split_ifs
    rfl
  obtain ⟨b₀, rfl⟩ := hc_a'
  let a : H := (b₀ : H) + a' + s
  let H_idx : Finset ℕ+ := α.image Nat.succPNat
  refine ⟨a, H_idx, hα_ne.image Nat.succPNat, fun f hf P hPT ↦ ?_⟩
  let p : M → H := fun x ↦ P (x ⟨f, hf⟩)
  have hp_mem : p ∈ F' :=
    Finset.mem_image.mpr
      ⟨(⟨f, hf⟩, P), Finset.mem_product.mpr ⟨Finset.mem_attach F ⟨f, hf⟩, hPT⟩, rfl⟩
  have hcp_mem := hcp p hp_mem
  have hsum_idx : ∑ t ∈ H_idx, f t = ∑ n ∈ α, f (Nat.succPNat n) := by
    rw [Finset.sum_image]
    intro n₁ _ n₂ _ hn
    exact Nat.succPNat_inj.mp hn
  have hsum_v : (∑ n ∈ α, v n) ⟨f, hf⟩ = ∑ t ∈ H_idx, f t := by
    rw [Finset.sum_apply, hsum_idx]
  have hp_eq : p (∑ n ∈ α, v n) = P (∑ t ∈ H_idx, f t) := by
    dsimp only [p]
    rw [hsum_v]
  have ha_mem : (b₀ : H) + ((a' + p (∑ n ∈ α, v n)) + s) ∈ A := by
    dsimp only [c] at hcp_mem
    split_ifs at hcp_mem with hexp
    have hchoose : Classical.choose hexp = b₀ := Option.some.inj hcp_mem
    exact hchoose ▸ Classical.choose_spec hexp
  have hcomm : (b₀ : H) + ((a' + p (∑ n ∈ α, v n)) + s) = a + P (∑ t ∈ H_idx, f t) := by
    rw [hp_eq]
    dsimp only [a]
    abel
  rwa [← hcomm]

private def shiftPNat (m : ℕ) (t : ℕ+) : ℕ+ :=
  ⟨(t : ℕ) + m, Nat.add_pos_left t.pos m⟩

private lemma shiftPNat_injective (m : ℕ) : Function.Injective (shiftPNat m) := by
  intro t₁ t₂ h
  apply PNat.eq
  have hval := congrArg PNat.val h
  simp only [shiftPNat, PNat.mk_coe] at hval
  omega

private lemma lt_shiftPNat (m : ℕ) (t : ℕ+) : m < (shiftPNat m t : ℕ) := by
  have ht : 1 ≤ (t : ℕ) := t.pos
  simp only [shiftPNat, PNat.mk_coe]
  omega

/-- **Shifted thick-preimage multidimensional polynomial IP recurrence**: under the hypotheses of
`Combinatorics.exists_poly_mem_finset_sum_of_isAddThickSet_iUnion` and any threshold `m : ℕ`, we
can additionally choose every element of `H_idx` strictly greater than `m`. -/
theorem exists_poly_mem_finset_sum_gt_of_isAddThickSet_iUnion
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set H} {S₀ : Finset H}
    (hW : Set.IsAddThickSet (⋃ b ∈ S₀, Set.leftAddPreimageSet b A))
    (F : Finset (ℕ+ → G)) (T : Finset (G → H))
    (hT : ∀ P ∈ T, GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0)
    (m : ℕ) :
    ∃ (a : H) (H_idx : Finset ℕ+), H_idx.Nonempty ∧ (∀ t ∈ H_idx, m < (t : ℕ)) ∧
      ∀ f ∈ F, ∀ P ∈ T, a + P (∑ t ∈ H_idx, f t) ∈ A := by
  classical
  let F_shift : Finset (ℕ+ → G) := F.image (fun f t ↦ f (shiftPNat m t))
  obtain ⟨a, L, hL_ne, hL_mem⟩ :=
    exists_poly_mem_finset_sum_of_isAddThickSet_iUnion hW F_shift T hT
  refine ⟨a, L.image (shiftPNat m), hL_ne.image (shiftPNat m), ?_, fun f hf P hPT ↦ ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
    exact lt_shiftPNat m u
  · have hsum : ∑ u ∈ L.image (shiftPNat m), f u = ∑ u ∈ L, f (shiftPNat m u) :=
      Finset.sum_image fun u₁ _ u₂ _ hu ↦ shiftPNat_injective m hu
    rw [hsum]
    exact hL_mem (fun t ↦ f (shiftPNat m t)) (Finset.mem_image.mpr ⟨f, hf, rfl⟩) P hPT

/-! ### 5. Concrete positive and sharpness witnesses on `ℤ` -/

/-- **Positive witness on `2ℤ` with `x ↦ x ^ 2`**: the non-thick even integers
`2ℤ = {x : ℤ | x % 2 = 0}` admit a thick two-translate preimage union and therefore satisfy the
quadratic IP recurrence for every finite family of sequences `ℕ+ → ℤ`. -/
theorem exists_sq_finset_sum_mem_even_int (F : Finset (ℕ+ → ℤ)) :
    ¬ Set.IsAddThickSet {x : ℤ | x % 2 = 0} ∧
      ∃ (a : ℤ) (H_idx : Finset ℕ+), H_idx.Nonempty ∧
        ∀ f ∈ F, a + (∑ t ∈ H_idx, f t) ^ 2 ∈ {x : ℤ | x % 2 = 0} := by
  refine ⟨?_, ?_⟩
  · intro hthick
    obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hthick {0, 1}
    have h0 : 0 + s ∈ {x : ℤ | x % 2 = 0} := hs 0 (by simp)
    have h1 : 1 + s ∈ {x : ℤ | x % 2 = 0} := hs 1 (by simp)
    simp only [Set.mem_ofPred_eq] at h0 h1
    omega
  · have hW : Set.IsAddThickSet
        (⋃ b ∈ ({0, 1} : Finset ℤ), Set.leftAddPreimageSet b {x : ℤ | x % 2 = 0}) := by
      have huniv :
          (⋃ b ∈ ({0, 1} : Finset ℤ), Set.leftAddPreimageSet b {x : ℤ | x % 2 = 0}) =
            Set.univ := by
        refine Set.eq_univ_of_forall fun s ↦ ?_
        by_cases hs : s % 2 = 0
        · exact Set.mem_iUnion₂.mpr ⟨0, by simp, by simpa [Set.mem_leftAddPreimageSet_iff] using hs⟩
        · refine Set.mem_iUnion₂.mpr ⟨1, by simp, ?_⟩
          rw [Set.mem_leftAddPreimageSet_iff, Set.mem_ofPred_eq]
          omega
      rw [huniv]
      exact Set.isAddThickSet_univ
    have hT : ∀ P ∈ ({fun x : ℤ ↦ x ^ 2} : Finset (ℤ → ℤ)),
        GroupPolynomial.IsGroupPolynomial P ∧ P 0 = 0 := by
      intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨GroupPolynomial.isGroupPolynomial_sq_int, by norm_num⟩
    obtain ⟨a, H_idx, hne, hmem⟩ :=
      exists_poly_mem_finset_sum_of_isAddThickSet_iUnion hW F {fun x : ℤ ↦ x ^ 2} hT
    refine ⟨a, H_idx, hne, fun f hf ↦ ?_⟩
    exact hmem f hf (fun x : ℤ ↦ x ^ 2) (Finset.mem_singleton_self _)

/-- **Sharpness of the zero-constant condition `P 0 = 0`**: the constant group polynomial
`P(x) = 1` on `ℤ` admits no monochromatic pair `{a, a + P(y)}` under the alternating parity
coloring `ℤ → Fin 2`. -/
theorem not_exists_mono_groupPolynomial_const_one :
    GroupPolynomial.IsGroupPolynomial (fun _ : ℤ ↦ (1 : ℤ)) ∧
      ∃ c : ℤ → Fin 2, ∀ (a y : ℤ) (col : Fin 2),
        c a = col → c (a + (fun _ : ℤ ↦ (1 : ℤ)) y) ≠ col := by
  refine ⟨GroupPolynomial.isGroupPolynomial_const (1 : ℤ),
    fun x ↦ if x % 2 = 0 then 0 else 1, fun a y col hca hcb ↦ ?_⟩
  dsimp only at hca hcb
  split_ifs at hca hcb with h1 h2
  · omega
  · rw [← hca] at hcb
    exact Fin.zero_ne_one hcb.symm
  · rw [← hca] at hcb
    exact Fin.zero_ne_one hcb
  · omega

/-- **Sharpness of the thick-preimage hypothesis**: for every finite set `S₀ : Finset ℤ`, the
union `⋃ b ∈ S₀, Set.leftAddPreimageSet b {1}` is finite and hence not additively thick in `ℤ`. -/
theorem not_isAddThickSet_iUnion_leftAddPreimageSet_singleton_one (S₀ : Finset ℤ) :
    ¬ Set.IsAddThickSet (⋃ b ∈ S₀, Set.leftAddPreimageSet b ({1} : Set ℤ)) := by
  intro hW
  rcases S₀.eq_empty_or_nonempty with rfl | hS₀
  · refine Set.not_isAddThickSet_empty (hW.mono fun x hx ↦ ?_)
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hx
    exact hx
  · let lo : ℤ := S₀.min' hS₀
    let hi : ℤ := S₀.max' hS₀
    obtain ⟨s, hs⟩ := Set.isAddThickSet_iff.mp hW {0, hi - lo + 1}
    have hs0 := hs 0 (by simp)
    have hs1 := hs (hi - lo + 1) (by simp)
    rcases Set.mem_iUnion₂.mp hs0 with ⟨b₁, hb₁, h1⟩
    rcases Set.mem_iUnion₂.mp hs1 with ⟨b₂, hb₂, h2⟩
    rw [Set.mem_leftAddPreimageSet_iff, Set.mem_singleton_iff] at h1 h2
    have hhi : b₁ ≤ hi := S₀.le_max' b₁ hb₁
    have hlo : lo ≤ b₂ := S₀.min'_le b₂ hb₂
    omega

/-- **Sharpness on `{1 : ℤ}` for linear pairs**: for `T = {id, (2 * ·)}` and the sequence
`t ↦ (t : ℤ)`, no shift `a : ℤ` and nonempty `H_idx : Finset ℕ+` satisfy both
`a + ∑ t ∈ H_idx, t ∈ ({1} : Set ℤ)` and `a + 2 * ∑ t ∈ H_idx, t ∈ ({1} : Set ℤ)`. -/
theorem not_exists_linear_pair_finset_sum_mem_singleton_one :
    ¬ ∃ (a : ℤ) (H_idx : Finset ℕ+), H_idx.Nonempty ∧
      (a + ∑ t ∈ H_idx, (t : ℤ) ∈ ({1} : Set ℤ)) ∧
      (a + 2 * ∑ t ∈ H_idx, (t : ℤ) ∈ ({1} : Set ℤ)) := by
  rintro ⟨a, H_idx, ⟨t₀, ht₀⟩, h1, h2⟩
  rw [Set.mem_singleton_iff] at h1 h2
  have hsum_pos : 0 < ∑ t ∈ H_idx, (t : ℤ) := by
    have ht₀_pos : (0 : ℤ) < (t₀ : ℤ) := by exact_mod_cast t₀.pos
    have hle : (t₀ : ℤ) ≤ ∑ t ∈ H_idx, (t : ℤ) :=
      Finset.single_le_sum (f := fun t : ℕ+ ↦ (t : ℤ))
        (fun t _ ↦ by exact_mod_cast t.pos.le) ht₀
    omega
  omega

end Combinatorics

end
