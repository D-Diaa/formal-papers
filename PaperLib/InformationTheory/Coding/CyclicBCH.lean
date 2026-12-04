module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import PaperLib.InformationTheory.Coding.QuasiCyclicCode

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# BCH Vandermonde Minimum-Distance Bound and Doubly-Even Binary Cyclic Codes

Minimum-distance bounds and binary divisibility criteria for cyclic linear codes over fields on
canonical `TauCeti` and `PaperLib` carriers:

1. BCH Vandermonde minimum-distance bounds
   (`Coding.bch_bound_cyclicCodeOfGenPoly_of_pow_inj`,
   `Coding.bch_bound_cyclicCodeOfGenPoly_of_isPrimitiveRoot`,
   `Coding.bch_bound_hammingMinDist_cyclicCodeOfGenPoly`,
   `Coding.bch_bound_hammingMinDist_cyclicCodeOfGenPoly_of_isPrimitiveRoot`, and the
   extended-natural `Coding.bch_bound_enatHammingMinDist_cyclicCodeOfGenPoly`).
2. Self-orthogonal weight-divisibility criteria for doubly-even binary codes
   (`Coding.isDoublyEven_span_of_isSelfOrthogonal` and
   `Coding.isDoublyEven_cyclicCodeOfGenPoly_of_isSelfOrthogonal`).
3. Concrete `[Nontrivial]` witnesses over `ZMod 2`: the `[7, 4, 3]_2` Hamming cyclic code
   witness (`Coding.hamming_cyclicCode_zmod_two_witness`), its failure to be doubly even
   (`Coding.not_isDoublyEven_hamming_cyclicCode_zmod_two`), and the `[7, 3, 4]_2` doubly-even
   simplex cyclic code (`Coding.isDoublyEven_simplex_cyclicCode_zmod_two`).

## Main declarations

* `Coding.bch_bound_cyclicCodeOfGenPoly_of_pow_inj`,
  `Coding.bch_bound_cyclicCodeOfGenPoly_of_isPrimitiveRoot`,
  `Coding.bch_bound_hammingMinDist_cyclicCodeOfGenPoly`,
  `Coding.bch_bound_hammingMinDist_cyclicCodeOfGenPoly_of_isPrimitiveRoot`,
  `Coding.bch_bound_enatHammingMinDist_cyclicCodeOfGenPoly`.
* `Coding.isDoublyEven_span_of_isSelfOrthogonal`,
  `Coding.isDoublyEven_cyclicCodeOfGenPoly_of_isSelfOrthogonal`.
* `Coding.hamming_cyclicCode_zmod_two_witness`,
  `Coding.not_isDoublyEven_hamming_cyclicCode_zmod_two`,
  `Coding.isDoublyEven_simplex_cyclicCode_zmod_two`.

## Source notes

None.
-/

public section

open Finset Polynomial Matrix Module TauCeti

namespace Coding

/-! ### BCH Vandermonde minimum-distance bound -/

section BCHBound

private lemma aeval_codewordToPoly_eq_sum {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {n : ℕ} (v : Fin n → F) (z : E) :
    aeval z (codewordToPoly v) = ∑ i : Fin n, algebraMap F E (v i) * z ^ (i : ℕ) := by
  cases n with
  | zero =>
    have hdeg : (codewordToPoly v).degree < (0 : WithBot ℕ) := degree_codewordToPoly_lt v
    have hv0 : codewordToPoly v = 0 := by
      by_contra hne
      have hnonneg : (0 : WithBot ℕ) ≤ (codewordToPoly v).degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge hnonneg hdeg
    simp [hv0]
  | succ m =>
    rw [Polynomial.aeval_eq_sum_range' (natDegree_codewordToPoly_lt v),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_codewordToPoly, Algebra.smul_def]

/-- **BCH Vandermonde minimum-distance bound**: if `g` vanishes on `δ - 1` consecutive powers
`α ^ b, …, α ^ (b + δ - 2)` where `α ≠ 0` and `i ↦ α ^ i` is injective on `Fin n`, then every
nonzero codeword of `cyclicCodeOfGenPoly n g` has Hamming weight at least `δ`. -/
theorem bch_bound_cyclicCodeOfGenPoly_of_pow_inj {F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq F] {n : ℕ} {g : F[X]} {α : E} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b δ : ℕ}
    (hroots : ∀ s < δ - 1, aeval (α ^ (b + s)) g = 0) :
    ∀ v ∈ cyclicCodeOfGenPoly n g, v ≠ 0 → δ ≤ hammingNorm v := by
  intro v hv hv0
  by_contra hlt
  have hw_lt : hammingNorm v < δ := Nat.lt_of_not_ge hlt
  let w : ℕ := hammingNorm v
  have hw_pos : 0 < w := hammingNorm_pos_iff.mpr hv0
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hScard : S.card = w := rfl
  let e : Fin w ≃ S := (S.equivFin.trans (finCongr hScard)).symm
  let x : Fin w → E := fun k ↦ α ^ ((e k).1 : ℕ)
  let u : Fin w → E := fun k ↦ algebraMap F E (v (e k).1) * (α ^ ((e k).1 : ℕ)) ^ b
  have hx_inj : Function.Injective x := fun k₁ k₂ hk ↦
    e.injective (Subtype.ext (hα_inj (e k₁).1 (e k₂).1 hk))
  have hvan : ∀ s : Fin w, (∑ k : Fin w, u k * x k ^ (s : ℕ)) = 0 := fun s ↦ by
    have hs_lt : s.1 < δ - 1 := by omega
    obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    have haev : aeval (α ^ (b + s.1)) (codewordToPoly v) = 0 := by
      rw [hq, map_mul, hroots s.1 hs_lt, zero_mul]
    rw [aeval_codewordToPoly_eq_sum] at haev
    have hsub : ∑ i : Fin n, algebraMap F E (v i) * (α ^ (b + s.1)) ^ (i : ℕ) =
        ∑ i ∈ S, algebraMap F E (v i) * (α ^ (b + s.1)) ^ (i : ℕ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      have hvi : v i = 0 := by simpa [S] using hiS
      simp [hvi]
    rw [hsub] at haev
    have heqv : ∑ i ∈ S, algebraMap F E (v i) * (α ^ (b + s.1)) ^ (i : ℕ) =
        ∑ k : Fin w, u k * x k ^ (s : ℕ) := by
      rw [← Finset.sum_coe_sort S]
      refine (Fintype.sum_equiv e _
        (fun i : S ↦ algebraMap F E (v i.1) * (α ^ (b + s.1)) ^ (i.1 : ℕ))
        (fun _ ↦ rfl)).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u, x]
      rw [← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, add_mul, mul_comm b,
        mul_comm (s : ℕ)]
    exact heqv.symm.trans haev
  have hu0 : u = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx_inj hvan
  have h0 := congrFun hu0 ⟨0, hw_pos⟩
  have hv_ne : v (e ⟨0, hw_pos⟩).1 ≠ 0 := (Finset.mem_filter.mp (e ⟨0, hw_pos⟩).2).2
  have hmul_ne :
      algebraMap F E (v (e ⟨0, hw_pos⟩).1) * (α ^ ((e ⟨0, hw_pos⟩).1 : ℕ)) ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hv_ne) (pow_ne_zero _ (pow_ne_zero _ hα_ne))
  exact hmul_ne h0

/-- BCH bound specialized to a primitive `n`-th root of unity `IsPrimitiveRoot α n`. -/
theorem bch_bound_cyclicCodeOfGenPoly_of_isPrimitiveRoot {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {α : E}
    (hα : IsPrimitiveRoot α n) {b δ : ℕ} (hroots : ∀ s < δ - 1, aeval (α ^ (b + s)) g = 0) :
    ∀ v ∈ cyclicCodeOfGenPoly n g, v ≠ 0 → δ ≤ hammingNorm v :=
  bch_bound_cyclicCodeOfGenPoly_of_pow_inj (hα.ne_zero (NeZero.ne n))
    (fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij)) hroots

/-- Minimum Hamming distance form of the BCH bound (guarded by `cyclicCodeOfGenPoly n g ≠ ⊥`).
-/
theorem bch_bound_hammingMinDist_cyclicCodeOfGenPoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq F] {n : ℕ} {g : F[X]} {α : E} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b δ : ℕ}
    (hroots : ∀ s < δ - 1, aeval (α ^ (b + s)) g = 0) (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ ≤ Set.hammingMinDist (cyclicCodeOfGenPoly n g : Set (Fin n → F)) := by
  have hE : (cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun h ↦
    hne (Submodule.ext fun v ↦ by simpa using SetLike.ext_iff.mp h v)
  exact (Set.le_hammingMinDist_iff_hammingNorm hE).mpr
    (bch_bound_cyclicCodeOfGenPoly_of_pow_inj hα_ne hα_inj hroots)

/-- Minimum Hamming distance form of the BCH bound for `IsPrimitiveRoot α n`. -/
theorem bch_bound_hammingMinDist_cyclicCodeOfGenPoly_of_isPrimitiveRoot {F E : Type*} [Field F]
    [Field E] [Algebra F E] [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {α : E}
    (hα : IsPrimitiveRoot α n) {b δ : ℕ} (hroots : ∀ s < δ - 1, aeval (α ^ (b + s)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ ≤ Set.hammingMinDist (cyclicCodeOfGenPoly n g : Set (Fin n → F)) :=
  bch_bound_hammingMinDist_cyclicCodeOfGenPoly (hα.ne_zero (NeZero.ne n))
    (fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij)) hroots hne

/-- Unconditional extended-natural BCH minimum-distance bound (`⊥ ↦ ⊤`). -/
theorem bch_bound_enatHammingMinDist_cyclicCodeOfGenPoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq F] {n : ℕ} {g : F[X]} {α : E} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b δ : ℕ}
    (hroots : ∀ s < δ - 1, aeval (α ^ (b + s)) g = 0) :
    (δ : WithTop ℕ) ≤
      PaperLib.Set.enatHammingMinDist (cyclicCodeOfGenPoly n g : Set (Fin n → F)) := by
  change (δ : WithTop ℕ) ≤
    PaperLib.Set.enatHammingMinDist ((cyclicCodeOfGenPoly n g).toAddSubgroup : Set (Fin n → F))
  rw [PaperLib.Set.le_enatHammingMinDist_iff_hammingNorm
    (cyclicCodeOfGenPoly n g).toAddSubgroup]
  intro x hx hx0
  exact Nat.cast_le.mpr (bch_bound_cyclicCodeOfGenPoly_of_pow_inj hα_ne hα_inj hroots x hx hx0)

end BCHBound

/-! ### Doubly-even binary cyclic codes -/

section DoublyEvenCyclic

private lemma hammingNorm_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (v : Fin n → R) : hammingNorm (TauCeti.cyclicShift R n v) = hammingNorm v := by
  simp only [hammingNorm]
  exact Finset.card_equiv (TauCeti.cyclicShiftPerm n).symm fun i ↦ by simp

private lemma hammingNorm_iterate_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (v : Fin n → R) (k : ℕ) :
    hammingNorm ((TauCeti.cyclicShift R n)^[k] v) = hammingNorm v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hammingNorm_cyclicShift, ih]

/-- A self-orthogonal binary linear code spanned by words of weight divisible by `4` is doubly
even. -/
theorem isDoublyEven_span_of_isSelfOrthogonal {ι : Type*} [Fintype ι] {s : Set (ι → ZMod 2)}
    (hSO : Submodule.IsSelfOrthogonal (Submodule.span (ZMod 2) s))
    (hwt : ∀ v ∈ s, 4 ∣ hammingNorm v) :
    TauCeti.BinaryCode.IsDoublyEven (Submodule.span (ZMod 2) s) := by
  rw [TauCeti.BinaryCode.isDoublyEven_iff]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv => exact hwt v hv
  | zero => simp
  | add a b ha hb hda hdb =>
    exact (TauCeti.four_dvd_hammingNorm_add_iff hda hdb).mpr
      (Submodule.isSelfOrthogonal_iff.mp hSO a ha b hb)
  | smul c a _ hda =>
    have hc : c = 0 ∨ c = 1 := match c with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases hc with rfl | rfl
    · rw [zero_smul, hammingNorm_zero]; simp
    · rw [one_smul]; exact hda

/-- **Binary doubly-even cyclic code criterion**: if `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is
self-orthogonal over `ZMod 2`, and `4 ∣ hammingNorm (polyToCodeword n (g %ₘ (X ^ n - 1)))`,
then `cyclicCodeOfGenPoly n g` is doubly even. -/
theorem isDoublyEven_cyclicCodeOfGenPoly_of_isSelfOrthogonal {n : ℕ} [NeZero n]
    {g : (ZMod 2)[X]} (hg : g ∣ X ^ n - 1)
    (hSO : Submodule.IsSelfOrthogonal (cyclicCodeOfGenPoly n g))
    (hwt : 4 ∣ hammingNorm (polyToCodeword n (g %ₘ (X ^ n - 1)))) :
    TauCeti.BinaryCode.IsDoublyEven (cyclicCodeOfGenPoly n g) := by
  let v₀ : Fin n → ZMod 2 := polyToCodeword n (g %ₘ (X ^ n - 1))
  have hspan : Submodule.span (ZMod 2) (Set.range (Matrix.rowCirculant v₀).row) =
      cyclicCodeOfGenPoly n g := by
    rw [← cyclicCodeMod_eq_cyclicCodeOfGenPoly hg,
      ← range_vecMulLinear_rowCirculant_polyToCodeword g, range_vecMulLinear]
  rw [← hspan] at hSO ⊢
  refine isDoublyEven_span_of_isSelfOrthogonal hSO ?_
  rintro _ ⟨i, rfl⟩
  change 4 ∣ hammingNorm (Matrix.rowCirculant v₀ i)
  rw [rowCirculant_row_eq_iterate_cyclicShift, hammingNorm_iterate_cyclicShift]
  exact hwt

end DoublyEvenCyclic

/-! ### Concrete `[Nontrivial]` BCH and doubly-even witnesses over `ZMod 2` -/

section ConcreteWitnesses

private local instance instFactPrimeTwoBCH : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma poly_two_eq_zero_zmod_two_bch : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2]
  simp [show (2 : ZMod 2) = 0 by decide]

private lemma irred_X_cube_add_X_add_one : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  let p : (ZMod 2)[X] := X ^ 3 + X + 1
  have hdeg_le : p.natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [p, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [hk0, hk3, hk1.symm]
  have hdeg_ge : 3 ≤ p.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [p, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hdeg : p.natDegree = 3 := le_antisymm hdeg_le hdeg_ge
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hpu : ¬ IsUnit p := fun h ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hp0 hpu]
  intro q hqm hqdeg hdvd
  rw [hdeg] at hqdeg
  have hq1 : q.natDegree = 1 := by
    obtain ⟨h0, h1⟩ := Finset.mem_Ioc.mp hqdeg; omega
  have hq_form : q = X + C (q.coeff 0) := by
    have hle := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hq1.le)
    have hc1 : q.coeff 1 = 1 := by
      simpa only [Polynomial.leadingCoeff, hq1] using hqm.leadingCoeff
    simpa [hc1] using hle
  have hroot : p.IsRoot (-q.coeff 0) := by
    rw [← dvd_iff_isRoot, sub_eq_add_neg, map_neg, neg_neg, ← hq_form]
    exact hdvd
  have hval := hroot
  rw [IsRoot.def] at hval
  simp only [p, eval_add, eval_pow, eval_X, eval_one] at hval
  have hc : (-q.coeff 0 : ZMod 2) = 0 ∨ (-q.coeff 0 : ZMod 2) = 1 :=
    match (-q.coeff 0 : ZMod 2) with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
  rcases hc with h | h <;> rw [h] at hval <;> revert hval <;> decide

private lemma X_cube_add_X_add_one_dvd_bch :
    (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ X ^ 7 - 1 := by
  refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
  have h2 := poly_two_eq_zero_zmod_two_bch
  calc (X ^ 7 - 1 : (ZMod 2)[X])
      = (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X + 1) -
          2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
    _ = (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X + 1) := by rw [h2, zero_mul, sub_zero]

/-- Positive `[7, 4, 3]_2` Hamming cyclic code witness via
`bch_bound_cyclicCodeOfGenPoly_of_pow_inj`: `cyclicCodeOfGenPoly 7 (X ^ 3 + X + 1 : (ZMod 2)[X])`
has dimension `4` and minimum Hamming distance `3`. -/
theorem hamming_cyclicCode_zmod_two_witness :
    Module.finrank (ZMod 2) (cyclicCodeOfGenPoly 7 (X ^ 3 + X + 1 : (ZMod 2)[X])) = 4 ∧
      Set.hammingMinDist
        (cyclicCodeOfGenPoly 7 (X ^ 3 + X + 1 : (ZMod 2)[X]) : Set (Fin 7 → ZMod 2)) = 3 := by
  let g : (ZMod 2)[X] := X ^ 3 + X + 1
  have hg_dvd : g ∣ X ^ 7 - 1 := X_cube_add_X_add_one_dvd_bch
  have hdeg_le : g.natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [hk0, hk3, hk1.symm]
  have hdeg_ge : 3 ≤ g.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hdeg : g.natDegree = 3 := le_antisymm hdeg_le hdeg_ge
  have hdim : Module.finrank (ZMod 2) (cyclicCodeOfGenPoly 7 g) = 4 := by
    rw [finrank_cyclicCodeOfGenPoly hg_dvd, hdeg]
  refine ⟨hdim, le_antisymm ?_ ?_⟩
  · have hdeg_g : g.degree < ((7 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hdeg), hdeg]
      exact WithBot.coe_lt_coe.mpr (by omega)
    let w : Fin 7 → ZMod 2 := polyToCodeword 7 g
    have hw_mem : w ∈ cyclicCodeOfGenPoly 7 g :=
      polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_g dvd_rfl
    have hw_eq : w = ![1, 1, 0, 1, 0, 0, 0] := by
      ext i; fin_cases i <;>
        simp [w, g, coeff_X_pow, coeff_X, coeff_one]
    have hw_ne : w ≠ 0 := by rw [hw_eq]; decide
    have hw_wt : hammingNorm w = 3 := by rw [hw_eq]; decide
    exact le_trans (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw_ne)
      hw_wt.le
  · let _inst : Fact (Irreducible g) := ⟨irred_X_cube_add_X_add_one⟩
    let E := AdjoinRoot g
    let α : E := AdjoinRoot.root g
    have hα_root : aeval α g = 0 := by
      rw [aeval_def, AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.eval₂_root g
    have hα_pow7 : α ^ 7 = 1 := by
      obtain ⟨q, hq⟩ := hg_dvd
      have hev := congrArg (aeval α) hq
      rw [map_sub, map_pow, aeval_X, map_one, map_mul, hα_root, zero_mul, sub_eq_zero] at hev
      exact hev
    have h2E : (2 : E) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) E) 2]; simp [show (2 : ZMod 2) = 0 by decide]
    have hα_ne1 : α ≠ 1 := by
      intro h1
      have hev := hα_root
      simp only [g, map_add, map_pow, aeval_X, map_one, h1, one_pow] at hev
      have hchar : (3 : E) = 0 := by
        calc (3 : E) = 1 + 1 + 1 := by ring
          _ = 0 := hev
      have h1E : (1 : E) = 0 := by
        calc (1 : E) = 3 - 2 := by ring
          _ = 0 := by rw [hchar, h2E, sub_zero]
      exact one_ne_zero h1E
    have hprim : IsPrimitiveRoot α 7 := by
      refine IsPrimitiveRoot.mk_of_lt α (by decide) hα_pow7 fun l hl0 hl7 ↦ ?_
      intro hlpow
      have hdvd_ord : orderOf α ∣ l := orderOf_dvd_of_pow_eq_one hlpow
      have hdvd7 : orderOf α ∣ 7 := orderOf_dvd_of_pow_eq_one hα_pow7
      rcases Nat.prime_seven.eq_one_or_self_of_dvd _ hdvd7 with h1 | h7
      · exact hα_ne1 (orderOf_eq_one_iff.mp h1)
      · exact absurd (Nat.le_of_dvd hl0 (h7 ▸ hdvd_ord)) (not_le_of_gt hl7)
    have hroots : ∀ s < 3 - 1, aeval (α ^ (1 + s)) g = 0 := fun s hs ↦ by
      rcases s with _ | _ | s
      · simpa using hα_root
      · have hbase : α ^ 3 + α + 1 = 0 := by
          simpa [g, map_add, map_pow, aeval_X, map_one] using hα_root
        have hsq : (α ^ 2) ^ 3 + α ^ 2 + 1 = (α ^ 3 + α + 1) ^ 2 := by
          calc (α ^ 2) ^ 3 + α ^ 2 + 1
              = (α ^ 3 + α + 1) ^ 2 - 2 * (α ^ 4 + α ^ 3 + α) := by ring
            _ = (α ^ 3 + α + 1) ^ 2 := by rw [h2E, zero_mul, sub_zero]
        simp only [g, map_add, map_pow, aeval_X, map_one]
        rw [hsq, hbase, zero_pow (by decide : 2 ≠ 0)]
      · omega
    have hne : cyclicCodeOfGenPoly 7 g ≠ ⊥ := by
      intro hbot
      have hfr := congrArg (fun C : LinearCode (ZMod 2) (Fin 7) ↦ Module.finrank (ZMod 2) C) hbot
      rw [hdim, finrank_bot] at hfr
      omega
    exact bch_bound_hammingMinDist_cyclicCodeOfGenPoly_of_isPrimitiveRoot hprim hroots hne

/-- Negative doubly-even witness: the `[7, 4, 3]_2` Hamming cyclic code is not doubly even. -/
theorem not_isDoublyEven_hamming_cyclicCode_zmod_two :
    ¬ TauCeti.BinaryCode.IsDoublyEven
        (cyclicCodeOfGenPoly 7 (X ^ 3 + X + 1 : (ZMod 2)[X])) := by
  intro hde
  rw [TauCeti.BinaryCode.isDoublyEven_iff] at hde
  let g : (ZMod 2)[X] := X ^ 3 + X + 1
  have hdeg_le : g.natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [hk0, hk3, hk1.symm]
  have hdeg_ge : 3 ≤ g.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hdeg : g.natDegree = 3 := le_antisymm hdeg_le hdeg_ge
  have hdeg_g : g.degree < ((7 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hdeg), hdeg]
    exact WithBot.coe_lt_coe.mpr (by omega)
  have h4 := hde (polyToCodeword 7 g)
    (polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_g dvd_rfl)
  have hwt : hammingNorm (polyToCodeword 7 g) = 3 := by
    have heq : polyToCodeword 7 g = ![1, 1, 0, 1, 0, 0, 0] := by
      ext i; fin_cases i <;>
        simp [g, coeff_X_pow, coeff_X, coeff_one]
    rw [heq]; decide
  rw [hwt] at h4
  exact absurd h4 (by decide)

/-- Positive doubly-even cyclic code witness: the `[7, 3, 4]_2` simplex cyclic code generated by
`X ^ 4 + X ^ 3 + X ^ 2 + 1` is doubly even of dimension `3`. -/
theorem isDoublyEven_simplex_cyclicCode_zmod_two :
    TauCeti.BinaryCode.IsDoublyEven
        (cyclicCodeOfGenPoly 7 (X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) ∧
      Module.finrank (ZMod 2)
        (cyclicCodeOfGenPoly 7 (X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) = 3 := by
  let g : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X ^ 2 + 1
  let h : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have h2 := poly_two_eq_zero_zmod_two_bch
  have hmul : h * g = X ^ 7 - 1 := by
    calc h * g = X ^ 7 - 1 + 2 * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) := by
          dsimp only [h, g]; ring
      _ = X ^ 7 - 1 := by rw [h2, zero_mul, add_zero]
  have hg_dvd : g ∣ X ^ 7 - 1 := ⟨h, by rw [mul_comm, hmul]⟩
  have hdeg_h_le : h.natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [h, coeff_add, coeff_X_pow, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    simp [hk0, hk2, hk3]
  have hdeg_h_ge : 3 ≤ h.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [h, coeff_add, coeff_X_pow, coeff_one]; decide
  have hdeg_h : h.natDegree = 3 := le_antisymm hdeg_h_le hdeg_h_ge
  have hdeg_g_le : g.natDegree ≤ 4 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    simp [hk0, hk2, hk3, hk4]
  have hdeg_g_ge : 4 ≤ g.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [g, coeff_add, coeff_X_pow, coeff_one]; decide
  have hdeg_g_nat : g.natDegree = 4 := le_antisymm hdeg_g_le hdeg_g_ge
  have hSO : Submodule.IsSelfOrthogonal (cyclicCodeOfGenPoly 7 g) := by
    rw [Submodule.isSelfOrthogonal_iff_le, euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul]
    have hrev : h.reverse = X ^ 3 + X + 1 := by
      ext k
      rw [coeff_reverse, hdeg_h]
      by_cases hk : k ≤ 3
      · rw [revAt_le hk]
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk' with rfl | rfl | rfl | rfl <;>
          (simp only [h, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide)
      · have hgt : 3 < k := by omega
        rw [revAt_eq_self_of_lt hgt, coeff_eq_zero_of_natDegree_lt (hdeg_h ▸ hgt)]
        simp [coeff_X_pow, coeff_X, coeff_one,
          show k ≠ 3 by omega, show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega]
    have hrev_dvd_g : h.reverse ∣ g := by
      rw [hrev]
      refine ⟨X + 1, ?_⟩
      calc g = (X ^ 3 + X + 1) * (X + 1) - 2 * X := by dsimp only [g]; ring
        _ = (X ^ 3 + X + 1) * (X + 1) := by rw [h2, zero_mul, sub_zero]
    exact cyclicCodeOfGenPoly_antitone hrev_dvd_g
  have hdeg_g : g.degree < ((7 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg_g_nat), hdeg_g_nat]
    exact WithBot.coe_lt_coe.mpr (by omega)
  have hg_mod : g %ₘ (X ^ 7 - 1) = g :=
    (modByMonic_eq_self_iff (monic_X_pow_sub_one 7)).mpr
      (by simpa only [degree_X_pow_sub_one 7] using hdeg_g)
  have hwt : 4 ∣ hammingNorm (polyToCodeword 7 (g %ₘ (X ^ 7 - 1))) := by
    rw [hg_mod]
    have heq : polyToCodeword 7 g = ![1, 0, 1, 1, 1, 0, 0] := by
      ext i; fin_cases i <;>
        simp [g, coeff_X_pow, coeff_one]
    rw [heq]; decide
  refine ⟨isDoublyEven_cyclicCodeOfGenPoly_of_isSelfOrthogonal hg_dvd hSO hwt, ?_⟩
  rw [finrank_cyclicCodeOfGenPoly hg_dvd, hdeg_g_nat]

end ConcreteWitnesses

end Coding
