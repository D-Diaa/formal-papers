module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Regular Sequences, Koszul Syzygies, and the Jacobian Criterion

This module supplies the pure commutative-algebra engine for regular sequences and Koszul
syzygies:

1. `IsRegSeq` and `HasKoszulSyzygies`, with `IsRegSeq.hasKoszulSyzygies`, equivalence/localization
   stability, product-on-last-term stability `isRegSeq_of_mul_last`, and Noetherian colon
   spreading-out `exists_away_isRegSeq_of_atPrime`.
2. The Jacobian regular-sequence criterion `isRegSeq_atPrime_of_jacobian_isUnit` in
   `Localization.AtPrime (mvMaxIdeal p)` via Krull's intersection theorem and finite-dimensional
   Artinian quotients `k[x₁, ..., xᵣ] / m₀^N`.

## Main declarations

* `AlgebraicGeometry.IsRegSeq`, `AlgebraicGeometry.HasKoszulSyzygies`,
  `AlgebraicGeometry.isRegSeq_zero`, `AlgebraicGeometry.IsRegSeq.of_equiv`,
  `AlgebraicGeometry.IsRegSeq.take`, `AlgebraicGeometry.isRegSeq_snoc`,
  `AlgebraicGeometry.isRegSeq_of_mul_last`, `AlgebraicGeometry.IsRegSeq.localization`,
  `AlgebraicGeometry.IsRegSeq.hasKoszulSyzygies`,
  `AlgebraicGeometry.exists_away_isRegSeq_of_atPrime`.
* `AlgebraicGeometry.mvMaxIdeal`, `AlgebraicGeometry.mvMaxIdeal_isMaximal`,
  `AlgebraicGeometry.mem_mvMaxIdeal_iff`, `AlgebraicGeometry.mvTranslateEquiv`,
  `AlgebraicGeometry.mvTranslateEquiv_X`, `AlgebraicGeometry.mvTranslateEquiv_symm_X`,
  `AlgebraicGeometry.eval_zero_mvTranslateEquiv`, `AlgebraicGeometry.pderiv_mvTranslateEquiv`,
  `AlgebraicGeometry.isRegSeq_atPrime_of_jacobian_isUnit`.
* Non-vacuity witnesses: `AlgebraicGeometry.isRegSeq_int_two_three`,
  `AlgebraicGeometry.hasKoszulSyzygies_int_two_three`,
  `AlgebraicGeometry.not_isRegSeq_zero_singleton`,
  `AlgebraicGeometry.not_hasKoszulSyzygies_zero_singleton`,
  `AlgebraicGeometry.mvMaxIdeal_ne_top`, `AlgebraicGeometry.one_notMem_mvMaxIdeal`,
  `AlgebraicGeometry.X_sub_C_mem_mvMaxIdeal`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry

section RegularSequences

/-- A finite sequence `h : Fin m → A` is a regular sequence (in the weak colon sense sufficient
for Koszul acyclicity) if each `h j` is a non-zero-divisor modulo `(h 0, ..., h (j - 1))`. -/
def IsRegSeq {A : Type*} [CommRing A] {m : ℕ} (h : Fin m → A) : Prop :=
  ∀ (j : Fin m) (x : A),
    x * h j ∈ Ideal.span {h i | i < j} → x ∈ Ideal.span {h i | i < j}

/-- A finite sequence `h : Fin m → A` has trivial Koszul syzygies if every relation
`∑ j, c j * h j = 0` is a linear combination of the skew-symmetric Koszul relations. -/
def HasKoszulSyzygies {A : Type*} [CommRing A] {m : ℕ} (h : Fin m → A) : Prop :=
  ∀ c : Fin m → A, (∑ j : Fin m, c j * h j) = 0 →
    ∃ M : Fin m → Fin m → A,
      (∀ i j, M i j = -M j i) ∧ (∀ i, M i i = 0) ∧ ∀ j, c j = ∑ i : Fin m, M i j * h i

private theorem map_span_lt {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {m : ℕ} (h : Fin m → A) (j : Fin m) :
    Ideal.map f (Ideal.span {h i | i < j}) = Ideal.span {(f ∘ h) i | i < j} := by
  rw [Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨h i, ⟨i, hi, rfl⟩, rfl⟩

/-- The empty sequence `h : Fin 0 → A` is vacuously a regular sequence. -/
@[simp]
theorem isRegSeq_zero {A : Type*} [CommRing A] (h : Fin 0 → A) : IsRegSeq h :=
  fun j ↦ Fin.elim0 j

/-- Regularity of a sequence is preserved under a ring equivalence `e : A ≃+* B`. -/
theorem IsRegSeq.of_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {m : ℕ} {h : Fin m → A} (hh : IsRegSeq h) : IsRegSeq (e ∘ h) := by
  intro j y hy
  have hmap : Ideal.map e.toRingHom (Ideal.span {h i | i < j}) =
      Ideal.span {(e ∘ h) i | i < j} := map_span_lt e.toRingHom h j
  rw [← hmap] at hy ⊢
  have hpre : e.symm y * h j ∈ Ideal.span {h i | i < j} := by
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy with ⟨w, hw, hwe⟩
    have h1 : e.symm y * h j = w := e.injective (by simpa [Function.comp_apply] using hwe.symm)
    rwa [h1]
  have hmem := hh j (e.symm y) hpre
  simpa [e.apply_symm_apply] using Ideal.mem_map_of_mem e.toRingHom hmem

/-- Every initial prefix of length `m ≤ n` of a regular sequence `h : Fin n → A` is a regular
sequence. -/
theorem IsRegSeq.take {A : Type*} [CommRing A] {m n : ℕ} (hmn : m ≤ n) {h : Fin n → A}
    (hh : IsRegSeq h) : IsRegSeq (fun i : Fin m ↦ h (i.castLE hmn)) := by
  intro j x hx
  have hset : {h (i.castLE hmn) | i < j} = {h i | i < j.castLE hmn} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.castLE hmn, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, lt_trans hi j.isLt⟩, hi, rfl⟩
  rw [hset] at hx ⊢
  exact hh (j.castLE hmn) x hx

private theorem set_snoc_last {A : Type*} {m : ℕ} (h : Fin m → A) (a : A) :
    {Fin.snoc h a i | i < Fin.last m} = Set.range h := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hi⟩, by simpa using (Fin.snoc_castSucc (α := fun _ ↦ A) a h ⟨i.val, hi⟩).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, i.isLt, Fin.snoc_castSucc (α := fun _ ↦ A) a h i⟩

/-- Appending an element `a : A` that is a non-zero-divisor modulo `Ideal.span (Set.range h)` to
a regular sequence `h` produces a regular sequence `Fin.snoc h a`. -/
theorem isRegSeq_snoc {A : Type*} [CommRing A] {m : ℕ} {h : Fin m → A} {a : A}
    (hh : IsRegSeq h) (ha : ∀ x : A, x * a ∈ Ideal.span (Set.range h) →
      x ∈ Ideal.span (Set.range h)) :
    IsRegSeq (Fin.snoc h a) := by
  intro j x hx
  refine Fin.lastCases ?_ ?_ j hx
  · intro hx
    rw [Fin.snoc_last, set_snoc_last] at hx
    rw [set_snoc_last]
    exact ha x hx
  · intro j hx
    have hset : {Fin.snoc h a i | i < j.castSucc} = {h i | i < j} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, lt_trans hi j.isLt⟩, hi,
          by simpa using (Fin.snoc_castSucc (α := fun _ ↦ A) a h ⟨i.val, lt_trans hi j.isLt⟩).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, hi, Fin.snoc_castSucc (α := fun _ ↦ A) a h i⟩
    rw [Fin.snoc_castSucc, hset] at hx
    rw [hset]
    exact hh j x hx

/-- If `Fin.snoc h a` and `Fin.snoc h b` are both regular sequences, then `Fin.snoc h (a * b)` is
also a regular sequence. -/
theorem isRegSeq_of_mul_last {A : Type*} [CommRing A] {m : ℕ} {h : Fin m → A} {a b : A}
    (ha : IsRegSeq (Fin.snoc h a)) (hb : IsRegSeq (Fin.snoc h b)) :
    IsRegSeq (Fin.snoc h (a * b)) := by
  have hh : IsRegSeq h := by
    convert ha.take (Nat.le_succ m) using 1
    funext i
    exact (Fin.snoc_castSucc (α := fun _ ↦ A) a h i).symm
  refine isRegSeq_snoc hh fun x hx ↦ ?_
  have hxb : (x * a) * b ∈ Ideal.span {Fin.snoc h b i | i < Fin.last m} := by
    rw [set_snoc_last, mul_assoc]; exact hx
  have hxa : x * a ∈ Ideal.span {Fin.snoc h a i | i < Fin.last m} := by
    rw [set_snoc_last]
    have := hb (Fin.last m) (x * a) (by simpa [Fin.snoc_last] using hxb)
    rwa [set_snoc_last] at this
  have := ha (Fin.last m) x (by simpa [Fin.snoc_last] using hxa)
  rwa [set_snoc_last] at this

/-- Regularity of a sequence is preserved under localization at any submonoid `S : Submonoid A`. -/
theorem IsRegSeq.localization {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (S : Submonoid A) [IsLocalization S B] {m : ℕ} {h : Fin m → A} (hh : IsRegSeq h) :
    IsRegSeq (algebraMap A B ∘ h) := by
  intro j y hy
  rw [← map_span_lt (algebraMap A B) h j] at hy ⊢
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S y
  have hy' : IsLocalization.mk' B (a * h j) s ∈
      Ideal.map (algebraMap A B) (Ideal.span {h i | i < j}) := by
    convert hy using 1
    rw [Function.comp_apply, IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc,
      mul_comm (algebraMap A B (h j)), ← mul_assoc, ← IsLocalization.mk'_eq_mul_mk'_one]
  rw [IsLocalization.mk'_mem_map_algebraMap_iff S] at hy'
  obtain ⟨t, htS, ht⟩ := hy'
  rw [IsLocalization.mk'_mem_map_algebraMap_iff S]
  exact ⟨t, htS, hh j (t * a) (by simpa [mul_assoc] using ht)⟩

/-- Every regular sequence has trivial Koszul syzygies. -/
theorem IsRegSeq.hasKoszulSyzygies {A : Type*} [CommRing A] {m : ℕ} {h : Fin m → A}
    (hh : IsRegSeq h) : HasKoszulSyzygies h := by
  induction m with
  | zero =>
    intro c _
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    intro c hc
    let h' : Fin m → A := fun i ↦ h i.castSucc
    have hh' : IsRegSeq h' := by
      convert hh.take (Nat.le_succ m) using 1
      funext i; rfl
    have hset : {h i | i < Fin.last m} = Set.range h' := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_range, h']
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, i.isLt, rfl⟩
    have hcm_mul : c (Fin.last m) * h (Fin.last m) ∈ Ideal.span {h i | i < Fin.last m} := by
      rw [Fin.sum_univ_castSucc] at hc
      have heq : c (Fin.last m) * h (Fin.last m) = ∑ i : Fin m, (-c i.castSucc) * h' i := by
        simpa [h', Finset.sum_neg_distrib, neg_mul] using eq_neg_of_add_eq_zero_right hc
      rw [hset, heq]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hcm : c (Fin.last m) ∈ Ideal.span (Set.range h') :=
      hset ▸ hh (Fin.last m) (c (Fin.last m)) hcm_mul
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hcm
    have hc' : ∑ i : Fin m, (c i.castSucc + a i * h (Fin.last m)) * h' i = 0 := by
      rw [Fin.sum_univ_castSucc] at hc
      calc ∑ i : Fin m, (c i.castSucc + a i * h (Fin.last m)) * h' i
          = (∑ i : Fin m, c i.castSucc * h' i) +
              (∑ i : Fin m, a i * h' i) * h (Fin.last m) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin m, c i.castSucc * h i.castSucc) + c (Fin.last m) * h (Fin.last m) := by
            rw [ha]
        _ = 0 := hc
    obtain ⟨M', hM'_skew, hM'_diag, hM'_eq⟩ :=
      ih hh' (fun i ↦ c i.castSucc + a i * h (Fin.last m)) hc'
    let M : Fin (m + 1) → Fin (m + 1) → A := fun i j ↦
      if hi : i.val < m then
        if hj : j.val < m then M' ⟨i.val, hi⟩ ⟨j.val, hj⟩ else a ⟨i.val, hi⟩
      else
        if hj : j.val < m then -a ⟨j.val, hj⟩ else 0
    refine ⟨M, ?_, ?_, ?_⟩
    · intro i j; simp only [M]; split_ifs with hi hj hj'
      · exact hM'_skew _ _
      · exact (neg_neg _).symm
      · rfl
      · simp
    · intro i; simp only [M]; split_ifs with hi
      · exact hM'_diag _
      · rfl
    · intro j
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ ?_ j
      · simp only [M, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
          zero_mul, add_zero]
        exact ha.symm
      · intro j
        simp only [M, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        change c j.castSucc = (∑ i : Fin m, M' i j * h' i) + -a j * h (Fin.last m)
        rw [(hM'_eq j).symm]
        ring

/-- Noetherian colon spreading-out: if `h : Fin m → A` becomes a regular sequence in
`Localization.AtPrime P`, then there exists `s ∉ P` such that `h` is already a regular sequence
in `Localization.Away s`. -/
theorem exists_away_isRegSeq_of_atPrime {A : Type*} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] {m : ℕ} (h : Fin m → A)
    (hh : IsRegSeq (algebraMap A (Localization.AtPrime P) ∘ h)) :
    ∃ s : A, s ∉ P ∧ IsRegSeq (algebraMap A (Localization.Away s) ∘ h) := by
  classical
  have hstep : ∀ j : Fin m, ∃ s : A, s ∉ P ∧
      ∀ x : A, x * h j ∈ Ideal.span {h i | i < j} → s * x ∈ Ideal.span {h i | i < j} := by
    intro j
    let Ij : Ideal A := Ideal.span {h i | i < j}
    let Kj : Ideal A := Ij.colon {h j}
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian Kj
    have hgen : ∀ w ∈ S, ∃ u : A, u ∉ P ∧ u * w ∈ Ij := by
      intro w hw
      have hwK : w ∈ Kj := hS ▸ Ideal.subset_span hw
      have hwh : w * h j ∈ Ij := Submodule.mem_colon_singleton.mp hwK
      have hmap := map_span_lt (algebraMap A (Localization.AtPrime P)) h j
      have hloc : algebraMap A (Localization.AtPrime P) w *
          (algebraMap A (Localization.AtPrime P) ∘ h) j ∈
          Ideal.span {(algebraMap A (Localization.AtPrime P) ∘ h) i | i < j} := by
        rw [← hmap, Function.comp_apply, ← map_mul]
        exact Ideal.mem_map_of_mem _ hwh
      have hwloc := hh j (algebraMap A (Localization.AtPrime P) w) hloc
      rw [← hmap, ← IsLocalization.mk'_one (M := P.primeCompl) (Localization.AtPrime P) w,
        IsLocalization.mk'_mem_map_algebraMap_iff P.primeCompl] at hwloc
      obtain ⟨u, hu, huw⟩ := hwloc
      exact ⟨u, hu, huw⟩
    choose u huP huI using hgen
    let s : A := ∏ w ∈ S.attach, u w.1 w.2
    have hsP : s ∉ P := fun hmem ↦ by
      rcases (Ideal.IsPrime.prod_mem_iff (p := P)).mp hmem with ⟨w, _, hwP⟩
      exact huP w.1 w.2 hwP
    refine ⟨s, hsP, fun x hx ↦ ?_⟩
    have hxK : x ∈ Kj := Submodule.mem_colon_singleton.mpr hx
    rw [← hS, Submodule.mem_span_finset] at hxK
    obtain ⟨c, _, hc⟩ := hxK
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w hw ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun v : {v // v ∈ S} ↦ u v.1 v.2)
      (Finset.mem_attach S ⟨w, hw⟩)
    rw [smul_eq_mul, show s * (c w * w) = (q * c w) * (u w hw * w) by dsimp only [s]; rw [hq]; ring]
    exact Ideal.mul_mem_left _ _ (huI w hw)
  choose sj hsjP hsj using hstep
  let s : A := ∏ j : Fin m, sj j
  have hsP : s ∉ P := fun hmem ↦ by
    rcases (Ideal.IsPrime.prod_mem_iff (p := P)).mp hmem with ⟨j, _, hjP⟩
    exact hsjP j hjP
  refine ⟨s, hsP, fun j y hy ↦ ?_⟩
  rw [← map_span_lt (algebraMap A (Localization.Away s)) h j] at hy ⊢
  obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) y
  have hy' : IsLocalization.mk' (Localization.Away s) (a * h j) t ∈
      Ideal.map (algebraMap A (Localization.Away s)) (Ideal.span {h i | i < j}) := by
    convert hy using 1
    rw [Function.comp_apply, IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc,
      mul_comm (algebraMap A (Localization.Away s) (h j)), ← mul_assoc,
      ← IsLocalization.mk'_eq_mul_mk'_one]
  rw [IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers s)] at hy'
  obtain ⟨u, hu, hmem⟩ := hy'
  have hmul_sj := hsj j (u * a) (by simpa [mul_assoc] using hmem)
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem sj (Finset.mem_univ j)
  rw [IsLocalization.mk'_mem_map_algebraMap_iff (Submonoid.powers s)]
  refine ⟨s * u, Submonoid.mul_mem _ (Submonoid.mem_powers s) hu, ?_⟩
  rw [show (s * u) * a = q * (sj j * (u * a)) by dsimp only [s]; rw [hq]; ring]
  exact Ideal.mul_mem_left _ _ hmul_sj

/-- Positive non-vacuity witness: the length-two sequence `![(2 : ℤ), 3]` is a regular sequence in
`ℤ`. -/
theorem isRegSeq_int_two_three : IsRegSeq ![(2 : ℤ), 3] := by
  intro j x hx
  match j with
  | ⟨0, _⟩ =>
    have hset : {![(2 : ℤ), 3] i | i < (⟨0, by decide⟩ : Fin 2)} = ∅ := by
      ext y; simp
    rw [hset, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
    change x * 2 = 0 at hx
    omega
  | ⟨1, _⟩ =>
    have hset : {![(2 : ℤ), 3] i | i < (⟨1, by decide⟩ : Fin 2)} = {(2 : ℤ)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exact absurd hi (lt_irrefl _)
      · rintro rfl
        exact ⟨0, Fin.zero_lt_one, rfl⟩
    rw [hset, Ideal.mem_span_singleton] at hx ⊢
    change (2 : ℤ) ∣ x * 3 at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k - x, by omega⟩

/-- Positive non-vacuity witness: the length-two sequence `![(2 : ℤ), 3]` has trivial Koszul
syzygies in `ℤ`. -/
theorem hasKoszulSyzygies_int_two_three : HasKoszulSyzygies ![(2 : ℤ), 3] :=
  isRegSeq_int_two_three.hasKoszulSyzygies

/-- Negative non-vacuity witness: the singleton sequence `![(0 : A)]` is not a regular sequence
over any nontrivial commutative ring `A`. -/
theorem not_isRegSeq_zero_singleton {A : Type*} [CommRing A] [Nontrivial A] :
    ¬ IsRegSeq ![(0 : A)] := by
  intro hreg
  have hset : {![(0 : A)] i | i < (0 : Fin 1)} = ∅ := by
    ext x; simp
  have h1 : (1 : A) ∈ Ideal.span {![(0 : A)] i | i < (0 : Fin 1)} :=
    hreg 0 1 (by simp)
  rw [hset, Ideal.span_empty, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- Negative non-vacuity witness: the singleton sequence `![(0 : A)]` does not have trivial Koszul
syzygies over any nontrivial commutative ring `A`. -/
theorem not_hasKoszulSyzygies_zero_singleton {A : Type*} [CommRing A] [Nontrivial A] :
    ¬ HasKoszulSyzygies ![(0 : A)] := by
  intro hkos
  obtain ⟨M, _, _, hrel⟩ := hkos ![1] (by simp)
  have h0 := hrel 0
  simp at h0

end RegularSequences

section JacobianRegularSequence

variable {k : Type*} [Field k]

/-- The maximal ideal of polynomials in `MvPolynomial (Fin r) k` vanishing at `p : Fin r → k`. -/
noncomputable def mvMaxIdeal {r : ℕ} (p : Fin r → k) : Ideal (MvPolynomial (Fin r) k) :=
  RingHom.ker (MvPolynomial.eval p)

/-- The evaluation-kernel ideal `mvMaxIdeal p` is maximal in `MvPolynomial (Fin r) k`. -/
instance mvMaxIdeal_isMaximal {r : ℕ} (p : Fin r → k) : (mvMaxIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)

/-- A polynomial `f : MvPolynomial (Fin r) k` lies in `mvMaxIdeal p` if and only if
`MvPolynomial.eval p f = 0`. -/
theorem mem_mvMaxIdeal_iff {r : ℕ} (p : Fin r → k) (f : MvPolynomial (Fin r) k) :
    f ∈ mvMaxIdeal p ↔ MvPolynomial.eval p f = 0 :=
  Iff.rfl

/-- The maximal ideal `mvMaxIdeal p` is proper in `MvPolynomial (Fin r) k`. -/
theorem mvMaxIdeal_ne_top {r : ℕ} (p : Fin r → k) : mvMaxIdeal p ≠ ⊤ :=
  (mvMaxIdeal_isMaximal p).ne_top

/-- Non-membership witness: the unit polynomial `1` does not belong to `mvMaxIdeal p`. -/
theorem one_notMem_mvMaxIdeal {r : ℕ} (p : Fin r → k) :
    (1 : MvPolynomial (Fin r) k) ∉ mvMaxIdeal p := by
  rw [mem_mvMaxIdeal_iff, map_one]
  exact one_ne_zero

/-- Membership witness: every shifted coordinate `X i - C (p i)` belongs to `mvMaxIdeal p`. -/
theorem X_sub_C_mem_mvMaxIdeal {r : ℕ} (p : Fin r → k) (i : Fin r) :
    MvPolynomial.X i - MvPolynomial.C (p i) ∈ mvMaxIdeal p := by
  rw [mem_mvMaxIdeal_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]

/-- Translation `AlgEquiv` on `MvPolynomial (Fin r) k` sending `X i ↦ X i + C (p i)`. -/
noncomputable def mvTranslateEquiv {r : ℕ} (p : Fin r → k) :
    MvPolynomial (Fin r) k ≃ₐ[k] MvPolynomial (Fin r) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (p i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (p i))
    (by ext i; simp)
    (by ext i; simp)

/-- Applying `mvTranslateEquiv p` to the variable `X i` yields `X i + C (p i)`. -/
@[simp]
theorem mvTranslateEquiv_X {r : ℕ} (p : Fin r → k) (i : Fin r) :
    mvTranslateEquiv p (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (p i) := by
  simp [mvTranslateEquiv]

/-- Applying `(mvTranslateEquiv p).symm` to the variable `X i` yields `X i - C (p i)`. -/
@[simp]
theorem mvTranslateEquiv_symm_X {r : ℕ} (p : Fin r → k) (i : Fin r) :
    (mvTranslateEquiv p).symm (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (p i) := by
  simp [mvTranslateEquiv]

/-- Evaluating `mvTranslateEquiv p f` at `0` recovers `MvPolynomial.eval p f`. -/
theorem eval_zero_mvTranslateEquiv {r : ℕ} (p : Fin r → k) (f : MvPolynomial (Fin r) k) :
    MvPolynomial.eval 0 (mvTranslateEquiv p f) = MvPolynomial.eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mvTranslateEquiv]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    simp

/-- Partial differentiation `MvPolynomial.pderiv j` commutes with `mvTranslateEquiv p`. -/
theorem pderiv_mvTranslateEquiv {r : ℕ} (p : Fin r → k) (j : Fin r)
    (f : MvPolynomial (Fin r) k) :
    MvPolynomial.pderiv j (mvTranslateEquiv p f) =
      mvTranslateEquiv p (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mvTranslateEquiv]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.pderiv_mul, hf, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    congr 1
    congr 1
    rw [mvTranslateEquiv_X, map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, add_zero]
    by_cases hji : i = j
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

private theorem mem_mvMaxIdeal_zero_pow_iff {r : ℕ} (N : ℕ) (f : MvPolynomial (Fin r) k) :
    f ∈ mvMaxIdeal (0 : Fin r → k) ^ N ↔
      ∀ s ∈ f.support, N ≤ s.sum (fun _ e ↦ e) := by
  have hm0 : mvMaxIdeal (0 : Fin r → k) = Ideal.span (Set.range MvPolynomial.X) := by
    ext g
    rw [mem_mvMaxIdeal_iff]
    constructor
    · intro hg
      rw [g.as_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      by_cases hs0 : s = 0
      · exfalso
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← hs0] at hg
        exact (MvPolynomial.mem_support_iff.mp hs) hg
      · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 :=
          Classical.not_forall.mp fun hall ↦ hs0 (Finsupp.ext hall)
        have hs_eq : s = s - Finsupp.single i 1 + Finsupp.single i 1 := by
          ext l
          by_cases hli : l = i
          · subst hli; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [hli]
        have hmon : MvPolynomial.monomial s (g.coeff s) =
            MvPolynomial.monomial (s - Finsupp.single i 1) (g.coeff s) *
              MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hs_eq]
        rw [hmon]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · intro hg
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ by subst hi; simp) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hg
  constructor
  · intro hf
    rw [hm0] at hf
    induction N generalizing f with
    | zero => intro s _; exact Nat.zero_le _
    | succ N ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on' (r := f) ?_ ?_ hf
      · intro a ha b hb s hs
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
        obtain ⟨⟨t, u⟩, htu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        rw [Finset.mem_antidiagonal] at htu
        dsimp only at htu
        have ht : t ∈ a.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hu : u ∈ b.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
        have hN := ih a ha t ht
        have hu1 : 1 ≤ u.sum (fun _ e ↦ e) := by
          have hb0 : MvPolynomial.eval 0 b = 0 := by rw [← mem_mvMaxIdeal_iff, hm0]; exact hb
          by_contra hlt
          have hu0 : u = 0 := Finsupp.ext fun i ↦ by
            by_cases hui : u i = 0
            · exact hui
            · have hle : u i ≤ u.sum (fun _ e ↦ e) :=
                Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hui)
              omega
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← hu0] at hb0
          exact (MvPolynomial.mem_support_iff.mp hu) hb0
        rw [← htu, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        omega
      · intro a b _ _ ha hb s hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsa | hsb
        · exact ha s hsa
        · exact hb s hsb
  · intro hf
    rw [hm0, f.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hmon_pow : ∀ (d : Fin r →₀ ℕ),
        MvPolynomial.monomial d (1 : k) ∈ Ideal.span (Set.range MvPolynomial.X) ^
          (d.sum fun _ e ↦ e) := by
      intro d
      induction d using Finsupp.induction with
      | zero => simp
      | single_add i e d _ _ ih =>
        have hsum : (Finsupp.single i e + d).sum (fun _ n ↦ n) = e + d.sum (fun _ n ↦ n) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        rw [hsum, pow_add]
        have hmul : MvPolynomial.monomial (Finsupp.single i e + d) (1 : k) =
            MvPolynomial.monomial (Finsupp.single i e) (1 : k) * MvPolynomial.monomial d (1 : k) :=
          by rw [MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hmul]
        refine Ideal.mul_mem_mul ?_ ih
        rw [← MvPolynomial.X_pow_eq_monomial]
        exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range.mpr ⟨i, rfl⟩)) e
    have hle := Ideal.pow_le_pow_right (I := Ideal.span (Set.range
      (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k))) (hf s hs)
    rw [show MvPolynomial.monomial s (f.coeff s) =
      MvPolynomial.C (f.coeff s) * MvPolynomial.monomial s 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one]]
    exact Ideal.mul_mem_left _ _ (hle (hmon_pow s))

/-- **Jacobian Regular Sequence Criterion**: if `h : Fin r → MvPolynomial (Fin r) k` vanishes at
`p` and its `r × r` Jacobian matrix at `p` has nonzero determinant, then `h` is a regular sequence
in `Localization.AtPrime (mvMaxIdeal p)`. -/
theorem isRegSeq_atPrime_of_jacobian_isUnit {r : ℕ} (p : Fin r → k)
    (h : Fin r → MvPolynomial (Fin r) k) (h0 : ∀ i, MvPolynomial.eval p (h i) = 0)
    (hdet : (Matrix.of fun i j : Fin r ↦
      MvPolynomial.eval p (MvPolynomial.pderiv j (h i))).det ≠ 0) :
    IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime (mvMaxIdeal p)) ∘ h) := by
  classical
  -- Reduce to `p = 0` via the translation equivalence `mvTranslateEquiv p`.
  let P := MvPolynomial (Fin r) k
  let e : P ≃+* P := (mvTranslateEquiv p).toRingEquiv
  let h' : Fin r → P := fun i ↦ e (h i)
  have h'0 : ∀ i, MvPolynomial.eval 0 (h' i) = 0 := fun i ↦
    (eval_zero_mvTranslateEquiv p (h i)).trans (h0 i)
  have h'det : (Matrix.of fun i j : Fin r ↦
      MvPolynomial.eval 0 (MvPolynomial.pderiv j (h' i))).det ≠ 0 := by
    convert hdet using 2
    ext i j
    simp only [Matrix.of_apply, h', e, AlgEquiv.coe_toRingEquiv]
    rw [pderiv_mvTranslateEquiv, eval_zero_mvTranslateEquiv]
  have he_prime : Ideal.comap e.toRingHom (mvMaxIdeal (0 : Fin r → k)) = mvMaxIdeal p := by
    ext f
    change MvPolynomial.eval 0 (mvTranslateEquiv p f) = 0 ↔ MvPolynomial.eval p f = 0
    rw [eval_zero_mvTranslateEquiv]
  have hmap_pc :
      Submonoid.map e.toMonoidHom (mvMaxIdeal p).primeCompl =
        (mvMaxIdeal (0 : Fin r → k)).primeCompl := by
    ext f
    simp only [Submonoid.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩ hmem
      exact hg (he_prime ▸ hmem)
    · intro hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      intro hmem
      have hmem' : e.symm f ∈ Ideal.comap e.toRingHom (mvMaxIdeal (0 : Fin r → k)) :=
        he_prime.symm ▸ hmem
      have hfe : e (e.symm f) ∈ mvMaxIdeal (0 : Fin r → k) := hmem'
      rw [e.apply_symm_apply] at hfe
      exact hf hfe
  let eloc : Localization.AtPrime (mvMaxIdeal p) ≃+*
      Localization.AtPrime (mvMaxIdeal (0 : Fin r → k)) :=
    IsLocalization.ringEquivOfRingEquiv (M := (mvMaxIdeal p).primeCompl)
      (T := (mvMaxIdeal (0 : Fin r → k)).primeCompl)
      (Localization.AtPrime (mvMaxIdeal p))
      (Localization.AtPrime (mvMaxIdeal (0 : Fin r → k))) e hmap_pc
  suffices hzero :
      ∀ (h' : Fin r → MvPolynomial (Fin r) k), (∀ i, MvPolynomial.eval 0 (h' i) = 0) →
        (Matrix.of fun i j : Fin r ↦
          MvPolynomial.eval 0 (MvPolynomial.pderiv j (h' i))).det ≠ 0 →
        IsRegSeq (algebraMap (MvPolynomial (Fin r) k)
          (Localization.AtPrime (mvMaxIdeal (0 : Fin r → k))) ∘ h') by
    convert (hzero h' h'0 h'det).of_equiv eloc.symm using 1
    funext i
    simp only [Function.comp_apply, h']
    apply eloc.injective
    rw [eloc.apply_symm_apply]
    exact IsLocalization.ringEquivOfRingEquiv_eq hmap_pc (h i)
  clear h' h'0 h'det eloc hmap_pc he_prime e p h h0 hdet P
  intro h' h'0 h'det
  let m0 : Ideal (MvPolynomial (Fin r) k) := mvMaxIdeal (0 : Fin r → k)
  let R := Localization.AtPrime m0
  let mR : Ideal R := IsLocalRing.maximalIdeal R
  let J : Matrix (Fin r) (Fin r) k :=
    Matrix.of fun i j ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv j (h' i))
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr h'det
  have hh'_lin : ∀ i : Fin r,
      h' i - ∑ j : Fin r, MvPolynomial.C (J i j) * MvPolynomial.X j ∈ m0 ^ 2 := by
    intro i
    rw [mem_mvMaxIdeal_zero_pow_iff]
    intro s hs
    by_contra hlt
    have hle1 : s.sum (fun _ e ↦ e) ≤ 1 := by omega
    by_cases hs0 : s = 0
    · subst hs0
      have hc0 : (h' i - ∑ j : Fin r, MvPolynomial.C (J i j) *
          MvPolynomial.X j).coeff 0 = 0 := by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← MvPolynomial.constantCoeff_eq,
          ← MvPolynomial.eval_zero, h'0 i, MvPolynomial.coeff_sum]
        have hsum0 : ∑ j : Fin r, (MvPolynomial.C (J i j) * MvPolynomial.X j).coeff 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            have hne : Finsupp.single j 1 ≠ (0 : Fin r →₀ ℕ) :=
              Finsupp.single_ne_zero.mpr one_ne_zero
            simp [hne]
        rw [hsum0, sub_self]
      exact (MvPolynomial.mem_support_iff.mp hs) hc0
    · obtain ⟨j, hj⟩ : ∃ j, s = Finsupp.single j 1 := by
        obtain ⟨j, hj0⟩ : ∃ j, s j ≠ 0 :=
          Classical.not_forall.mp fun hall ↦ hs0 (Finsupp.ext hall)
        refine ⟨j, Finsupp.ext fun l ↦ ?_⟩
        by_cases hlj : l = j
        · subst hlj
          have : s l ≤ s.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (f := fun a ↦ s a) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj0)
          simp only [Finsupp.single_eq_same]; omega
        · simp only [Finsupp.single_eq_of_ne hlj]
          by_contra hne
          have hsub : ({j, l} : Finset (Fin r)) ⊆ s.support := fun a ha ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact Finsupp.mem_support_iff.mpr hj0
            · rw [Finset.mem_singleton.mp ha']; exact Finsupp.mem_support_iff.mpr hne
          have hpair : s j + s l ≤ s.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum, ← Finset.sum_pair (Ne.symm hlj)]
            exact Finset.sum_le_sum_of_subset (f := fun a ↦ s a) hsub
          omega
      subst hj
      have hc1 : (h' i - ∑ l : Fin r, MvPolynomial.C (J i l) * MvPolynomial.X l).coeff
          (Finsupp.single j 1) = 0 := by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_sum,
          Finset.sum_eq_single j]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          simp only [↓reduceIte, mul_one]
          have hpd : MvPolynomial.eval 0 (MvPolynomial.pderiv j (h' i)) =
              (h' i).coeff (Finsupp.single j 1) := by
            rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
            simp
          rw [show J i j = MvPolynomial.eval 0 (MvPolynomial.pderiv j (h' i)) from rfl,
            hpd, sub_self]
        · intro l _ hlj
          have hne : Finsupp.single l 1 ≠ Finsupp.single j 1 :=
            fun heq ↦ hlj ((Finsupp.single_left_inj one_ne_zero).mp heq)
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      exact (MvPolynomial.mem_support_iff.mp hs) hc1
  let psi : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k := MvPolynomial.aeval h'
  have hpsi_m0 : ∀ N : ℕ, ∀ f ∈ m0 ^ N, psi f ∈ m0 ^ N := by
    have hev : ∀ g : MvPolynomial (Fin r) k,
        MvPolynomial.eval 0 (psi g) =
          MvPolynomial.eval (fun i ↦ MvPolynomial.eval 0 (h' i)) g := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C a => simp [psi, MvPolynomial.algebraMap_eq]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha]; simp [psi]
    have hpsi1 : ∀ g ∈ m0, psi g ∈ m0 := by
      intro g hg
      rw [mem_mvMaxIdeal_iff] at hg ⊢
      rw [hev g, show (fun i ↦ MvPolynomial.eval 0 (h' i)) = 0 from funext h'0]
      exact hg
    intro N f hf
    induction N generalizing f with
    | zero => simp
    | succ N ih =>
      rw [pow_succ] at hf ⊢
      refine Submodule.mul_induction_on' (r := f) ?_ ?_ hf
      · intro a ha b hb; rw [map_mul]; exact Ideal.mul_mem_mul (ih a ha) (hpsi1 b hb)
      · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
  have hX_mem : ∀ j : Fin r, MvPolynomial.X j -
      psi (∑ i : Fin r, MvPolynomial.C (J⁻¹ j i) * MvPolynomial.X i) ∈ m0 ^ 2 := by
    intro j
    have heq : MvPolynomial.X j -
        psi (∑ i : Fin r, MvPolynomial.C (J⁻¹ j i) * MvPolynomial.X i) =
        -∑ i : Fin r, MvPolynomial.C (J⁻¹ j i) *
          (h' i - ∑ l : Fin r, MvPolynomial.C (J i l) * MvPolynomial.X l) := by
      simp only [psi, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, mul_sub, Finset.sum_sub_distrib, neg_sub]
      congr 1
      have hmul : ∑ i : Fin r, ∑ l : Fin r, MvPolynomial.C (J⁻¹ j i) *
          (MvPolynomial.C (J i l) * MvPolynomial.X l) = MvPolynomial.X j := by
        rw [Finset.sum_comm]
        trans ∑ l : Fin r, MvPolynomial.C ((J⁻¹ * J) j l) * MvPolynomial.X l
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← map_mul]
        · rw [Matrix.nonsing_inv_mul J hJ_unit, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Matrix.one_apply_ne (Ne.symm hlj)]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
      simp only [Finset.mul_sum]; exact hmul.symm
    rw [heq]
    exact Submodule.neg_mem _ (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hh'_lin i))
  have hpsi_surj_pow : ∀ (N : ℕ) (f : MvPolynomial (Fin r) k), ∃ g : MvPolynomial (Fin r) k,
      f - psi g ∈ m0 ^ N := by
    intro N
    induction N with
    | zero => intro f; exact ⟨0, by simp⟩
    | succ N ih =>
      intro f
      obtain ⟨g₀, hg₀⟩ := ih f
      have hmon_lift : ∀ s : Fin r →₀ ℕ, N ≤ s.sum (fun _ e ↦ e) →
          ∃ q : MvPolynomial (Fin r) k, MvPolynomial.monomial s (1 : k) - psi q ∈ m0 ^ (N + 1) := by
        intro s hs
        let L : Fin r → MvPolynomial (Fin r) k :=
          fun j ↦ ∑ i : Fin r, MvPolynomial.C (J⁻¹ j i) * MvPolynomial.X i
        refine ⟨∏ j ∈ s.support, L j ^ s j, ?_⟩
        rw [show MvPolynomial.monomial s (1 : k) = ∏ j ∈ s.support, MvPolynomial.X j ^ s j by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]; rfl, map_prod]
        have hprod_mem : ∀ (t : Finset (Fin r)) (a : Fin r → MvPolynomial (Fin r) k),
            (∀ l ∈ t, a l ∈ m0) → ∏ l ∈ t, a l ^ s l ∈ m0 ^ (t.sum fun l ↦ s l) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intros; simp
          | insert l t' hl iht' =>
            intro a ha
            rw [Finset.prod_insert hl, Finset.sum_insert hl, pow_add]
            exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha l (Finset.mem_insert_self l t')) _)
              (iht' a fun x hx ↦ ha x (Finset.mem_insert_of_mem hx))
        have hstep_prod : ∀ (t : Finset (Fin r)) (a b : Fin r → MvPolynomial (Fin r) k),
            (∀ j ∈ t, a j ∈ m0) → (∀ j ∈ t, b j ∈ m0) →
            (∀ j ∈ t, a j - b j ∈ m0 ^ 2) →
            (∏ j ∈ t, a j ^ s j) - (∏ j ∈ t, b j ^ s j) ∈
              m0 ^ (t.sum (fun j ↦ s j) + 1) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intros; simp
          | insert j t hj iht =>
            intro a b ha hb hab
            rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
            have hpow_diff : ∀ n : ℕ, a j ^ n - b j ^ n ∈ m0 ^ (n + 1) := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [show a j ^ (n + 1) - b j ^ (n + 1) =
                  (a j - b j) * a j ^ n + b j * (a j ^ n - b j ^ n) by ring]
                refine Ideal.add_mem _ ?_ ?_
                · have hle : m0 ^ 2 * m0 ^ n ≤ m0 ^ (n + 1 + 1) := by
                    rw [← pow_add, show 2 + n = n + 1 + 1 by omega]
                  exact hle (Ideal.mul_mem_mul (hab j (Finset.mem_insert_self j t))
                    (Ideal.pow_mem_pow (ha j (Finset.mem_insert_self j t)) n))
                · have hle : m0 * m0 ^ (n + 1) ≤ m0 ^ (n + 1 + 1) := by rw [← pow_succ']
                  exact hle (Ideal.mul_mem_mul (hb j (Finset.mem_insert_self j t)) ihn)
            rw [show a j ^ s j * ∏ l ∈ t, a l ^ s l - b j ^ s j * ∏ l ∈ t, b l ^ s l =
              (a j ^ s j - b j ^ s j) * ∏ l ∈ t, a l ^ s l +
                b j ^ s j * ((∏ l ∈ t, a l ^ s l) - ∏ l ∈ t, b l ^ s l) by ring]
            refine Ideal.add_mem _ ?_ ?_
            · have hle : m0 ^ (s j + 1) * m0 ^ (t.sum fun l ↦ s l) ≤
                  m0 ^ (s j + (t.sum fun l ↦ s l) + 1) := by
                rw [← pow_add, show s j + 1 + t.sum (fun l ↦ s l) =
                  s j + t.sum (fun l ↦ s l) + 1 by omega]
              exact hle (Ideal.mul_mem_mul (hpow_diff (s j))
                (hprod_mem t a fun l hl ↦ ha l (Finset.mem_insert_of_mem hl)))
            · have hle : m0 ^ s j * m0 ^ ((t.sum fun l ↦ s l) + 1) ≤
                  m0 ^ (s j + (t.sum fun l ↦ s l) + 1) := by
                rw [← pow_add, show s j + (t.sum (fun l ↦ s l) + 1) =
                  s j + t.sum (fun l ↦ s l) + 1 by omega]
              exact hle (Ideal.mul_mem_mul
                (Ideal.pow_mem_pow (hb j (Finset.mem_insert_self j t)) (s j))
                (iht a b (fun l hl ↦ ha l (Finset.mem_insert_of_mem hl))
                  (fun l hl ↦ hb l (Finset.mem_insert_of_mem hl))
                  (fun l hl ↦ hab l (Finset.mem_insert_of_mem hl))))
        have hres := hstep_prod s.support MvPolynomial.X (fun j ↦ psi (L j))
          (fun j _ ↦ by change MvPolynomial.X j ∈ mvMaxIdeal 0; rw [mem_mvMaxIdeal_iff]; simp)
          (fun j _ ↦ by
            have hLj : L j ∈ m0 := Ideal.sum_mem _ fun i _ ↦
              Ideal.mul_mem_left _ _
                (by change MvPolynomial.X i ∈ mvMaxIdeal 0; rw [mem_mvMaxIdeal_iff]; simp)
            simpa using hpsi_m0 1 (L j) (by simpa using hLj))
          (fun j _ ↦ hX_mem j)
        simp only [map_pow] at hres ⊢
        exact Ideal.pow_le_pow_right (by change N + 1 ≤ s.sum (fun _ e ↦ e) + 1; omega) hres
      have hsupp := (mem_mvMaxIdeal_zero_pow_iff N (f - psi g₀)).mp hg₀
      choose q hq using fun s : {s // s ∈ (f - psi g₀).support} ↦
        hmon_lift s.1 (hsupp s.1 s.2)
      refine ⟨g₀ + ∑ s ∈ (f - psi g₀).support.attach,
        MvPolynomial.C ((f - psi g₀).coeff s.1) * q s, ?_⟩
      have hdiff : f - psi (g₀ + ∑ s ∈ (f - psi g₀).support.attach,
          MvPolynomial.C ((f - psi g₀).coeff s.1) * q s) =
          ∑ s ∈ (f - psi g₀).support.attach,
            MvPolynomial.C ((f - psi g₀).coeff s.1) *
              (MvPolynomial.monomial s.1 (1 : k) - psi (q s)) := by
        have hdecomp : f - psi g₀ = ∑ s ∈ (f - psi g₀).support.attach,
            MvPolynomial.C ((f - psi g₀).coeff s.1) *
              MvPolynomial.monomial s.1 (1 : k) := by
          conv_lhs => rw [(f - psi g₀).as_sum]
          rw [← Finset.sum_attach]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [map_add, sub_add_eq_sub_sub, map_sum]
        conv_lhs => arg 1; rw [hdecomp]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by
          simp only [psi, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_sub]
      rw [hdiff]
      exact Ideal.sum_mem _ fun s _ ↦ Ideal.mul_mem_left _ _ (hq s)
  have hpsi_inj_pow : ∀ (N : ℕ) (g : MvPolynomial (Fin r) k), psi g ∈ m0 ^ N → g ∈ m0 ^ N := by
    intro N
    have hfin : FiniteDimensional k (MvPolynomial (Fin r) k ⧸ m0 ^ N) := by
      have hsurj : Function.Surjective
          ((Ideal.Quotient.mkₐ k (m0 ^ N)).toLinearMap.comp
            (MvPolynomial.restrictTotalDegree (Fin r) k N).subtype) := by
        rintro ⟨f⟩
        let f' : MvPolynomial (Fin r) k :=
          ∑ s ∈ f.support.filter (fun s ↦ s.sum (fun _ e ↦ e) ≤ N),
            MvPolynomial.monomial s (f.coeff s)
        have hf'_mem : f' ∈ MvPolynomial.restrictTotalDegree (Fin r) k N :=
          Submodule.sum_mem _ fun s hs ↦ by
            rw [MvPolynomial.mem_restrictTotalDegree]
            exact (MvPolynomial.totalDegree_monomial_le s (f.coeff s)).trans
              (Finset.mem_filter.mp hs).2
        refine ⟨⟨f', hf'_mem⟩, ?_⟩
        change Ideal.Quotient.mk (m0 ^ N) f' = Ideal.Quotient.mk (m0 ^ N) f
        rw [Ideal.Quotient.eq, mem_mvMaxIdeal_zero_pow_iff]
        intro s hs
        by_contra hlt
        have hle : s.sum (fun _ e ↦ e) ≤ N := by omega
        have hcf' : f'.coeff s = f.coeff s := by
          simp only [f', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          by_cases hsf : s ∈ f.support
          · rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [hts]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hsf, hle⟩) hnot
          · rw [MvPolynomial.notMem_support_iff.mp hsf]
            exact Finset.sum_eq_zero fun t ht ↦ by
              have hts : t ≠ s := fun h ↦ hsf (h ▸ (Finset.mem_filter.mp ht).1)
              simp [hts]
        exact (MvPolynomial.mem_support_iff.mp hs)
          (by rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcf', sub_self])
      exact Module.Finite.of_surjective _ hsurj
    let φ : (MvPolynomial (Fin r) k ⧸ m0 ^ N) →ₗ[k] (MvPolynomial (Fin r) k ⧸ m0 ^ N) :=
      (Ideal.Quotient.liftₐ (m0 ^ N) ((Ideal.Quotient.mkₐ k (m0 ^ N)).comp psi)
        (fun f hf ↦ by
          change Ideal.Quotient.mk (m0 ^ N) (psi f) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hpsi_m0 N f hf))).toLinearMap
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨f⟩
      obtain ⟨g, hg⟩ := hpsi_surj_pow N f
      refine ⟨Ideal.Quotient.mk (m0 ^ N) g, ?_⟩
      change Ideal.Quotient.mk (m0 ^ N) (psi g) = Ideal.Quotient.mk (m0 ^ N) f
      rw [Ideal.Quotient.eq, ← Ideal.neg_mem_iff, neg_sub]
      exact hg
    have hφ_inj : Function.Injective φ := LinearMap.injective_iff_surjective.mpr hφ_surj
    intro g hg
    have h0 : φ (Ideal.Quotient.mk (m0 ^ N) g) = 0 := by
      change Ideal.Quotient.mk (m0 ^ N) (psi g) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hφ_inj (h0.trans (map_zero φ).symm))
  -- Prove `IsRegSeq` in `R = Localization.AtPrime m0` via Krull intersection.
  intro j y hy
  let IjR : Ideal R := Ideal.span {(algebraMap (MvPolynomial (Fin r) k) R ∘ h') i | i < j}
  suffices hall : ∀ N : ℕ, y ∈ IjR ⊔ mR ^ N by
    have hle : IjR ≤ mR := by
      rw [Ideal.span_le]
      rintro _ ⟨i, _, rfl⟩
      change algebraMap (MvPolynomial (Fin r) k) R (h' i) ∈ IsLocalRing.maximalIdeal R
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R m0]
      exact h'0 i
    have hIjR_ne : IjR ≠ ⊤ := fun htop ↦
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hle))
    let _ : IsNoetherianRing R :=
      IsLocalization.isNoetherianRing m0.primeCompl R inferInstance
    let _ : Nontrivial (R ⧸ IjR) := Ideal.Quotient.nontrivial_iff.mpr hIjR_ne
    let _ : IsLocalRing (R ⧸ IjR) := IsLocalRing.of_surjective' (Ideal.Quotient.mk IjR)
      Ideal.Quotient.mk_surjective
    let mQ : Ideal (R ⧸ IjR) := Ideal.map (Ideal.Quotient.mk IjR) mR
    have hmQ_ne : mQ ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : R ⧸ IjR) ∈ mQ := htop.symm ▸ Submodule.mem_top
      obtain ⟨r₀, hr₀, hr1⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
      have h1m : (1 : R) ∈ mR := by
        simpa using Ideal.sub_mem mR hr₀ (hle (Ideal.Quotient.eq.mp hr1))
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem mR h1m isUnit_one)
    have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing mQ hmQ_ne
    have hyQ : Ideal.Quotient.mk IjR y ∈ ⨅ N : ℕ, mQ ^ N := by
      rw [Ideal.mem_iInf]
      intro N
      rcases Submodule.mem_sup.mp (hall N) with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb
    rw [hinf, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hyQ
    exact hyQ
  intro N
  obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq m0.primeCompl y
  have hmap_Ij := map_span_lt (algebraMap (MvPolynomial (Fin r) k) R) h' j
  rw [← hmap_Ij] at hy
  have hy' : IsLocalization.mk' R (a * h' j) ⟨s, hs⟩ ∈
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) R) (Ideal.span {h' i | i < j}) := by
    convert hy using 1
    rw [Function.comp_apply, IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc,
      mul_comm (algebraMap (MvPolynomial (Fin r) k) R (h' j)), ← mul_assoc,
      ← IsLocalization.mk'_eq_mul_mk'_one]
  rw [IsLocalization.mk'_mem_map_algebraMap_iff m0.primeCompl] at hy'
  obtain ⟨t, ht, hmem⟩ := hy'
  have hta_mul : (t * a) * h' j ∈
      Ideal.span (Set.range fun i : {i : Fin r // i < j} ↦ h' i.1) := by
    have : Set.range (fun i : {i : Fin r // i < j} ↦ h' i.1) = {h' i | i < j} := by ext z; simp
    rw [this]; simpa [mul_assoc] using hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hta_mul
  obtain ⟨f, hf⟩ := hpsi_surj_pow (N + 1) (t * a)
  choose v hv using fun i : {i : Fin r // i < j} ↦ hpsi_surj_pow (N + 1) (u i)
  have hrel : psi (f * MvPolynomial.X j -
      ∑ i : {i : Fin r // i < j}, v i * MvPolynomial.X i.1) ∈ m0 ^ (N + 1) := by
    have hdiff : psi (f * MvPolynomial.X j -
        ∑ i : {i : Fin r // i < j}, v i * MvPolynomial.X i.1) =
        -(t * a - psi f) * h' j +
          ∑ i : {i : Fin r // i < j}, (u i - psi (v i)) * h' i.1 := by
      simp only [psi, map_sub, map_mul, map_sum, MvPolynomial.aeval_X, sub_mul,
        Finset.sum_sub_distrib, hu]
      ring
    rw [hdiff]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hf))
      (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hv i))
  have hker := hpsi_inj_pow (N + 1) _ hrel
  let f_rem : MvPolynomial (Fin r) k := ∑ s ∈ f.support.filter (fun s ↦ ∀ i < j, s i = 0),
    MvPolynomial.monomial s (f.coeff s)
  have hf_div : f - f_rem ∈ Ideal.span {MvPolynomial.X i | i < j} := by
    have hdecomp : f - f_rem = ∑ s ∈ f.support.filter (fun s ↦ ¬ ∀ i < j, s i = 0),
        MvPolynomial.monomial s (f.coeff s) := by
      have hpart := Finset.sum_filter_add_sum_filter_not f.support (fun s ↦ ∀ i < j, s i = 0)
        (fun s ↦ MvPolynomial.monomial s (f.coeff s))
      rw [← f.as_sum] at hpart
      exact sub_eq_of_eq_add' hpart.symm
    rw [hdecomp]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    obtain ⟨i, hi_not⟩ := Classical.not_forall.mp (Finset.mem_filter.mp hs).2
    obtain ⟨hi, hne⟩ := Classical.not_imp.mp hi_not
    have hs_eq : s = s - Finsupp.single i 1 + Finsupp.single i 1 := by
      ext l
      by_cases hli : l = i
      · subst hli; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [hli]
    have hmon : MvPolynomial.monomial s (f.coeff s) =
        MvPolynomial.monomial (s - Finsupp.single i 1) (f.coeff s) *
          MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hs_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  have hf_rem_pow : f_rem ∈ m0 ^ N := by
    rw [mem_mvMaxIdeal_zero_pow_iff]
    intro s hs
    have hsf_filt : s ∈ f.support.filter (fun s ↦ ∀ i < j, s i = 0) := by
      by_contra hnot
      have hc : f_rem.coeff s = 0 := by
        simp only [f_rem, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun x hx ↦ by
          have hne : x ≠ s := fun h ↦ hnot (h ▸ hx)
          simp [hne]
      exact (MvPolynomial.mem_support_iff.mp hs) hc
    have hs_zero : ∀ i < j, s i = 0 := (Finset.mem_filter.mp hsf_filt).2
    have hcs_ne : f.coeff s ≠ 0 :=
      MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hsf_filt).1
    let s' : Fin r →₀ ℕ := s + Finsupp.single j 1
    have hcoeff_s' : (f * MvPolynomial.X j -
        ∑ i : {i : Fin r // i < j}, v i * MvPolynomial.X i.1).coeff s' = f.coeff s := by
      have hj_mem : j ∈ s'.support := Finsupp.mem_support_iff.mpr (by simp [s'])
      have hsub_j : s' - Finsupp.single j 1 = s := by ext l; simp [s']
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_mul_X', hsub_j]
      simp only [hj_mem, ↓reduceIte]
      have hsum0 : (∑ i : {i : Fin r // i < j}, v i * MvPolynomial.X i.1).coeff s' = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [MvPolynomial.coeff_mul_X']
        have hnot : i.1 ∉ s'.support := Finsupp.notMem_support_iff.mpr
          (by simp [s', hs_zero i.1 i.2, Finsupp.single_eq_of_ne (ne_of_lt i.2)])
        simp [hnot]
      rw [hsum0, sub_zero]
    have hs'_supp : s' ∈ (f * MvPolynomial.X j -
        ∑ i : {i : Fin r // i < j}, v i * MvPolynomial.X i.1).support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff_s'.symm ▸ hcs_ne)
    have hdeg := (mem_mvMaxIdeal_zero_pow_iff (N + 1) _).mp hker s' hs'_supp
    have hsum_s' : s'.sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [s', Finset.sum_add_distrib]
    omega
  have hta_mem : t * a ∈ Ideal.span {h' i | i < j} ⊔ m0 ^ N := by
    rw [show t * a = psi (f - f_rem) + ((t * a - psi f) + psi f_rem) by rw [map_sub]; ring]
    refine Submodule.add_mem_sup ?_ (Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) hf)
      (hpsi_m0 N f_rem hf_rem_pow))
    refine Submodule.span_induction
      (fun _ ⟨i, hi, heq⟩ ↦ heq ▸ Ideal.subset_span ⟨i, hi, by simp [psi]⟩) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun w _ _ hb ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) hf_div
  rcases Submodule.mem_sup.mp hta_mem with ⟨u₀, hu₀, v₀, hv₀, hta_eq⟩
  obtain ⟨ut, hut⟩ := IsLocalization.map_units R ⟨t, ht⟩
  obtain ⟨us, hus⟩ := IsLocalization.map_units R ⟨s, hs⟩
  have hy_eq : IsLocalization.mk' R a ⟨s, hs⟩ =
      ((ut⁻¹ : Rˣ) : R) * ((us⁻¹ : Rˣ) : R) *
        algebraMap (MvPolynomial (Fin r) k) R (t * a) := by
    rw [map_mul]
    have h1 : IsLocalization.mk' R a ⟨s, hs⟩ =
        ((us⁻¹ : Rˣ) : R) * algebraMap (MvPolynomial (Fin r) k) R a := by
      apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
      calc algebraMap (MvPolynomial (Fin r) k) R a
          = ((us : R) * ((us⁻¹ : Rˣ) : R)) * algebraMap (MvPolynomial (Fin r) k) R a := by
            rw [Units.mul_inv, one_mul]
        _ = ((us⁻¹ : Rˣ) : R) * algebraMap (MvPolynomial (Fin r) k) R a *
              algebraMap (MvPolynomial (Fin r) k) R s := by rw [hus]; ring
    rw [h1]
    calc ((us⁻¹ : Rˣ) : R) * algebraMap (MvPolynomial (Fin r) k) R a
        = (((ut⁻¹ : Rˣ) : R) * (ut : R)) *
            (((us⁻¹ : Rˣ) : R) * algebraMap (MvPolynomial (Fin r) k) R a) := by
          rw [Units.inv_mul, one_mul]
      _ = ((ut⁻¹ : Rˣ) : R) * ((us⁻¹ : Rˣ) : R) *
            (algebraMap (MvPolynomial (Fin r) k) R t *
              algebraMap (MvPolynomial (Fin r) k) R a) := by rw [hut]; ring
  rw [hy_eq, ← hta_eq, map_add, mul_add]
  refine Submodule.add_mem_sup ?_ ?_
  · dsimp only [IjR]
    rw [← hmap_Ij]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hu₀)
  · have hm0_le : Ideal.map (algebraMap (MvPolynomial (Fin r) k) R) m0 ≤ mR := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      change algebraMap (MvPolynomial (Fin r) k) R z ∈ IsLocalRing.maximalIdeal R
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff R m0]
    have hpow_le : ∀ n : ℕ, Ideal.map (algebraMap (MvPolynomial (Fin r) k) R) m0 ^ n ≤ mR ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ihn hm0_le
    have hvR : algebraMap (MvPolynomial (Fin r) k) R v₀ ∈ mR ^ N :=
      hpow_le N
        (Ideal.map_pow (algebraMap (MvPolynomial (Fin r) k) R) m0 N ▸ Ideal.mem_map_of_mem _ hv₀)
    exact Ideal.mul_mem_left _ _ hvR

end JacobianRegularSequence

end AlgebraicGeometry
