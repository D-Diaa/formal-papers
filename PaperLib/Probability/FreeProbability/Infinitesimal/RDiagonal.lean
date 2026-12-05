module

public import PaperLib.Probability.FreeProbability.Infinitesimal.Cumulant
import PaperLib.Probability.FreeProbability.HaarUnitary
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Infinitesimal R-Diagonal and Infinitesimally Even Elements

The algebraic and combinatorial theory of infinitesimal `R`-diagonal elements and
infinitesimally even elements in an infinitesimal `*`-probability space `(A, φ, φ')` over a
commutative ring `R`, following Mingo–Tseng (arXiv:2308.02064, §4) and Février–Nica (2010).

1. **Infinitesimal `R`-diagonal and infinitesimally even elements**:
   `IsInfinitesimalRDiagonal φ φ' a` (requiring `IsRDiagonal φ a`, `φ' 1 = 0`, and vanishing of
   infinitesimal free cumulants `κ'_n` on all non-even-alternating `*`-words in `a` and `star a`),
   `infRDiagonalDeterminingSequence φ φ' a c n` (the even alternating cumulants `α'_n`, `β'_n`),
   adjoint/scaling symmetries, selfadjoint characterization, and `IsInfinitesimallyEven φ φ' a`
   (evenness under `φ`, `φ' 1 = 0`, and vanishing of odd moments under `φ'`, with odd-cumulant
   characterization and closure under infinitesimal free sums).
2. **Adjoint-product cumulants**: `infFreeCumulant_mul_star_const_eq_sum_pair`,
   `infFreeCumulant_star_mul_const_eq_sum_pair`, and the `NC(n)` Leibniz expansion of
   `κ'_n(a * star a, …, a * star a)` and `κ'_n(star a * a, …, star a * a)` in terms of
   `(α_m, β_m)` and `(α'_m, β'_m)`.
3. **Product closure**: `IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_right`,
   `IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_left`, and
   `IsStarInfinitesimalFreeElements.isInfinitesimalRDiagonal_mul` showing that the product of an
   infinitesimally `R`-diagonal element with an element from an infinitesimally free `*`-subalgebra
   remains infinitesimally `R`-diagonal.
4. **Non-vacuity and non-tautology witnesses**: explicit witnesses on the non-commutative
   `*`-algebra `ℚ × Matrix (Fin 2) (Fin 2) ℚ` and on `Polynomial ℚ`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsInfinitesimalRDiagonal`,
  `PaperLib.ProbabilityTheory.infRDiagonalDeterminingSequence`,
  `PaperLib.ProbabilityTheory.isInfinitesimalRDiagonal_iff_of_isSelfAdjoint`: infinitesimal
  `R`-diagonal elements, their determining sequences, and symmetries.
* `PaperLib.ProbabilityTheory.IsInfinitesimallyEven`,
  `PaperLib.ProbabilityTheory.isInfinitesimallyEven_iff_infFreeCumulant_two_mul_add_one`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFree.isInfinitesimallyEven_sum`: infinitesimally even
  elements, odd-cumulant characterization, and closure under infinitesimal free sums.
* `PaperLib.ProbabilityTheory.infFreeCumulant_mul_star_const_eq_sum_pair`,
  `PaperLib.ProbabilityTheory.infFreeCumulant_star_mul_const_eq_sum_pair`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalRDiagonal.infFreeCumulant_mul_star_const`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalRDiagonal.infFreeCumulant_star_mul_const`:
  adjoint-product infinitesimal free cumulant formulas.
* `PaperLib.ProbabilityTheory.IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_right`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_left`,
  `PaperLib.ProbabilityTheory.IsStarInfinitesimalFreeElements.isInfinitesimalRDiagonal_mul`:
  closure of infinitesimal `R`-diagonality under multiplication by infinitesimally free
  `*`-elements.
* `PaperLib.ProbabilityTheory.exists_isInfinitesimalRDiagonal_matrix`,
  `PaperLib.ProbabilityTheory.exists_isInfinitesimallyEven_polynomial`: non-vacuity and
  non-tautology witnesses.

## Source correspondence

* Mingo–Tseng (2023), *Infinitesimal Operators and the Distribution of Anticommutators and
  Commutators* (arXiv:2308.02064, §4: Lemma 4.3, Proposition 4.4, Proposition 4.5).
-/

public section

open Finset TauCeti TauCeti.NoncrossingPartition

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Private combinatorial and semiring dual-number helpers -/

private lemma exists_mem_parts_odd_of_odd {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (hs : Odd #s) : ∃ B ∈ P.parts, Odd #B := by
  by_contra! h; exact (Nat.not_even_iff_odd.2 hs) (P.sum_card_parts ▸ P.parts.even_sum card h)

private lemma exists_ne_part_of_ne_top {α : Type*} [LinearOrder α] {s : Finset α}
    {π : NoncrossingPartition s} (hπ : π ≠ ⊤) {V : Finset α} (hV : V ∈ π.1.parts) :
    ∃ B ∈ π.1.parts.erase V, True := by
  by_contra hemp; push Not at hemp
  have hsub : π.1.parts = {V} := by
    ext B; simp only [mem_singleton]
    exact ⟨fun hB ↦ by_contra fun hBV ↦ hemp B (mem_erase.2 ⟨hBV, hB⟩), fun hB ↦ hB ▸ hV⟩
  have hVs : V = s := by have hsup := π.1.sup_parts; rwa [hsub, sup_singleton] at hsup
  exact hπ (Subtype.ext <| (Finpartition.eq_top_of_mem_parts (hVs ▸ hV)).trans
    NoncrossingPartition.coe_top.symm)

section SemiringDualHelper

open scoped PaperLib.ProbabilityTheory.DualToeplitz

private theorem snd_list_prod_dualNumber {S : Type*} [Semiring S] (l : List (DualNumber S)) :
    l.prod.snd = ∑ k : Fin l.length, ((l.take k).map TrivSqZeroExt.fst).prod * l[k].snd *
      ((l.drop (k + 1)).map TrivSqZeroExt.fst).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, DualNumber.snd_mul, ih, TrivSqZeroExt.fst_list_prod, mul_sum, add_comm]
    symm; simp only [List.length_cons, Fin.sum_univ_succ]; congr 1
    · simp
    · exact sum_congr rfl fun k _ ↦ by
        simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
          List.prod_cons, mul_assoc]; rfl

private theorem dualMatrix_of_isInfinitesimalFree_semiring {R A ι : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1) {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) :
    IsFreelyIndependent (dualMatrixFunctional φ φ') fun i ↦ dualSubalgebra (B i) := by
  rw [isFreelyIndependent_iff]; intro W hne halt hW hc
  have ⟨hfree, hderiv⟩ := isInfinitesimalFree_iff.1 h
  let w : List (ι × A) := W.map (Prod.map id TrivSqZeroExt.fst)
  have hlen : (W.map Prod.snd).length = w.length := by simp [w]
  have hw_alt : (w.map Prod.fst).IsChain (· ≠ ·) := by
    simpa [w, List.map_map, Function.comp_def] using halt
  have hw_mem : ∀ x ∈ w, x.2 ∈ B x.1 := by
    simp only [w, List.mem_map]; rintro _ ⟨y, hy, rfl⟩; exact (mem_dualSubalgebra.1 (hW y hy)).1
  have hw_c : ∀ x ∈ w, φ x.2 = 0 := by
    simp only [w, List.mem_map]; rintro _ ⟨y, hy, rfl⟩
    simpa using congrArg TrivSqZeroExt.fst (hc y hy)
  have hfst : (W.map Prod.snd).map TrivSqZeroExt.fst = w.map Prod.snd := by
    simp [w, List.map_map, Function.comp_def]
  have hsnd : (W.map Prod.snd).prod.fst = (w.map Prod.snd).prod := by
    rw [TrivSqZeroExt.fst_list_prod, hfst]
  ext
  · rw [fst_dualMatrixFunctional, TrivSqZeroExt.fst_zero, hsnd]
    exact (isFreelyIndependent_iff.mp hfree) w (by simpa [w] using hne) hw_alt hw_mem hw_c
  · rw [snd_dualMatrixFunctional, TrivSqZeroExt.snd_zero, hsnd,
      hderiv w (by simpa [w] using hne) hw_alt hw_mem hw_c, snd_list_prod_dualNumber, map_sum]
    have hterm :
        (∑ k : Fin (W.map Prod.snd).length,
          φ ((((W.map Prod.snd).take k).map TrivSqZeroExt.fst).prod *
            (W.map Prod.snd)[k].snd *
            (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst).prod)) =
        ∑ k : Fin w.length,
          φ (((w.take k).map Prod.snd).prod * (W[k.1]'(by simpa [w] using k.2)).2.snd *
            ((w.drop (k + 1)).map Prod.snd).prod) := by
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
      let k' : Fin w.length := finCongr hlen k
      have hk' : k'.1 < W.length := by simpa [w] using k'.2
      rw [show (((W.map Prod.snd).take k).map TrivSqZeroExt.fst) = (w.take k').map Prod.snd by
          rw [List.map_take, hfst, List.map_take]; rfl,
        show (((W.map Prod.snd).drop (k + 1)).map TrivSqZeroExt.fst) =
          (w.drop (k' + 1)).map Prod.snd by rw [List.map_drop, hfst, List.map_drop]; rfl,
        show (W.map Prod.snd)[k].snd = (W[k'.1]'hk').2.snd by simp [k']]
    rw [add_comm, hterm, ← sum_add_distrib]; refine sum_eq_zero fun k _ ↦ ?_
    have hkW : k.1 < W.length := by simpa [w] using k.2
    let c : A := (W[k.1]'hkW).2.snd + algebraMap R A (φ' w[k].2)
    have hc_mem : c ∈ B w[k].1 := (show w[k].1 = (W[k.1]'hkW).1 by simp [w]) ▸
      add_mem (mem_dualSubalgebra.1 (hW _ (List.getElem_mem hkW))).2 (Subalgebra.algebraMap_mem _ _)
    have hc_zero : φ c = 0 := by
      have hcW := congrArg TrivSqZeroExt.snd (hc _ (List.getElem_mem hkW))
      simp only [snd_dualMatrixFunctional, TrivSqZeroExt.snd_zero] at hcW
      simp only [c, map_add, Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul,
        mul_one, show w[k].2 = (W[k.1]'hkW).2.fst by simp [w]]; rw [add_comm]; exact hcW
    have hmap_fst : (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst = w.map Prod.fst := by
      have hsp : w.take k ++ w[k.1] :: w.drop (k + 1) = w := by
        rw [← List.drop_eq_getElem_cons k.2, List.take_append_drop]
      calc (w.take k ++ (w[k].1, c) :: w.drop (k + 1)).map Prod.fst
          = (w.take k ++ w[k.1] :: w.drop (k + 1)).map Prod.fst := by
              simp only [List.map_append, List.map_cons]; rfl
        _ = w.map Prod.fst := by rw [hsp]
    have hfree_c := (isFreelyIndependent_iff.mp hfree)
      (w.take k ++ (w[k].1, c) :: w.drop (k + 1)) (by simp) (hmap_fst ▸ hw_alt)
      (fun y hy ↦ by
        simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy <;>
          [exact hw_mem y (List.mem_of_mem_take hy); exact hc_mem;
           exact hw_mem y (List.mem_of_mem_drop hy)])
      (fun y hy ↦ by
        simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy <;>
          [exact hw_c y (List.mem_of_mem_take hy); exact hc_zero;
           exact hw_c y (List.mem_of_mem_drop hy)])
    have hfree_c' : φ (((w.take k).map Prod.snd).prod * c *
        ((w.drop (k + 1)).map Prod.snd).prod) = 0 := by simpa [mul_assoc] using hfree_c
    have halg : ((w.take k).map Prod.snd).prod * algebraMap R A (φ' w[k].2) *
        ((w.drop (k + 1)).map Prod.snd).prod =
        φ' w[k].2 • (((w.take k ++ w.drop (k + 1)).map Prod.snd).prod) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        List.map_append, List.prod_append]
    simp only [c, mul_add, add_mul, map_add, halg, map_smul, smul_eq_mul] at hfree_c'
    exact hfree_c'

private theorem freeCumulant_dualMatrixFunctional_inl_eq {R A α : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [LinearOrder α] (φ φ' : A →ₗ[R] R) (a : α → A) (s : Finset α) :
    freeCumulant (dualMatrixFunctional φ φ') ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) s =
      freeCumulant (dualFunctionalPair φ φ') a s := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment, freeCumulant_eq_sum_mu_mul_partitionMoment]
  refine sum_congr rfl fun π _ ↦ congrArg _ (by
    rw [partitionMoment_def, partitionMoment_def]; refine prod_congr rfl fun B _ ↦ ?_
    have hprod : (B.sort.map ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a)).prod =
        (TrivSqZeroExt.inl (B.sort.map a).prod : DualNumber A) := by
      rw [← List.map_map]; exact (map_list_prod (TrivSqZeroExt.inlHom A A) (B.sort.map a)).symm
    rw [hprod, dualMatrixFunctional_inl])

private theorem infFreeCumulant_eq_zero_of_free_semiring {R A ι α : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [LinearOrder α] {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {s : Finset α}
    {a : α → A} {ℓ : α → ι} (ha : ∀ x ∈ s, a x ∈ B (ℓ x)) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : ℓ x ≠ ℓ y) : infFreeCumulant φ φ' a s = 0 := by
  have hzero := (dualMatrix_of_isInfinitesimalFree_semiring hφ h).freeCumulant_eq_zero
    (dualMatrixFunctional_one hφ hφ') (ℓ := ℓ) (a := TrivSqZeroExt.inl ∘ a)
    (fun z hz ↦ inl_mem_dualSubalgebra.mpr (ha z hz)) hx hy hxy
  rw [freeCumulant_dualMatrixFunctional_inl_eq] at hzero
  simpa using congrArg TrivSqZeroExt.snd hzero

private theorem infFreeCumulant_sum_of_free_semiring {R A ι α : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [LinearOrder α] {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {T : Finset ι}
    {a : ι → α → A} {s : Finset α} (ha : ∀ k ∈ T, ∀ x ∈ s, a k x ∈ B k) (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, infFreeCumulant φ φ' (a k) s := by
  have hsum := (dualMatrix_of_isInfinitesimalFree_semiring hφ h).freeCumulant_sum
    (dualMatrixFunctional_one hφ hφ') (T := T)
    (a := fun k x ↦ (TrivSqZeroExt.inl (a k x) : DualNumber A))
    (fun k hk x hx ↦ inl_mem_dualSubalgebra.mpr (ha k hk x hx)) hs
  have hfn : (fun x ↦ ∑ k ∈ T, (TrivSqZeroExt.inl (a k x) : DualNumber A)) =
      TrivSqZeroExt.inl ∘ fun x ↦ ∑ k ∈ T, a k x := by
    ext x <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  rw [hfn, freeCumulant_dualMatrixFunctional_inl_eq] at hsum
  have hsnd := congrArg TrivSqZeroExt.snd hsum
  rw [snd_freeCumulant_dualFunctionalPair, TrivSqZeroExt.snd_sum] at hsnd
  refine hsnd.trans (sum_congr rfl fun k _ ↦ ?_)
  change (freeCumulant (dualMatrixFunctional φ φ') (TrivSqZeroExt.inl ∘ a k) s).snd = _
  rw [freeCumulant_dualMatrixFunctional_inl_eq, snd_freeCumulant_dualFunctionalPair]

end SemiringDualHelper

section PolarWordCombinatorics

private lemma bool_eq_not_of_even_succ (b : Bool) (n : ℕ) :
    (if Even (n + 1) then b else !b) = !(if Even n then b else !b) := by
  simp only [Nat.even_add_one]; by_cases h : Even n <;> simp [h]

private lemma decide_even_of_even_sub {a b : ℕ} (hab : a < b) (h : Even (b - a - 1)) :
    decide (Even b) = !decide (Even a) := by
  obtain ⟨q, hq⟩ := h
  by_cases ha : Even a
  · have ⟨r, hr⟩ := ha; simp [ha, show ¬Even b by rw [Nat.even_iff]; omega]
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 ha; simp [ha, show Even b from ⟨b / 2, by omega⟩]

private lemma isAltWord_iff {m : ℕ} (hm : m ≠ 0) (w : Fin m → Bool) :
    (∃ k c, m = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c m i) ↔
      Even m ∧ ∀ i : Fin m, (h : i.1 + 1 < m) → w ⟨i.1 + 1, h⟩ = !w i := by
  refine ⟨fun ⟨k, _, _, hw⟩ ↦ ⟨⟨k + 1, by omega⟩, fun i hi ↦ ?_⟩, fun ⟨⟨k, hmk⟩, halt⟩ ↦ ?_⟩
  · rw [hw ⟨i.1 + 1, hi⟩, hw i, rDiagonalWord_apply, rDiagonalWord_apply]
    exact bool_eq_not_of_even_succ _ _
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
    refine ⟨k', w ⟨0, by omega⟩, by omega, fun ⟨val, hval⟩ ↦ ?_⟩
    induction val with
    | zero => simp [rDiagonalWord_apply]
    | succ r ih =>
      rw [halt ⟨r, by omega⟩ hval, ih (by omega), rDiagonalWord_apply, rDiagonalWord_apply]
      exact (bool_eq_not_of_even_succ _ _).symm

private lemma alt_finset_props {m : ℕ} {B : Finset (Fin m)} (hBne : B.Nonempty) {w : Fin m → Bool}
    (h : ∃ k c, #B = 2 * (k + 1) ∧ ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i) :
    Even #B ∧ w (B.max' hBne) = !w (B.min' hBne) ∧
      ∀ x ∈ B, ∀ y ∈ B, x < y → (∀ z ∈ B, ¬(x < z ∧ z < y)) → w y = !w x := by
  obtain ⟨k, c, hcard, hw⟩ := h; let e := B.orderEmbOfFin rfl; have hpos := hBne.card_pos
  refine ⟨⟨k + 1, by omega⟩, ?_, fun x hx y hy hxy hcons ↦ ?_⟩
  · rw [← orderEmbOfFin_last rfl hpos, ← orderEmbOfFin_zero rfl hpos, hw, hw, rDiagonalWord_apply,
      rDiagonalWord_apply, ite_eq_right (by dsimp; rw [Nat.even_iff]; omega), ite_eq_left (by simp)]
  · obtain ⟨i, rfl⟩ : x ∈ Set.range e := (range_orderEmbOfFin B rfl) ▸ hx
    obtain ⟨j, rfl⟩ : y ∈ Set.range e := (range_orderEmbOfFin B rfl) ▸ hy
    have hij := Fin.lt_def.1 (e.lt_iff_lt.1 hxy)
    have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext <| by_contra fun hne ↦
      hcons (e ⟨i.1 + 1, by omega⟩) (orderEmbOfFin_mem B rfl _)
        ⟨e.strictMono (Fin.lt_def.2 (by dsimp; omega)),
          e.strictMono (Fin.lt_def.2 (by dsimp; have : j.1 ≠ i.1 + 1 := hne; omega))⟩
    rw [hjeq, hw, hw, rDiagonalWord_apply, rDiagonalWord_apply]; exact bool_eq_not_of_even_succ _ _

private lemma const_of_consec_on_finset {m : ℕ} {B : Finset (Fin m)} {α : Type*} {f : Fin m → α}
    (hstep : ∀ x ∈ B, ∀ y ∈ B, x < y → (∀ z ∈ B, ¬(x < z ∧ z < y)) → f x = f y)
    {x y : Fin m} (hx : x ∈ B) (hy : y ∈ B) : f x = f y := by
  have key (a b : Fin m) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≤ b) : f a = f b := by
    induction hd : b.1 - a.1 using Nat.strong_induction_on generalizing a with
    | _ d ih =>
      rcases hab.eq_or_lt with rfl | hlt; · rfl
      let S := {z ∈ B | a < z}; have hSne : S.Nonempty := ⟨b, mem_filter.2 ⟨hb, hlt⟩⟩
      obtain ⟨hsB, has⟩ := mem_filter.1 (S.min'_mem hSne)
      have hsb : S.min' hSne ≤ b := S.min'_le b (mem_filter.2 ⟨hb, hlt⟩)
      exact (hstep a ha _ hsB has fun z hz ⟨h1, h2⟩ ↦
        (S.min'_le z (mem_filter.2 ⟨hz, h1⟩)).not_gt h2).trans
        (ih _ (by have := Fin.lt_def.1 has; have := Fin.le_def.1 hsb; omega) _ hsB hsb rfl)
  exact (le_total x y).elim (key x y hx hy) fun hyx ↦ (key y x hy hx hyx).symm

private lemma xor_const_on_alt_parts {m : ℕ} {π : NoncrossingPartition (univ : Finset (Fin m))}
    {w : Fin m → Bool} (halt : ∀ B ∈ π.1.parts, ∃ k c, #B = 2 * (k + 1) ∧
      ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i)
    {B : Finset (Fin m)} (hB : B ∈ π.1.parts) {x y : Fin m} (hx : x ∈ B) (hy : y ∈ B) :
    xor (w x) (decide (Even (x : ℕ))) = xor (w y) (decide (Even (y : ℕ))) :=
  const_of_consec_on_finset (f := fun r : Fin m ↦ xor (w r) (decide (Even (r : ℕ))))
    (fun a ha b hb hab hc ↦ by
      let P := π.1.restrict (subset_univ (Ioo a b))
      have hev : Even #(Ioo a b) := P.sum_card_parts ▸ P.parts.even_sum card fun C hC ↦ by
        rw [Finpartition.parts_restrict, mem_erase, mem_image] at hC
        obtain ⟨hCne, E, hEp, rfl⟩ := hC; obtain ⟨z, hz⟩ := nonempty_of_ne_empty hCne
        rw [inter_eq_left.2 (π.1.part_eq_of_mem hEp (mem_inter.1 hz).1 ▸
          part_subset_Ioo_of_consecutive hB ha hb hc (mem_inter.1 hz).2 (mem_univ z))]
        exact (alt_finset_props (π.1.nonempty_of_mem_parts hEp) (halt E hEp)).1
      rw [Fin.card_Ioo] at hev
      change xor (w a) (decide (Even (a : ℕ))) = xor (w b) (decide (Even (b : ℕ)))
      rw [(alt_finset_props ⟨a, ha⟩ (halt B hB)).2.2 a ha b hb hab hc,
        decide_even_of_even_sub (Fin.lt_def.1 hab) hev]
      cases w a <;> cases decide (Even (a : ℕ)) <;> rfl) hx hy

private def uPos {m : ℕ} (w : Fin m → Bool) (r : Fin m) : Fin (2 * m) :=
  ⟨2 * r.1 + if w r then 1 else 0, by have := r.is_lt; split_ifs <;> omega⟩

private lemma strictMono_uPos {m : ℕ} (w : Fin m → Bool) : StrictMono (uPos w) :=
  fun _ _ h ↦ by rw [Fin.lt_def] at h ⊢; dsimp [uPos]; split_ifs <;> omega

private lemma div_two_uPos {m : ℕ} (w : Fin m → Bool) (r : Fin m) :
    (⟨(uPos w r : ℕ) / 2, by omega⟩ : Fin m) = r :=
  Fin.ext (by dsimp [uPos]; split_ifs <;> omega)

private lemma not_interval_closed_of_sup_pairComap_bot {m : ℕ}
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * m)))}
    (htop : σ ⊔ pairComap m ⊥ = ⊤) {a b : Fin (2 * m)}
    (hab : a ≤ b) (hne_univ : Icc a b ≠ univ) (hσ_cl : ∀ z ∈ Icc a b, σ.1.part z ⊆ Icc a b)
    (hτ_cl : ∀ z ∈ Icc a b, ∀ y : Fin (2 * m), (y : ℕ) / 2 = (z : ℕ) / 2 → y ∈ Icc a b) :
    False := by
  have : Nonempty (Fin (2 * m)) := ⟨a⟩; have haS : a ∈ Icc a b := mem_Icc.2 ⟨le_rfl, hab⟩
  have haS_ne : (Icc a b).Nonempty := ⟨a, haS⟩
  let Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) :=
    ⟨Finpartition.splitPartition univ (Icc a b) haS_ne (subset_univ _),
      Finpartition.isNoncrossing_splitPartition fun _ hx _ hz _ _ hxy hyz ↦
        mem_Icc.2 ⟨(mem_Icc.1 hx).1.trans hxy.le, hyz.le.trans (mem_Icc.1 hz).2⟩⟩
  have hQ (x y : Fin (2 * m)) (h : x ∈ Icc a b ↔ y ∈ Icc a b) : y ∈ Q.1.part x := by
    change y ∈ (Finpartition.splitPartition univ (Icc a b) haS_ne (subset_univ _)).part x
    by_cases hx : x ∈ Icc a b
    · rw [Finpartition.part_splitPartition_of_mem hx]; exact h.1 hx
    · rw [Finpartition.part_splitPartition_of_notMem (mem_univ x) hx]
      exact mem_sdiff.2 ⟨mem_univ y, hx ∘ h.2⟩
  have hle : σ ⊔ pairComap m ⊥ ≤ Q := sup_le
    (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ hQ x y
      ⟨fun hx ↦ hσ_cl x hx hy, fun hyS ↦ hσ_cl y hyS (Finpartition.mem_part_comm.1 hy)⟩)
    (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ by
      rw [mem_part_pairComap_bot] at hy
      exact hQ x y ⟨fun hx ↦ hτ_cl x hx y hy, fun hyS ↦ hτ_cl y hyS x hy.symm⟩)
  obtain ⟨w0, hw0⟩ := sdiff_nonempty.2 fun h ↦ hne_univ (Subset.antisymm (subset_univ _) h)
  have hpart := congrArg (fun P : NoncrossingPartition _ ↦ P.1.part a) (top_le_iff.1 (htop ▸ hle))
  rw [show Q.1.part a = Icc a b from Finpartition.part_splitPartition_of_mem haS,
    coe_top, Finpartition.part_top (mem_univ a)] at hpart
  exact (mem_sdiff.1 hw0).2 (hpart.symm ▸ mem_univ w0)

private lemma polar_word_combinatorics {m : ℕ} (hm : m ≠ 0) (w : Fin m → Bool)
    (σ : NoncrossingPartition (univ : Finset (Fin (2 * m))))
    (htop : σ ⊔ pairComap m ⊥ = ⊤)
    (hpure : ∀ D ∈ σ.1.parts, ∀ a ∈ D, ∀ b ∈ D,
      (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) ↔ (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩))
    (hB_alt : ∀ B : Finset (Fin m), B.Nonempty → B.image (uPos w) ∈ σ.1.parts →
      ∃ k c, #B = 2 * (k + 1) ∧ ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i) :
    ∃ k c, m = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c m i := by
  let isU (z : Fin (2 * m)) : Prop := Even (z : ℕ) ↔ !w ⟨(z : ℕ) / 2, by omega⟩
  have huPos_isU (r : Fin m) : isU (uPos w r) := by
    dsimp [isU]; rw [div_two_uPos]; dsimp [uPos]; by_cases hw : w r <;> simp [hw]
  have hmem_U (z : Fin (2 * m)) : z ∈ univ.image (uPos w) ↔ isU z := by
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ huPos_isU r, fun hz ↦ ⟨⟨(z : ℕ) / 2, by omega⟩, Fin.ext ?_⟩⟩
    have := z.is_lt; dsimp [isU] at hz; dsimp only [uPos]
    by_cases hw : w ⟨(z : ℕ) / 2, by omega⟩ <;>
      simp only [hw, Bool.not_true, Bool.not_false, Bool.false_eq_true, iff_false, iff_true,
        Nat.even_iff, ↓reduceIte] at hz ⊢ <;> omega
  let π : NoncrossingPartition (univ : Finset (Fin m)) := comap
    ((strictMono_uPos w).monotone.monotoneOn _)
    ⟨σ.1.restrict (subset_univ _), σ.2.restrict (subset_univ _)⟩
  have hπ_part (r1 r2 : Fin m) : r2 ∈ π.1.part r1 ↔ uPos w r2 ∈ σ.1.part (uPos w r1) := by
    rw [coe_comap, Finpartition.mem_part_comap (mem_univ r1),
      Finpartition.part_restrict _ _ (mem_image_of_mem _ (mem_univ r1))]
    simp only [mem_inter, mem_image, mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, r2, rfl⟩⟩
  have hπ_map {B : Finset (Fin m)} (hB : B ∈ π.1.parts) : B.image (uPos w) ∈ σ.1.parts := by
    obtain ⟨r0, hr0⟩ := π.1.nonempty_of_mem_parts hB; have hBeq := π.1.part_eq_of_mem hB hr0
    refine (show B.image (uPos w) = σ.1.part (uPos w r0) from Finset.ext fun z ↦ ?_) ▸
      σ.1.part_mem.2 (mem_univ _)
    simp only [mem_image]
    refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ (hπ_part r0 r).1 (hBeq ▸ hr), fun hz ↦
      let ⟨r, _, hr⟩ := mem_image.1 ((hmem_U z).2 ((hpure _ (σ.1.part_mem.2 (mem_univ _)) _
        (σ.1.mem_part_self.2 (mem_univ _)) z hz).1 (huPos_isU r0)))
      ⟨r, hBeq.symm ▸ (hπ_part r0 r).2 (hr.symm ▸ hz), hr⟩⟩
  have halt_π : ∀ B ∈ π.1.parts, ∃ k c, #B = 2 * (k + 1) ∧
      ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i :=
    fun B hB ↦ hB_alt B (π.1.nonempty_of_mem_parts hB) (hπ_map hB)
  have hπ_pr {B : Finset (Fin m)} (hB : B ∈ π.1.parts) :=
    alt_finset_props (π.1.nonempty_of_mem_parts hB) (halt_π B hB)
  have hrule1 {B : Finset (Fin m)} (hB : B ∈ π.1.parts) {r1 r2 : Fin m} (hr1 : r1 ∈ B)
      (hr2 : r2 ∈ B) (hr12 : r1 < r2) (hcons : ∀ r ∈ B, ¬(r1 < r ∧ r < r2)) (hw1 : w r1 = true)
      (hw2 : w r2 = false) : r2.1 = r1.1 + 1 := by_contra fun hne ↦ by
    have := Fin.lt_def.1 hr12; have := r2.is_lt
    let a : Fin (2 * m) := ⟨2 * (r1.1 + 1), by omega⟩
    let b : Fin (2 * m) := ⟨2 * r2.1 - 1, by omega⟩
    have hIoo_eq : Ioo (uPos w r1) (uPos w r2) = Icc a b := Finset.ext fun z ↦ by
      rw [mem_Ioo, mem_Icc, Fin.lt_def, Fin.lt_def, Fin.le_def, Fin.le_def]
      dsimp [uPos, a, b]; rw [ite_eq_left hw1, ite_eq_right (by simp [hw2])]; omega
    exact not_interval_closed_of_sup_pairComap_bot htop (Fin.le_def.2 (by dsimp [a, b]; omega))
      (fun hu ↦ lt_irrefl _ ((mem_Ioo.1 (hIoo_eq ▸ hu.symm ▸ mem_univ (uPos w r1))).1))
      (hIoo_eq ▸ fun z hz ↦ part_subset_Ioo_of_consecutive (hπ_map hB) (mem_image_of_mem _ hr1)
        (mem_image_of_mem _ hr2) (fun z hz ⟨h1, h2⟩ ↦ by
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hz
          exact hcons r hr ⟨(strictMono_uPos w).lt_iff_lt.1 h1,
            (strictMono_uPos w).lt_iff_lt.1 h2⟩) hz (mem_univ z))
      fun z hz y hy ↦ by
        have hz' := mem_Icc.1 hz; rw [Fin.le_def, Fin.le_def] at hz'
        rw [mem_Icc, Fin.le_def, Fin.le_def]; dsimp [a, b] at *; omega
  have hrule2 {B : Finset (Fin m)} (hB : B ∈ π.1.parts) (hBne : B.Nonempty)
      (hwp : w (B.min' hBne) = false) : (B.min' hBne).1 = 0 ∧ (B.max' hBne).1 = m - 1 := by
    set p := B.min' hBne; set q := B.max' hBne; set D := B.image (uPos w); have hD := hπ_map hB
    have hwq : w q = true := by rw [(hπ_pr hB).2.1, hwp]; rfl
    have hup_val : (uPos w p : ℕ) = 2 * p.1 := by dsimp [uPos]; simp [hwp]
    have huq_val : (uPos w q : ℕ) = 2 * q.1 + 1 := by dsimp [uPos]; simp [hwq]
    have huniv : Icc (uPos w p) (uPos w q) = univ := by_contra fun hne_u ↦
      not_interval_closed_of_sup_pairComap_bot htop
        ((strictMono_uPos w).monotone (B.min'_le q (B.max'_mem hBne))) hne_u
        (fun z hz _ hz' ↦ by
          by_cases hzD : z ∈ D
          · obtain ⟨r, hr, rfl⟩ := mem_image.1 ((σ.1.part_eq_of_mem hD hzD) ▸ hz')
            exact mem_Icc.2 ⟨(strictMono_uPos w).monotone (B.min'_le r hr),
              (strictMono_uPos w).monotone (B.le_max' r hr)⟩
          · obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_part_of_notMem hD
              (mem_image_of_mem _ (B.min'_mem hBne)) (mem_image_of_mem _ (B.max'_mem hBne))
              ((mem_Icc.1 hz).1.lt_of_ne fun h ↦ hzD (h ▸ mem_image_of_mem _ (B.min'_mem hBne)))
              ((mem_Icc.1 hz).2.lt_of_ne fun h ↦
                hzD (h.symm ▸ mem_image_of_mem _ (B.max'_mem hBne))) (mem_univ z) hzD hz'
            exact mem_Icc.2 ⟨h1.le, h2.le⟩)
        fun z hz y hy ↦ by
          have hz' := mem_Icc.1 hz; rw [Fin.le_def, Fin.le_def, hup_val, huq_val] at hz'
          rw [mem_Icc, Fin.le_def, Fin.le_def, hup_val, huq_val]; omega
    have := q.is_lt; have := p.is_lt
    have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ Icc (uPos w p) (uPos w q) :=
      huniv.symm ▸ mem_univ _
    have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ Icc (uPos w p) (uPos w q) :=
      huniv.symm ▸ mem_univ _
    rw [mem_Icc, Fin.le_def, Fin.le_def, hup_val, huq_val] at h0_mem hlast; dsimp at *; omega
  let r0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hh_all (p : ℕ) (hp : p < m) :
      xor (w ⟨p, hp⟩) (decide (Even p)) = xor (w r0) (decide (Even (r0 : ℕ))) := by
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      rcases eq_or_ne p 0 with rfl | hp0; · rfl
      by_contra hne; let rp : Fin m := ⟨p, hp⟩; let pm1 : Fin m := ⟨p - 1, by omega⟩
      have hpm1_eq := ih (p - 1) (by omega) (by omega)
      let E := π.1.part rp; have hEp := π.1.part_mem.2 (mem_univ rp)
      have hrpE := π.1.mem_part_self.2 (mem_univ rp); have hEne : E.Nonempty := ⟨rp, hrpE⟩
      have hEmin : E.min' hEne = rp := le_antisymm (E.min'_le rp hrpE)
        (by_contra fun hlt ↦ hne ((xor_const_on_alt_parts halt_π hEp hrpE (E.min'_mem hEne)).trans
          (ih (E.min' hEne).1 (Fin.lt_def.1 (lt_of_not_ge hlt)) (E.min' hEne).is_lt)))
      have hwrp : w rp = true := by_contra fun hwf ↦ by
        have h0 := (hrule2 hEp hEne (by rw [hEmin]; simpa using hwf)).1
        rw [hEmin] at h0; exact hp0 h0
      have hwpm1 : w pm1 = true := by
        have hne' : xor (w pm1) (decide (Even (pm1 : ℕ))) ≠ xor (w rp) (decide (Even p)) :=
          fun heq ↦ hne (heq.symm.trans hpm1_eq)
        rw [hwrp, decide_even_of_even_sub (a := pm1.1) (b := p) (by dsimp [pm1]; omega)
          ⟨0, by dsimp [pm1]; omega⟩] at hne'
        cases hw' : w pm1 <;> cases decide (Even (pm1 : ℕ)) <;> simp [hw'] at hne' ⊢
      let F := π.1.part pm1; have hFp := π.1.part_mem.2 (mem_univ pm1)
      have hpm1F : pm1 ∈ F := π.1.mem_part_self.2 (mem_univ pm1)
      have hFne : F.Nonempty := ⟨pm1, hpm1F⟩
      have hSne : {z ∈ F | pm1 < z}.Nonempty := ⟨F.max' hFne, mem_filter.2 ⟨F.max'_mem hFne,
        (F.le_max' pm1 hpm1F).lt_of_ne fun hmax ↦ by
          have hwf0 : w (F.min' hFne) = false := by
            have hmax' : w (F.max' hFne) = !w (F.min' hFne) := (hπ_pr hFp).2.1
            rw [← hmax, hwpm1] at hmax'
            cases h' : w (F.min' hFne) <;> [rfl; (rw [h'] at hmax'; simp at hmax')]
          have hm1 := (hrule2 hFp hFne hwf0).2; rw [← hmax] at hm1; dsimp [pm1] at hm1; omega⟩⟩
      let s := {z ∈ F | pm1 < z}.min' hSne; obtain ⟨hsF, hlt_s⟩ := mem_filter.1 (min'_mem _ hSne)
      have hcons_s : ∀ z ∈ F, ¬(pm1 < z ∧ z < s) := fun z hz ⟨h1, h2⟩ ↦
        ({z ∈ F | pm1 < z}.min'_le z (mem_filter.2 ⟨hz, h1⟩)).not_gt h2
      have hs_eq := hrule1 hFp hpm1F hsF hlt_s hcons_s hwpm1
        (by rw [(hπ_pr hFp).2.2 pm1 hpm1F s hsF hlt_s hcons_s, hwpm1]; rfl)
      have hs_rp : s = rp := Fin.ext (by
        have : s.1 = (pm1 : ℕ) + 1 := hs_eq; dsimp [pm1, rp] at *; omega)
      exact hne ((xor_const_on_alt_parts halt_π hFp (hs_rp ▸ hsF : rp ∈ F) hpm1F).trans hpm1_eq)
  have hm_even : Even m := (π.1.sum_card_parts.trans (by rw [card_univ, Fintype.card_fin])) ▸
    π.1.parts.even_sum card fun B hB ↦ (hπ_pr hB).1
  rw [isAltWord_iff hm]; refine ⟨hm_even, fun r hr ↦ ?_⟩
  have heq := (hh_all (r.1 + 1) hr).trans (hh_all r.1 r.is_lt).symm
  rw [decide_even_of_even_sub (Nat.lt_succ_self r.1) ⟨0, by omega⟩,
    show (⟨r.1, r.is_lt⟩ : Fin m) = r from rfl] at heq
  cases hw1 : w r <;> cases hw2 : w ⟨r.1 + 1, hr⟩ <;> cases decide (Even r.1) <;>
    simp [hw1, hw2] at heq ⊢

end PolarWordCombinatorics

/-! ### Infinitesimal R-diagonal elements and determining sequences -/

section InfinitesimalRDiagonal

variable {R A B : Type*} [CommRing R] [Semiring A] [Algebra R A] [StarRing A]
  [Semiring B] [Algebra R B] [StarRing B]

/-- An element `a : A` is *infinitesimally `R`-diagonal* with respect to `(φ, φ')` if it is
`R`-diagonal with respect to `φ`, `φ' 1 = 0`, and every infinitesimal free cumulant
`κ'_n(a^{ε₁}, …, a^{εₙ})` outside nonempty even alternating words in `a` and `star a` vanishes. -/
structure IsInfinitesimalRDiagonal (φ φ' : A →ₗ[R] R) (a : A) : Prop where
  /-- `a` is `R`-diagonal with respect to the primary functional `φ`. -/
  isRDiagonal : IsRDiagonal φ a
  /-- The infinitesimal functional vanishes at the unit (`φ' 1 = 0`). -/
  apply'_one : φ' 1 = 0
  /-- Only nonempty even alternating infinitesimal free cumulants may be nonzero. -/
  infFreeCumulant_eq_zero {n : ℕ} (hn : n ≠ 0) (w : Fin n → Bool)
    (hw : ¬ ∃ k c, n = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c n i) :
    infFreeCumulant φ φ' (fun i ↦ if w i then star a else a) univ = 0

@[grind =]
theorem isInfinitesimalRDiagonal_iff {φ φ' : A →ₗ[R] R} {a : A} :
    IsInfinitesimalRDiagonal φ φ' a ↔
      IsRDiagonal φ a ∧ φ' 1 = 0 ∧
        ∀ {n : ℕ}, n ≠ 0 → ∀ w : Fin n → Bool,
          (¬ ∃ k c, n = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c n i) →
          infFreeCumulant φ φ' (fun i ↦ if w i then star a else a) univ = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimalRDiagonal`. -/
theorem isInfinitesimalRDiagonal_def (φ φ' : A →ₗ[R] R) (a : A) :
    IsInfinitesimalRDiagonal φ φ' a =
      (IsRDiagonal φ a ∧ φ' 1 = 0 ∧
        ∀ {n : ℕ}, n ≠ 0 → ∀ w : Fin n → Bool,
          (¬ ∃ k c, n = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c n i) →
          infFreeCumulant φ φ' (fun i ↦ if w i then star a else a) univ = 0) :=
  propext isInfinitesimalRDiagonal_iff

/-- The two *infinitesimal `R`-diagonal determining sequences* `(α'_n, β'_n)` of `a` with respect
to `(φ, φ')`: entry `n` is the alternating infinitesimal free cumulant of order `2 * (n + 1)`,
starting with `a` (`c = false`) or `star a` (`c = true`). -/
def infRDiagonalDeterminingSequence (φ φ' : A →ₗ[R] R) (a : A) (c : Bool) (n : ℕ) : R :=
  infFreeCumulant φ φ' (fun i : Fin (2 * (n + 1)) ↦
    if rDiagonalWord c (2 * (n + 1)) i then star a else a) univ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infRDiagonalDeterminingSequence`. -/
theorem infRDiagonalDeterminingSequence_def (φ φ' : A →ₗ[R] R) (a : A) (c : Bool) (n : ℕ) :
    infRDiagonalDeterminingSequence φ φ' a c n =
      infFreeCumulant φ φ' (fun i : Fin (2 * (n + 1)) ↦
        if rDiagonalWord c (2 * (n + 1)) i then star a else a) univ := by
  rw [infRDiagonalDeterminingSequence]

@[simp]
theorem infRDiagonalDeterminingSequence_star (φ φ' : A →ₗ[R] R) (a : A) (c : Bool) (n : ℕ) :
    infRDiagonalDeterminingSequence φ φ' (star a) c n =
      infRDiagonalDeterminingSequence φ φ' a (!c) n := by
  rw [infRDiagonalDeterminingSequence_def, infRDiagonalDeterminingSequence_def]
  congr 1; funext i; conv_rhs => rw [← not_rDiagonalWord]
  cases rDiagonalWord c (2 * (n + 1)) i <;> simp

@[simp]
theorem infRDiagonalDeterminingSequence_smul [StarRing R] [StarModule R A]
    (φ φ' : A →ₗ[R] R) (a : A) (z : R) (c : Bool) (n : ℕ) :
    infRDiagonalDeterminingSequence φ φ' (z • a) c n =
      (z * star z) ^ (n + 1) * infRDiagonalDeterminingSequence φ φ' a c n := by
  have hp (m : ℕ) :
      (∏ i : Fin (2 * m), if rDiagonalWord c (2 * m) i then star z else z) =
        (z * star z) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [rDiagonalWord_apply, Fin.val_zero, Fin.val_succ, Nat.add_assoc, Nat.even_add] at *
      cases c <;> simp_all [pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have he : (fun i : Fin (2 * (n + 1)) ↦
      if rDiagonalWord c (2 * (n + 1)) i then star (z • a) else z • a) =
      fun i ↦ (if rDiagonalWord c (2 * (n + 1)) i then star z else z) •
        (if rDiagonalWord c (2 * (n + 1)) i then star a else a) := by
    funext i; cases rDiagonalWord c (2 * (n + 1)) i <;> simp [star_smul]
  rw [infRDiagonalDeterminingSequence_def, he, infFreeCumulant_smul, hp,
    infRDiagonalDeterminingSequence_def]

namespace IsInfinitesimalRDiagonal

variable {φ φ' : A →ₗ[R] R} {ψ ψ' : B →ₗ[R] R} {a : A} {b : B}

/-- The primary functional of an infinitesimally `R`-diagonal element is normalized (`φ 1 = 1`). -/
theorem apply_one (h : IsInfinitesimalRDiagonal φ φ' a) : φ 1 = 1 := h.isRDiagonal.apply_one

/-- An infinitesimally `R`-diagonal element is centered under `φ` (`φ a = 0`). -/
theorem apply_eq_zero (h : IsInfinitesimalRDiagonal φ φ' a) : φ a = 0 := h.isRDiagonal.apply_eq_zero

/-- An infinitesimally `R`-diagonal element is centered under `φ'` (`φ' a = 0`). -/
theorem apply'_eq_zero (h : IsInfinitesimalRDiagonal φ φ' a) : φ' a = 0 := by
  have hz := h.infFreeCumulant_eq_zero one_ne_zero (fun _ ↦ false) (by rintro ⟨k, c, hk, _⟩; omega)
  simpa [univ_unique] using hz

/-- Taking the adjoint preserves infinitesimal `R`-diagonality. -/
theorem star (h : IsInfinitesimalRDiagonal φ φ' a) : IsInfinitesimalRDiagonal φ φ' (star a) where
  isRDiagonal := h.isRDiagonal.star
  apply'_one := h.apply'_one
  infFreeCumulant_eq_zero := by
    intro n hn w hw
    have hw' : ¬ ∃ k c, n = 2 * (k + 1) ∧ ∀ i, (!w i) = rDiagonalWord c n i := by
      rintro ⟨k, c, hk, hc⟩; apply hw; refine ⟨k, !c, hk, fun i ↦ ?_⟩
      simpa only [not_rDiagonalWord, Bool.not_not] using congrArg Bool.not (hc i)
    convert h.infFreeCumulant_eq_zero hn (fun i ↦ !w i) hw' using 1
    congr 1; funext i; cases w i <;> simp

/-- Scalar multiplication preserves infinitesimal `R`-diagonality, including multiplication by
zero. -/
theorem smul [StarRing R] [StarModule R A] (h : IsInfinitesimalRDiagonal φ φ' a) (z : R) :
    IsInfinitesimalRDiagonal φ φ' (z • a) where
  isRDiagonal := h.isRDiagonal.smul z
  apply'_one := h.apply'_one
  infFreeCumulant_eq_zero hn w hw := by
    have he : (fun i ↦ if w i then Star.star (z • a) else z • a) =
        fun i ↦ (if w i then Star.star z else z) • (if w i then Star.star a else a) := by
      funext i; cases w i <;> simp [star_smul]
    rw [he, infFreeCumulant_smul, h.infFreeCumulant_eq_zero hn w hw, mul_zero]

/-- The infinitesimal determining sequences determine every joint infinitesimal free cumulant of an
infinitesimally `R`-diagonal element. -/
theorem infFreeCumulant_eq (h : IsInfinitesimalRDiagonal φ φ' a)
    (h' : IsInfinitesimalRDiagonal ψ ψ' b)
    (hc : ∀ c n, infRDiagonalDeterminingSequence φ φ' a c n =
      infRDiagonalDeterminingSequence ψ ψ' b c n)
    {n : ℕ} (w : Fin n → Bool) :
    infFreeCumulant φ φ' (fun i ↦ if w i then Star.star a else a) univ =
      infFreeCumulant ψ ψ' (fun i ↦ if w i then Star.star b else b) univ := by
  by_cases hn : n = 0
  · subst n; simp [infFreeCumulant_empty]
  by_cases hw : ∃ k c, n = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c n i
  · obtain ⟨k, c, rfl, hw⟩ := hw; simpa only [hw, infRDiagonalDeterminingSequence_def] using hc c k
  · rw [h.infFreeCumulant_eq_zero hn w hw, h'.infFreeCumulant_eq_zero hn w hw]

end IsInfinitesimalRDiagonal

theorem isInfinitesimalRDiagonal_star_iff {φ φ' : A →ₗ[R] R} {a : A} :
    IsInfinitesimalRDiagonal φ φ' (star a) ↔ IsInfinitesimalRDiagonal φ φ' a :=
  ⟨fun h ↦ by simpa only [star_star] using h.star, IsInfinitesimalRDiagonal.star⟩

/-- *Selfadjoint infinitesimal `R`-diagonal degeneracy*: for `IsSelfAdjoint a`,
`IsInfinitesimalRDiagonal φ φ' a` holds if and only if `φ 1 = 1`, `φ' 1 = 0`, and all positive-order
moments `φ (a ^ m)` and `φ' (a ^ m)` vanish. -/
theorem isInfinitesimalRDiagonal_iff_of_isSelfAdjoint {φ φ' : A →ₗ[R] R} {a : A}
    (ha : IsSelfAdjoint a) :
    IsInfinitesimalRDiagonal φ φ' a ↔
      φ 1 = 1 ∧ φ' 1 = 0 ∧ ∀ m : ℕ, m ≠ 0 → φ (a ^ m) = 0 ∧ φ' (a ^ m) = 0 := by
  have hword {m : ℕ} (w : Fin m → Bool) :
      (fun i : Fin m ↦ if w i then star a else a) = fun _ ↦ a :=
    funext fun i ↦ by cases w i <;> simp [ha.star_eq]
  have hnot_alt {m : ℕ} :
      ¬ ∃ k c, m = 2 * (k + 1) ∧ ∀ i : Fin m, false = rDiagonalWord c m i := by
    rintro ⟨k, c, rfl, hc⟩
    have h0 := hc ⟨0, by omega⟩; have h1 := hc ⟨1, by omega⟩
    rw [rDiagonalWord_apply, ite_eq_left Even.zero] at h0
    rw [rDiagonalWord_apply, ite_eq_right (by decide : ¬Even (1 : ℕ))] at h1
    cases c <;> [cases h1; cases h0]
  rw [isInfinitesimalRDiagonal_iff, isRDiagonal_iff_of_isSelfAdjoint ha]
  refine ⟨fun ⟨⟨h1, hφm⟩, h1', hκ'⟩ ↦ ⟨h1, h1', fun m hm ↦ ⟨hφm m hm, ?_⟩⟩,
    fun ⟨h1, h1', hm⟩ ↦ ⟨⟨h1, fun m hm0 ↦ (hm m hm0).1⟩, h1', fun {m} hm0 w _ ↦ ?_⟩⟩
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    rw [← Fintype.card_fin m, ← card_univ,
      apply'_pow_card_eq_sum_infPartitionCumulant φ φ' a (univ_nonempty (α := Fin m))]
    refine sum_eq_zero fun π _ ↦ ?_; rw [infPartitionCumulant_def, infPartitionEval_def]
    refine sum_eq_zero fun B hB ↦ ?_
    rw [infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin, Function.comp_def]
    have hz := hκ' (π.1.nonempty_of_mem_parts hB).card_pos.ne' (fun _ ↦ false) hnot_alt
    rw [hword] at hz; rw [hz, zero_mul]
  · rw [hword, infFreeCumulant_def]; refine sum_eq_zero fun π _ ↦ ?_
    have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    obtain ⟨B, hB⟩ := π.1.parts_nonempty (univ_nonempty (α := Fin m)).ne_empty
    rw [infPartitionMoment_const, infPartitionEval_def]
    have hsum0 : ∑ V ∈ π.1.parts, φ' (a ^ #V) * ∏ C ∈ π.1.parts.erase V, φ (a ^ #C) = 0 :=
      sum_eq_zero fun V _ ↦ by
        by_cases hVB : B = V
        · subst hVB; rw [(hm #B (π.1.nonempty_of_mem_parts hB).card_pos.ne').2, zero_mul]
        · rw [prod_eq_zero (mem_erase.2 ⟨hVB, hB⟩)
            (hm #B (π.1.nonempty_of_mem_parts hB).card_pos.ne').1, mul_zero]
    rw [hsum0, mul_zero]

end InfinitesimalRDiagonal

/-! ### Infinitesimally even elements -/

section InfinitesimallyEven

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element `a : A` is *infinitesimally even* with respect to `(φ, φ')` if it is even with
respect to `φ`, `φ' 1 = 0`, and all odd-order moments under `φ'` vanish:
`∀ k, φ' (a ^ (2 * k + 1)) = 0`. -/
def IsInfinitesimallyEven (φ φ' : A →ₗ[R] R) (a : A) : Prop :=
  IsEvenElement φ a ∧ φ' 1 = 0 ∧ ∀ k : ℕ, φ' (a ^ (2 * k + 1)) = 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsInfinitesimallyEven`. -/
theorem isInfinitesimallyEven_def (φ φ' : A →ₗ[R] R) (a : A) :
    IsInfinitesimallyEven φ φ' a =
      (IsEvenElement φ a ∧ φ' 1 = 0 ∧ ∀ k : ℕ, φ' (a ^ (2 * k + 1)) = 0) := by
  rw [IsInfinitesimallyEven]

@[grind =]
theorem isInfinitesimallyEven_iff {φ φ' : A →ₗ[R] R} {a : A} :
    IsInfinitesimallyEven φ φ' a ↔
      IsEvenElement φ a ∧ φ' 1 = 0 ∧ ∀ k : ℕ, φ' (a ^ (2 * k + 1)) = 0 := by
  rw [IsInfinitesimallyEven]

/-- For `φ 1 = 1` and `φ' 1 = 0`, `0 : A` is infinitesimally even. -/
theorem isInfinitesimallyEven_zero {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) :
    IsInfinitesimallyEven φ φ' (0 : A) :=
  isInfinitesimallyEven_iff.2 ⟨isEvenElement_zero hφ, hφ', fun _ ↦ by simp⟩

/-- Every symmetric Rademacher element (`φ 1 = 1`, `φ' 1 = 0`, `u ^ 2 = 1`, `φ u = 0`,
`φ' u = 0`) is infinitesimally even. -/
theorem isInfinitesimallyEven_of_sq_eq_one {φ φ' : A →ₗ[R] R} {u : A} (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) (hu2 : u ^ 2 = 1) (huφ : φ u = 0) (huφ' : φ' u = 0) :
    IsInfinitesimallyEven φ φ' u :=
  isInfinitesimallyEven_iff.2 ⟨isEvenElement_of_sq_eq_one hφ hu2 huφ, hφ', fun _ ↦ by
    rw [pow_add, pow_mul, hu2, one_pow, one_mul, pow_one, huφ']⟩

namespace IsInfinitesimallyEven

variable {φ φ' : A →ₗ[R] R} {a : A}

/-- An infinitesimally even element is even with respect to `φ`. -/
theorem isEvenElement (h : IsInfinitesimallyEven φ φ' a) : IsEvenElement φ a := h.1

/-- The primary functional of an infinitesimally even element is normalized (`φ 1 = 1`). -/
theorem apply_one (h : IsInfinitesimallyEven φ φ' a) : φ 1 = 1 := h.isEvenElement.apply_one

/-- The infinitesimal functional of an infinitesimally even element vanishes at `1`. -/
theorem apply'_one (h : IsInfinitesimallyEven φ φ' a) : φ' 1 = 0 := h.2.1

/-- Every odd-order moment `φ' (a ^ (2 * k + 1))` of an infinitesimally even element vanishes. -/
theorem apply'_pow_two_mul_add_one (h : IsInfinitesimallyEven φ φ' a) (k : ℕ) :
    φ' (a ^ (2 * k + 1)) = 0 := h.2.2 k

/-- Every odd-degree power of an infinitesimally even element has zero infinitesimal expectation. -/
theorem apply'_pow_of_odd (h : IsInfinitesimallyEven φ φ' a) {n : ℕ} (hn : Odd n) :
    φ' (a ^ n) = 0 := by obtain ⟨k, rfl⟩ := hn; exact h.apply'_pow_two_mul_add_one k

/-- An infinitesimally even element is infinitesimally centered (`φ' a = 0`). -/
theorem apply'_self (h : IsInfinitesimallyEven φ φ' a) : φ' a = 0 := by
  simpa using h.apply'_pow_two_mul_add_one 0

/-- Scalar multiplication preserves infinitesimal evenness. -/
theorem smul (h : IsInfinitesimallyEven φ φ' a) (c : R) :
    IsInfinitesimallyEven φ φ' (c • a) :=
  isInfinitesimallyEven_iff.2 ⟨h.isEvenElement.smul c, h.apply'_one, fun k ↦ by
    rw [smul_pow, map_smul, h.apply'_pow_two_mul_add_one k, smul_zero]⟩

end IsInfinitesimallyEven

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {a : A}

/-- Negating an infinitesimally even element preserves infinitesimal evenness. -/
theorem IsInfinitesimallyEven.neg (h : IsInfinitesimallyEven φ φ' a) :
    IsInfinitesimallyEven φ φ' (-a) := by simpa using h.smul (-1 : R)

end Ring

section CommRingCumulants

variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {a : A}

/-- Odd-cardinality constant-tuple infinitesimal free cumulants of an infinitesimally even element
vanish. -/
theorem IsInfinitesimallyEven.infFreeCumulant_const_of_odd (h : IsInfinitesimallyEven φ φ' a)
    {α : Type*} [LinearOrder α] {s : Finset α} (hs : Odd #s) :
    infFreeCumulant φ φ' (fun _ ↦ a) s = 0 := by
  rw [infFreeCumulant_def]; refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨B, hB, hBodd⟩ := exists_mem_parts_odd_of_odd π.1 hs
  rw [infPartitionMoment_const, infPartitionEval_def]
  have hsum0 : ∑ V ∈ π.1.parts, φ' (a ^ #V) * ∏ C ∈ π.1.parts.erase V, φ (a ^ #C) = 0 :=
    sum_eq_zero fun V _ ↦ by
      by_cases hVB : B = V
      · subst hVB; rw [h.apply'_pow_of_odd hBodd, zero_mul]
      · rw [prod_eq_zero (mem_erase.2 ⟨hVB, hB⟩) (h.isEvenElement.apply_pow_of_odd hBodd), mul_zero]
  rw [hsum0, mul_zero]

/-- Under `φ' 1 = 0`, an element `a` is infinitesimally even if and only if it is even with
respect to `φ` and all odd-order constant-tuple infinitesimal free cumulants
`κ'_{2k + 1}(a, …, a)` vanish. -/
theorem isInfinitesimallyEven_iff_infFreeCumulant_two_mul_add_one (hφ' : φ' 1 = 0) :
    IsInfinitesimallyEven φ φ' a ↔
      IsEvenElement φ a ∧
        ∀ k : ℕ, infFreeCumulant φ φ' (fun _ : Fin (2 * k + 1) ↦ a) univ = 0 := by
  refine ⟨fun h ↦ ⟨h.isEvenElement, fun k ↦ h.infFreeCumulant_const_of_odd ⟨k, by simp⟩⟩,
    fun ⟨heven, hk⟩ ↦ isInfinitesimallyEven_iff.2 ⟨heven, hφ', fun k ↦ ?_⟩⟩
  have hm := apply'_pow_card_eq_sum_infPartitionCumulant φ φ' a
    (univ_nonempty (α := Fin (2 * k + 1)))
  rw [card_univ, Fintype.card_fin] at hm; rw [hm]; refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨B, hB, m, hmB⟩ := exists_mem_parts_odd_of_odd π.1 ⟨k, by simp⟩
  rw [infPartitionCumulant_def, infPartitionEval_def]; refine sum_eq_zero fun V _ ↦ ?_
  by_cases hVB : B = V
  · subst hVB
    have hinf : infFreeCumulant φ φ' (fun _ ↦ a) B = 0 := by
      rw [infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin]
      let e : Fin (2 * m + 1) ≃o Fin #B := Fin.castOrderIso hmB.symm
      have himg : (univ : Finset (Fin (2 * m + 1))).image e = univ := by
        ext x; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm x, by simp⟩⟩
      rw [← himg, ← infFreeCumulant_comp_of_strictMonoOn φ φ' (e.strictMono.strictMonoOn _)]
      exact hk m
    rw [hinf, zero_mul]
  · rw [prod_eq_zero (mem_erase.2 ⟨hVB, hB⟩) (heven.freeCumulant_const_of_odd ⟨m, hmB⟩), mul_zero]

/-- Under `φ 1 = 1` and `φ' 1 = 0`, `a` is infinitesimally even if and only if all odd-order
ordinary and infinitesimal constant-tuple free cumulants vanish. -/
theorem isInfinitesimallyEven_iff_freeCumulant_and_infFreeCumulant_two_mul_add_one
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) :
    IsInfinitesimallyEven φ φ' a ↔
      ∀ k : ℕ, freeCumulant φ (fun _ : Fin (2 * k + 1) ↦ a) univ = 0 ∧
        infFreeCumulant φ φ' (fun _ : Fin (2 * k + 1) ↦ a) univ = 0 := by
  rw [isInfinitesimallyEven_iff_infFreeCumulant_two_mul_add_one hφ',
    isEvenElement_iff_freeCumulant_two_mul_add_one hφ, forall_and]

/-- Sums of infinitesimally even elements in infinitesimally free subalgebras are infinitesimally
even. -/
theorem IsInfinitesimalFree.isInfinitesimallyEven_sum {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {T : Finset ι}
    {a : ι → A} (haB : ∀ i ∈ T, a i ∈ B i)
    (ha : ∀ i ∈ T, IsInfinitesimallyEven φ φ' (a i)) :
    IsInfinitesimallyEven φ φ' (∑ i ∈ T, a i) := by
  refine (isInfinitesimallyEven_iff_infFreeCumulant_two_mul_add_one hφ').2
    ⟨(isInfinitesimalFree_iff.1 h).1.isEvenElement_sum hφ haB
      (fun i hi ↦ (ha i hi).isEvenElement), fun k ↦ ?_⟩
  rw [infFreeCumulant_sum_of_free_semiring h hφ hφ' (fun i hi _ _ ↦ haB i hi) univ_nonempty]
  exact sum_eq_zero fun i hi ↦ (ha i hi).infFreeCumulant_const_of_odd ⟨k, by simp⟩

/-- The sum of two infinitesimally even elements in distinct infinitesimally free subalgebras is
infinitesimally even. -/
theorem IsInfinitesimalFree.isInfinitesimallyEven_add {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) {i j : ι} (hij : i ≠ j) {a b : A} (haB : a ∈ B i)
    (hbB : b ∈ B j) (ha : IsInfinitesimallyEven φ φ' a) (hb : IsInfinitesimallyEven φ φ' b) :
    IsInfinitesimallyEven φ φ' (a + b) := by
  classical
  have hsum := h.isInfinitesimallyEven_sum ha.apply_one ha.apply'_one (T := {i, j})
    (a := fun k ↦ if k = i then a else b)
    (fun k hk ↦ by rcases mem_insert.1 hk with rfl | hk' <;> simp_all [hij.symm])
    (fun k hk ↦ by rcases mem_insert.1 hk with rfl | hk' <;> simp_all [hij.symm])
  simpa [sum_pair hij, hij.symm] using hsum

/-- The sum of a finite subfamily of infinitesimally freely independent infinitesimally even
elements is infinitesimally even. -/
theorem IsInfinitesimalFreeElements.isInfinitesimallyEven_sum {a : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' a) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {T : Finset ι}
    (ha : ∀ i ∈ T, IsInfinitesimallyEven φ φ' (a i)) :
    IsInfinitesimallyEven φ φ' (∑ i ∈ T, a i) :=
  (isInfinitesimalFreeElements_iff.1 h).isInfinitesimallyEven_sum hφ hφ'
    (fun i _ ↦ Algebra.self_mem_adjoin_singleton R (a i)) ha

/-- The sum of two distinct infinitesimally freely independent infinitesimally even elements is
infinitesimally even. -/
theorem IsInfinitesimalFreeElements.isInfinitesimallyEven_add {a : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' a) {i j : ι} (hij : i ≠ j)
    (hi : IsInfinitesimallyEven φ φ' (a i)) (hj : IsInfinitesimallyEven φ φ' (a j)) :
    IsInfinitesimallyEven φ φ' (a i + a j) :=
  (isInfinitesimalFreeElements_iff.1 h).isInfinitesimallyEven_add hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _) hi hj

end CommRingCumulants

end InfinitesimallyEven

/-! ### Adjoint-product infinitesimal free cumulants -/

section AdjointProductCumulants

private def rotBlock {n : ℕ} (B : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  ((univ : Finset (Fin (2 * n))).filter fun x : Fin (2 * n) ↦
    (⟨(x : ℕ) / 2, by omega⟩ : Fin n) ∈ B).map (finRotate (2 * n)).symm.toEmbedding

private lemma parts_rotatedPairComap (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (rotatedPairComap n π).1.parts = π.1.parts.image rotBlock := by
  rw [rotatedPairComap_def, parts_rotate_symm, parts_pairComap, image_image]
  refine image_congr fun B _ ↦ ?_
  ext z; dsimp only [Function.comp_apply, rotBlock]
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and]

private lemma val_finRotate {m : ℕ} (z : Fin m) :
    (finRotate m z : ℕ) = if (z : ℕ) + 1 = m then 0 else (z : ℕ) + 1 := by
  cases m with
  | zero => exact z.elim0
  | succ m => rw [coe_finRotate]; simp [Fin.ext_iff, Fin.val_last]

private lemma card_rotBlock {n : ℕ} (B : Finset (Fin n)) : #(rotBlock B) = 2 * #B := by
  let divTwo : Fin (2 * n) → Fin n := fun x ↦ ⟨(x : ℕ) / 2, by omega⟩
  have hcard : #{x ∈ (univ : Finset (Fin (2 * n))) | divTwo x ∈ B} =
      #(B ×ˢ (univ : Finset (Fin 2))) :=
    card_bij (fun x _ ↦ (divTwo x, ⟨(x : ℕ) % 2, by omega⟩))
      (fun x hx ↦ mem_product.2 ⟨(mem_filter.1 hx).2, mem_univ _⟩)
      (fun x1 _ x2 _ h ↦ Fin.ext (by
        have h1 : (x1 : ℕ) / 2 = (x2 : ℕ) / 2 := congrArg (fun p ↦ p.1.1) h
        have h2 : (x1 : ℕ) % 2 = (x2 : ℕ) % 2 := congrArg (fun p ↦ p.2.1) h
        omega))
      fun ⟨k, b⟩ hkb ↦ by
        have := b.is_lt; let x : Fin (2 * n) := ⟨2 * k.1 + b.1, by omega⟩
        have hxdiv : divTwo x = k := Fin.ext (by dsimp [divTwo, x]; omega)
        exact ⟨x, mem_filter.2 ⟨mem_univ _, hxdiv ▸ (mem_product.1 hkb).1⟩,
          Prod.ext hxdiv (Fin.ext (by dsimp [x]; omega))⟩
  rw [rotBlock, card_map, hcard, card_product, card_univ, Fintype.card_fin, mul_comm]

private lemma even_card_of_mem_parts_rotatedPairComap {n : ℕ}
    (π : NoncrossingPartition (univ : Finset (Fin n)))
    {D : Finset (Fin (2 * n))} (hD : D ∈ (rotatedPairComap n π).1.parts) : Even #D := by
  rw [parts_rotatedPairComap] at hD; obtain ⟨B, -, rfl⟩ := mem_image.1 hD
  rw [card_rotBlock]; exact ⟨#B, Nat.two_mul #B⟩

private lemma rotBlock_orderEmb_word {n : ℕ} (hn : 0 < n)
    (π : NoncrossingPartition (univ : Finset (Fin n))) {B : Finset (Fin n)} (hB : B ∈ π.1.parts) :
    ∃ f : Fin (2 * (#B - 1 + 1)) ↪o Fin (2 * n),
      (univ : Finset (Fin (2 * (#B - 1 + 1)))).image f = rotBlock B ∧
        ∀ i : Fin (2 * (#B - 1 + 1)), Even ((f i : Fin (2 * n)) : ℕ) ↔
          !rDiagonalWord (!decide ((⟨0, hn⟩ : Fin n) ∈ B)) (2 * (#B - 1 + 1)) i := by
  let k0 : Fin n := ⟨0, hn⟩; set D := rotBlock B
  have hD_mem : D ∈ (rotatedPairComap n π).1.parts :=
    (parts_rotatedPairComap n π).symm ▸ mem_image_of_mem _ hB
  have hBne := π.1.nonempty_of_mem_parts hB
  have hcardD : #D = 2 * (#B - 1 + 1) := by
    have hc : #D = 2 * #B := card_rotBlock B; have := hBne.card_pos; omega
  have hDne : D.Nonempty := by rw [← card_pos, hcardD]; omega
  let e := D.orderEmbOfFin rfl
  have he_surj {z : Fin (2 * n)} (hz : z ∈ D) : ∃ j, e j = z := by
    simpa using (show z ∈ univ.image e by rwa [image_orderEmbOfFin_univ])
  have hmem (z : Fin (2 * n)) :
      z ∈ D ↔ (⟨((finRotate (2 * n) z : Fin (2 * n)) : ℕ) / 2, by omega⟩ : Fin n) ∈ B := by
    dsimp only [D, rotBlock]; simp only [mem_map_equiv, mem_filter, mem_univ, true_and]; rfl
  have hpar0 : Even ((e ⟨0, hDne.card_pos⟩ : Fin (2 * n)) : ℕ) ↔ k0 ∈ B := by
    have he0_le (z : Fin (2 * n)) (hz : z ∈ D) : e ⟨0, hDne.card_pos⟩ ≤ z := by
      obtain ⟨j, rfl⟩ := he_surj hz; exact e.monotone (Fin.le_def.2 (Nat.zero_le _))
    by_cases hk0 : k0 ∈ B
    · have hz0 : (⟨0, by omega⟩ : Fin (2 * n)) ∈ D := (hmem _).2 <| by
        convert hk0 using 1; refine Fin.ext ?_
        dsimp [k0]; rw [val_finRotate]; dsimp; split_ifs <;> omega
      rw [le_antisymm (he0_le _ hz0) (Fin.le_def.2 (Nat.zero_le _))]
      exact iff_of_true Even.zero hk0
    · refine iff_of_false ?_ hk0
      let k := B.min' hBne; have hkB := B.min'_mem hBne
      have : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk0 ((Fin.ext h0 : k = k0) ▸ hkB)
      let m : Fin (2 * n) := ⟨2 * k.1 - 1, by omega⟩
      have hm_in : m ∈ D := (hmem m).2 <| by
        convert hkB using 1; refine Fin.ext ?_
        dsimp [m]; rw [val_finRotate]; dsimp; have := k.is_lt; split_ifs <;> omega
      have hm_le : m ≤ e ⟨0, hDne.card_pos⟩ := by
        let w0 := e ⟨0, hDne.card_pos⟩
        have hkle : k ≤ ⟨((finRotate (2 * n) w0 : Fin (2 * n)) : ℕ) / 2, by omega⟩ :=
          B.min'_le _ ((hmem w0).1 (orderEmbOfFin_mem D rfl _))
        rw [Fin.le_def] at hkle ⊢; dsimp at hkle; rw [val_finRotate] at hkle
        dsimp [m]; split_ifs at hkle <;> omega
      rw [le_antisymm (he0_le _ hm_in) hm_le]; dsimp [m]; rw [Nat.even_iff]; omega
  have hj_par (val : ℕ) (hval : val < #D) :
      Even ((e ⟨val, hval⟩ : Fin (2 * n)) : ℕ) ↔ (k0 ∈ B ↔ Even val) := by
    induction val with
    | zero => simpa using hpar0
    | succ r ihr =>
      let ir : Fin #D := ⟨r, by omega⟩; let ir1 : Fin #D := ⟨r + 1, hval⟩
      have hstep : ∀ z ∈ D, ¬(e ir < z ∧ z < e ir1) := fun z hz ⟨h1, h2⟩ ↦ by
        obtain ⟨j, rfl⟩ := he_surj hz
        have hj1 := Fin.lt_def.1 (e.lt_iff_lt.1 h1); have hj2 := Fin.lt_def.1 (e.lt_iff_lt.1 h2)
        dsimp [ir, ir1] at hj1 hj2; omega
      have hcons := not_even_iff_even_of_consecutive
        (fun E hE ↦ even_card_of_mem_parts_rotatedPairComap π hE) hD_mem
        (orderEmbOfFin_mem D rfl ir) (orderEmbOfFin_mem D rfl ir1)
        (e.strictMono (by rw [Fin.lt_def]; dsimp [ir, ir1]; omega)) hstep
      have ih' := ihr (by omega); rw [Nat.even_add_one]; tauto
  let f : Fin (2 * (#B - 1 + 1)) ↪o Fin (2 * n) :=
    (Fin.castOrderIso hcardD.symm).toOrderEmbedding.trans e
  have himg_f : (univ : Finset (Fin (2 * (#B - 1 + 1)))).image f = D := by
    ext z; simp only [f, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, mem_image,
      mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ orderEmbOfFin_mem D rfl _, fun hz ↦ ?_⟩
    obtain ⟨j, rfl⟩ := he_surj hz; exact ⟨Fin.castOrderIso hcardD j, by simp⟩
  refine ⟨f, himg_f, fun i ↦ ?_⟩; change Even ((e ⟨i.1, _⟩ : Fin (2 * n)) : ℕ) ↔ _
  rw [hj_par i.1 (hcardD.symm ▸ i.is_lt), rDiagonalWord_apply]
  by_cases hk0B : k0 ∈ B <;> by_cases hi_ev : Even (i : ℕ) <;> simp [k0, hk0B, hi_ev]

private lemma infFreeCumulant_mul_eq_sum_rotBlock {R A : Type*} [CommRing R] [Monoid A]
    (φ φ' : A → R) {n : ℕ} (x y : Fin n → A)
    (hodd : ∀ D : Finset (Fin (2 * n)), Odd #D → freeCumulant φ (fun i : Fin (2 * n) ↦
      if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩) D = 0)
    (hodd' : ∀ D : Finset (Fin (2 * n)), Odd #D → infFreeCumulant φ φ' (fun i : Fin (2 * n) ↦
      if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩) D = 0) :
    infFreeCumulant φ φ' (fun k : Fin n ↦ x k * y k) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        infPartitionEval
          (fun B ↦ freeCumulant φ (fun i : Fin (2 * n) ↦
            if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩)
            (rotBlock B))
          (fun B ↦ infFreeCumulant φ φ' (fun i : Fin (2 * n) ↦
            if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩)
            (rotBlock B)) π.1 := by
  classical
  let w : Fin (2 * n) → A := fun i ↦
    if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩
  have hpair : (fun k : Fin n ↦ x k * y k) =
      fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ := funext fun k ↦ by
    have hk1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    simp [w, show Even (2 * k.1) from ⟨k.1, by omega⟩,
      show ¬Even (2 * k.1 + 1) by rw [Nat.even_iff]; omega, hk1]
  rw [hpair, infFreeCumulant_mul_pair_eq_sum]
  have hsplit :
      (∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n))) with σ ⊔ pairComap n ⊥ = ⊤,
        infPartitionCumulant φ φ' w σ) =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with σ ⊔ pairComap n ⊥ = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D,
          infPartitionCumulant φ φ' w σ := by
    refine (sum_subset (fun σ hσ ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2.1⟩)
      fun σ hσ hnot ↦ ?_).symm
    have hneven : ¬∀ D ∈ σ.1.parts, Even #D :=
      fun hev ↦ hnot (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2, hev⟩)
    push Not at hneven; obtain ⟨D, hD, hDodd⟩ := hneven
    rw [infPartitionCumulant_def, infPartitionEval_def]; refine sum_eq_zero fun V _ ↦ ?_
    by_cases hVD : D = V
    · subst hVD; rw [hodd' D hDodd, zero_mul]
    · rw [prod_eq_zero (mem_erase.2 ⟨hVD, hD⟩) (hodd D hDodd), mul_zero]
  rw [hsplit, sum_subtype _ fun σ ↦ by rw [mem_filter, and_iff_right (mem_univ σ)]]
  refine Fintype.sum_equiv (evenBlockSupPairEquiv n) _ _ fun σ ↦ ?_
  conv_lhs =>
    rw [← (evenBlockSupPairEquiv n).symm_apply_apply σ, evenBlockSupPairEquiv_symm_apply_coe]
  have hrot_inj : Function.Injective (rotBlock (n := n)) := fun B C hBC ↦ by
    have h' := map_injective (finRotate (2 * n)).symm.toEmbedding hBC
    ext k; have hk := Finset.ext_iff.1 h' ⟨2 * k.1, by omega⟩
    simpa only [mem_filter, mem_univ, true_and,
      show (⟨(2 * k.1) / 2, by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)] using hk
  rw [infPartitionCumulant_def, infPartitionEval_def, infPartitionEval_def,
    parts_rotatedPairComap, sum_image (fun B _ C _ hBC ↦ hrot_inj hBC)]
  refine sum_congr rfl fun B _ ↦ congrArg _ ?_
  have herase : ((evenBlockSupPairEquiv n σ).1.parts.image rotBlock).erase (rotBlock B) =
      ((evenBlockSupPairEquiv n σ).1.parts.erase B).image rotBlock := by
    ext D; simp only [mem_erase, mem_image]
    exact ⟨fun ⟨hne, C, hC, hDC⟩ ↦ ⟨C, ⟨fun h ↦ hne (h ▸ hDC ▸ rfl), hC⟩, hDC⟩,
      fun ⟨C, ⟨hne, hC⟩, hDC⟩ ↦ ⟨fun h ↦ hne (hrot_inj (hDC.trans h)), C, hC, hDC⟩⟩
  rw [herase, prod_image (fun B₁ _ B₂ _ hB₁₂ ↦ hrot_inj hB₁₂)]

/-- **Product-of-pairs expansion for `κ'_n(a * star a, …, a * star a)`.** -/
theorem infFreeCumulant_mul_star_const_eq_sum_pair {R A : Type*} [CommRing R] [Monoid A]
    [StarMul A] (φ φ' : A → R) (a : A) (n : ℕ) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ a * star a) univ =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n))) with σ ⊔ pairComap n ⊥ = ⊤,
        infPartitionCumulant φ φ' (fun i : Fin (2 * n) ↦ if Even (i : ℕ) then a else star a) σ := by
  let w : Fin (2 * n) → A := fun i ↦ if Even (i : ℕ) then a else star a
  have hpair : (fun _ : Fin n ↦ a * star a) =
      fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ := funext fun k ↦ by
    simp [w, show Even (2 * k.1) from ⟨k.1, by omega⟩,
      show ¬Even (2 * k.1 + 1) by rw [Nat.even_iff]; omega]
  rw [hpair, infFreeCumulant_mul_pair_eq_sum]

/-- **Product-of-pairs expansion for `κ'_n(star a * a, …, star a * a)`.** -/
theorem infFreeCumulant_star_mul_const_eq_sum_pair {R A : Type*} [CommRing R] [Monoid A]
    [StarMul A] (φ φ' : A → R) (a : A) (n : ℕ) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ star a * a) univ =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n))) with σ ⊔ pairComap n ⊥ = ⊤,
        infPartitionCumulant φ φ' (fun i : Fin (2 * n) ↦ if Even (i : ℕ) then star a else a) σ := by
  simpa using infFreeCumulant_mul_star_const_eq_sum_pair φ φ' (star a) n

section InfRDiagonalAdjointProduct

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] [StarRing A]
  {φ φ' : A →ₗ[R] R} {a : A}

/-- *Adjoint-product infinitesimal free cumulants via Leibniz partition evaluation*: for an
infinitesimally `R`-diagonal element `a` and `n ≠ 0`, `κ'_n(a * star a, …, a * star a)` equals
the sum over `π ∈ NC(n)` of `infPartitionEval` evaluating the block containing `0` by
`(α_{|B|-1}, α'_{|B|-1})` and every other block `B` by `(β_{|B|-1}, β'_{|B|-1})`. -/
theorem IsInfinitesimalRDiagonal.infFreeCumulant_mul_star_const_eq_sum_infPartitionEval
    (h : IsInfinitesimalRDiagonal φ φ' a) {n : ℕ} (hn : n ≠ 0) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ a * Star.star a) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        infPartitionEval
          (fun B ↦ rDiagonalDeterminingSequence φ a
            (!decide ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ B)) (#B - 1))
          (fun B ↦ infRDiagonalDeterminingSequence φ φ' a
            (!decide ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ B)) (#B - 1)) π.1 := by
  classical
  let w : Fin (2 * n) → A := fun i ↦ if Even (i : ℕ) then a else Star.star a
  have hcomp (D : Finset (Fin (2 * n))) : (fun i : Fin #D ↦ w (D.orderEmbOfFin rfl i)) =
      fun i : Fin #D ↦
        if !decide (Even ((D.orderEmbOfFin rfl i : Fin (2 * n)) : ℕ)) then Star.star a else a :=
    funext fun i ↦ by dsimp [w]; split_ifs <;> simp_all
  have hodd_ord (D : Finset (Fin (2 * n))) (hD : Odd #D) : freeCumulant φ w D = 0 := by
    obtain ⟨k, hk⟩ := hD
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin, Function.comp_def, hcomp]
    exact h.isRDiagonal.freeCumulant_eq_zero (by omega) _ fun ⟨_m, _, _hm, _⟩ ↦ by omega
  have hodd_inf (D : Finset (Fin (2 * n))) (hD : Odd #D) : infFreeCumulant φ φ' w D = 0 := by
    obtain ⟨k, hk⟩ := hD
    rw [infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin, Function.comp_def, hcomp]
    exact h.infFreeCumulant_eq_zero (by omega) _ fun ⟨_m, _, _hm, _⟩ ↦ by omega
  rw [infFreeCumulant_mul_eq_sum_rotBlock φ φ' (fun _ ↦ a) (fun _ ↦ Star.star a) hodd_ord hodd_inf]
  refine sum_congr rfl fun π _ ↦ ?_; let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [infPartitionEval_def, infPartitionEval_def]; refine sum_congr rfl fun V hV ↦ ?_
  have heval {B : Finset (Fin n)} (hB : B ∈ π.1.parts) :
      freeCumulant φ w (rotBlock B) =
        rDiagonalDeterminingSequence φ a (!decide (k0 ∈ B)) (#B - 1) ∧
      infFreeCumulant φ φ' w (rotBlock B) =
        infRDiagonalDeterminingSequence φ φ' a (!decide (k0 ∈ B)) (#B - 1) := by
    obtain ⟨f, himg, hpar⟩ := rotBlock_orderEmb_word (Nat.pos_of_ne_zero hn) π hB
    have hword : w ∘ f = fun i : Fin (2 * (#B - 1 + 1)) ↦
        if rDiagonalWord (!decide (k0 ∈ B)) (2 * (#B - 1 + 1)) i then Star.star a else a := by
      funext i; simp only [Function.comp_apply, w]
      have hiff : Even ((f i : Fin (2 * n)) : ℕ) ↔
          rDiagonalWord (!decide (k0 ∈ B)) (2 * (#B - 1 + 1)) i = false := by
        rw [hpar i, Bool.not_eq_true']
      by_cases hev : Even ((f i : Fin (2 * n)) : ℕ)
      · simp [hev, hiff.1 hev]
      · simp [hev, Bool.eq_true_of_not_eq_false (mt hiff.2 hev)]
    exact ⟨by rw [← himg, ← freeCumulant_comp_of_strictMonoOn φ (f.strictMono.strictMonoOn _),
        hword, rDiagonalDeterminingSequence_def],
      by rw [← himg, ← infFreeCumulant_comp_of_strictMonoOn φ φ' (f.strictMono.strictMonoOn _),
        hword, infRDiagonalDeterminingSequence_def]⟩
  rw [(heval hV).2]
  exact congrArg _ (prod_congr rfl fun B hB ↦ (heval (mem_of_mem_erase hB)).1)

/-- *Adjoint-product infinitesimal free cumulants of an infinitesimally `R`-diagonal element*:
for `n ≠ 0` and `k0 := ⟨0, Nat.pos_of_ne_zero hn⟩`, `κ'_n(a * star a, …, a * star a)` expands
over `π ∈ NC(n)` as
`α'_{|π(k0)|-1} ∏_{B ≠ π(k0)} β_{|B|-1} + α_{|π(k0)|-1} ∑_{B ≠ π(k0)} β'_{|B|-1} ∏ β_{|C|-1}`
(where the inner product runs over `C ∈ π.parts` with `C ≠ π(k0), B`). -/
theorem IsInfinitesimalRDiagonal.infFreeCumulant_mul_star_const
    (h : IsInfinitesimalRDiagonal φ φ' a) {n : ℕ} (hn : n ≠ 0) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ a * Star.star a) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        (infRDiagonalDeterminingSequence φ φ' a false
            (#(π.1.part ⟨0, Nat.pos_of_ne_zero hn⟩) - 1) *
          ∏ B ∈ π.1.parts with (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ B,
            rDiagonalDeterminingSequence φ a true (#B - 1) +
        rDiagonalDeterminingSequence φ a false
            (#(π.1.part ⟨0, Nat.pos_of_ne_zero hn⟩) - 1) *
          ∑ B ∈ π.1.parts with (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ B,
            infRDiagonalDeterminingSequence φ φ' a true (#B - 1) *
              ∏ C ∈ (π.1.parts.filter
                ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ ·)).erase B,
                rDiagonalDeterminingSequence φ a true (#C - 1)) := by
  classical
  rw [h.infFreeCumulant_mul_star_const_eq_sum_infPartitionEval hn]
  refine sum_congr rfl fun π _ ↦ ?_
  let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩; let V0 := π.1.part k0
  have hV0 : V0 ∈ π.1.parts := π.1.part_mem.2 (mem_univ k0)
  have hk0V0 : k0 ∈ V0 := π.1.mem_part_self.2 (mem_univ k0)
  have herase_eq : π.1.parts.erase V0 = π.1.parts.filter (k0 ∉ ·) := by
    ext B; simp only [mem_erase, mem_filter]
    exact ⟨fun ⟨hBV0, hB⟩ ↦ ⟨hB, fun hk0B ↦ hBV0 (π.1.part_eq_of_mem hB hk0B).symm⟩,
      fun ⟨hB, hk0B⟩ ↦ ⟨fun heq ↦ hk0B (heq ▸ hk0V0), hB⟩⟩
  rw [infPartitionEval_def, ← add_sum_erase _ _ hV0, herase_eq]; congr 1
  · simp only [k0, hk0V0, decide_true, Bool.not_true]
    exact congrArg _ (prod_congr rfl fun B hB ↦ by simp [(mem_filter.1 hB).2])
  · rw [mul_sum]; refine sum_congr rfl fun B hB ↦ ?_
    obtain ⟨_, hk0B⟩ := mem_filter.1 hB
    have hV0_in : V0 ∈ π.1.parts.erase B := mem_erase.2 ⟨fun heq ↦ hk0B (heq ▸ hk0V0), hV0⟩
    have herase2 : (π.1.parts.erase B).erase V0 = (π.1.parts.filter (k0 ∉ ·)).erase B := by
      rw [← herase_eq, erase_right_comm]
    rw [← mul_prod_erase _ _ hV0_in, mul_left_comm, herase2]
    simp only [k0, hk0V0, hk0B, decide_true, decide_false, Bool.not_true, Bool.not_false]
    exact congrArg _ (congrArg _ (prod_congr rfl fun C hC ↦ by
      simp [(mem_filter.1 (mem_of_mem_erase hC)).2]))

/-- *Adjoint-product infinitesimal free cumulants of `star a * a` via `infPartitionEval`* for an
infinitesimally `R`-diagonal element `a`. -/
theorem IsInfinitesimalRDiagonal.infFreeCumulant_star_mul_const_eq_sum_infPartitionEval
    (h : IsInfinitesimalRDiagonal φ φ' a) {n : ℕ} (hn : n ≠ 0) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ Star.star a * a) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        infPartitionEval
          (fun B ↦ rDiagonalDeterminingSequence φ a
            (decide ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ B)) (#B - 1))
          (fun B ↦ infRDiagonalDeterminingSequence φ φ' a
            (decide ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ B)) (#B - 1)) π.1 := by
  have hst := h.star.infFreeCumulant_mul_star_const_eq_sum_infPartitionEval hn
  simpa only [star_star, infPartitionEval_def, rDiagonalDeterminingSequence_star,
    infRDiagonalDeterminingSequence_star, Bool.not_not] using hst

/-- *Adjoint-product infinitesimal free cumulants of `star a * a`* for an infinitesimally
`R`-diagonal element `a`: identical to `infFreeCumulant_mul_star_const` with `false` and `true`
determining sequences swapped. -/
theorem IsInfinitesimalRDiagonal.infFreeCumulant_star_mul_const
    (h : IsInfinitesimalRDiagonal φ φ' a) {n : ℕ} (hn : n ≠ 0) :
    infFreeCumulant φ φ' (fun _ : Fin n ↦ Star.star a * a) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        (infRDiagonalDeterminingSequence φ φ' a true
            (#(π.1.part ⟨0, Nat.pos_of_ne_zero hn⟩) - 1) *
          ∏ B ∈ π.1.parts with (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ B,
            rDiagonalDeterminingSequence φ a false (#B - 1) +
        rDiagonalDeterminingSequence φ a true
            (#(π.1.part ⟨0, Nat.pos_of_ne_zero hn⟩) - 1) *
          ∑ B ∈ π.1.parts with (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ B,
            infRDiagonalDeterminingSequence φ φ' a false (#B - 1) *
              ∏ C ∈ (π.1.parts.filter
                ((⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ ·)).erase B,
                rDiagonalDeterminingSequence φ a false (#C - 1)) := by
  simpa only [star_star, rDiagonalDeterminingSequence_star, infRDiagonalDeterminingSequence_star,
    Bool.not_false, Bool.not_true] using h.star.infFreeCumulant_mul_star_const hn

end InfRDiagonalAdjointProduct

end AdjointProductCumulants

/-! ### Product closure under infinitesimal free independence -/

section ProductClosure

variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] [StarRing A]
  {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}

/-- *Polar infinitesimal `R`-diagonality (`u * x`)*: if `B` is infinitesimally freely independent
with respect to `(φ, φ')`, `i ≠ j`, `u` is infinitesimally `R`-diagonal with `u, star u ∈ B i`,
and `x, star x ∈ B j`, then `u * x` is infinitesimally `R`-diagonal. -/
theorem IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_right
    (h : IsInfinitesimalFree φ φ' B) {i j : ι} (hij : i ≠ j) {u x : A}
    (hu : IsInfinitesimalRDiagonal φ φ' u) (huB : u ∈ B i) (hsuB : Star.star u ∈ B i)
    (hxB : x ∈ B j) (hsxB : Star.star x ∈ B j) :
    IsInfinitesimalRDiagonal φ φ' (u * x) where
  isRDiagonal := h.isFreelyIndependent.isRDiagonal_mul_right hij hu.isRDiagonal huB hsuB hxB hsxB
  apply'_one := hu.apply'_one
  infFreeCumulant_eq_zero := by
    intro m hm w hw
    classical
    let letter (z : Fin (2 * m)) : A := if w ⟨(z : ℕ) / 2, by omega⟩ then
      if Even (z : ℕ) then Star.star x else Star.star u else if Even (z : ℕ) then u else x
    let lbl (z : Fin (2 * m)) : ι :=
      if Even (z : ℕ) ↔ !w ⟨(z : ℕ) / 2, by omega⟩ then i else j
    have hmem_lbl (z : Fin (2 * m)) : letter z ∈ B (lbl z) := by
      dsimp [letter, lbl]
      by_cases hwz : w ⟨(z : ℕ) / 2, by omega⟩ <;> by_cases hev : Even (z : ℕ) <;>
        simp [hwz, hev, huB, hsuB, hxB, hsxB]
    have hpair : (fun r : Fin m ↦ if w r then Star.star (u * x) else u * x) =
        fun r : Fin m ↦ letter ⟨2 * r.1, by omega⟩ * letter ⟨2 * r.1 + 1, by omega⟩ :=
      funext fun r ↦ by
        have hev0 : Even (2 * r.1) := ⟨r.1, by omega⟩
        have hodd1 : ¬Even (2 * r.1 + 1) := by rw [Nat.even_iff]; omega
        have hr1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        cases hwr : w r <;> simp [letter, hr1, hwr, hev0, hodd1, star_mul]
    rw [hpair, infFreeCumulant_mul_pair_eq_sum]
    refine sum_eq_zero fun σ hσ ↦ by_contra fun hpart_ne ↦ ?_
    rw [infPartitionCumulant_def, infPartitionEval_def] at hpart_ne
    obtain ⟨V, hV, hV_ne⟩ := exists_ne_zero_of_sum_ne_zero hpart_ne
    have hV_inf_ne : infFreeCumulant φ φ' letter V ≠ 0 := left_ne_zero_of_mul hV_ne
    have hD_free_ne : ∀ D ∈ σ.1.parts.erase V, freeCumulant φ letter D ≠ 0 :=
      fun D hD h0 ↦ hV_ne (by rw [prod_eq_zero hD h0, mul_zero])
    have hpure : ∀ D ∈ σ.1.parts, ∀ a ∈ D, ∀ b ∈ D,
        (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) ↔
          (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩) := by
      intro D hD a ha b hb; by_contra hdiff
      have hlbl_ne : lbl a ≠ lbl b := by
        dsimp [lbl]
        by_cases h1 : (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) <;>
          by_cases h2 : (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩)
        · exact (hdiff (iff_of_true h1 h2)).elim
        · rw [ite_eq_left h1, ite_eq_right h2]; exact hij
        · rw [ite_eq_right h1, ite_eq_left h2]; exact hij.symm
        · exact (hdiff (iff_of_false h1 h2)).elim
      by_cases hDV : D = V
      · subst hDV; exact hV_inf_ne (infFreeCumulant_eq_zero_of_free_semiring h hu.apply_one
          hu.apply'_one (fun z _ ↦ hmem_lbl z) ha hb hlbl_ne)
      · exact hD_free_ne D (mem_erase.2 ⟨hDV, hD⟩) (h.isFreelyIndependent.freeCumulant_eq_zero
          hu.apply_one (fun z _ ↦ hmem_lbl z) ha hb hlbl_ne)
    refine hw (polar_word_combinatorics hm w σ (mem_filter.1 hσ).2 hpure fun S hSne hSD ↦
      by_contra fun hnot_alt ↦ ?_)
    have hletterS : (letter ∘ uPos w) ∘ S.orderEmbOfFin rfl =
        fun q : Fin #S ↦ if w (S.orderEmbOfFin rfl q) then Star.star u else u := funext fun q ↦ by
      dsimp [Function.comp_def, letter]; rw [div_two_uPos]; dsimp [uPos]
      by_cases hr : w (S.orderEmbOfFin rfl q) <;> simp [hr]
    by_cases hSV : S.image (uPos w) = V
    · rw [← hSV] at hV_inf_ne; apply hV_inf_ne
      rw [← infFreeCumulant_comp_of_strictMonoOn φ φ' ((strictMono_uPos w).strictMonoOn ↑S),
        infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin, hletterS]
      exact hu.infFreeCumulant_eq_zero hSne.card_pos.ne' _ hnot_alt
    · apply hD_free_ne _ (mem_erase.2 ⟨hSV, hSD⟩)
      rw [← freeCumulant_comp_of_strictMonoOn φ ((strictMono_uPos w).strictMonoOn ↑S),
        freeCumulant_eq_freeCumulant_comp_orderEmbOfFin, hletterS]
      exact hu.isRDiagonal.freeCumulant_eq_zero hSne.card_pos.ne' _ hnot_alt

/-- *Polar infinitesimal `R`-diagonality (`x * u`)*: under the hypotheses of
`isInfinitesimalRDiagonal_mul_right`, `x * u` is also infinitesimally `R`-diagonal. -/
theorem IsInfinitesimalFree.isInfinitesimalRDiagonal_mul_left
    (h : IsInfinitesimalFree φ φ' B) {i j : ι} (hij : i ≠ j) {u x : A}
    (hu : IsInfinitesimalRDiagonal φ φ' u) (huB : u ∈ B i) (hsuB : Star.star u ∈ B i)
    (hxB : x ∈ B j) (hsxB : Star.star x ∈ B j) :
    IsInfinitesimalRDiagonal φ φ' (x * u) := by
  simpa [star_mul] using (h.isInfinitesimalRDiagonal_mul_right hij hu.star hsuB (by simpa using huB)
    hsxB (by simpa using hxB)).star

section StarElements

variable [StarRing R] [StarModule R A]

/-- If `a : ι → A` are star-infinitesimally free with respect to `(φ, φ')`, `i ≠ j`, and `a i` is
infinitesimally `R`-diagonal, then `a i * a j` is infinitesimally `R`-diagonal. -/
theorem IsStarInfinitesimalFreeElements.isInfinitesimalRDiagonal_mul {a : ι → A}
    (h : IsStarInfinitesimalFreeElements φ φ' a) {i j : ι} (hij : i ≠ j)
    (hi : IsInfinitesimalRDiagonal φ φ' (a i)) : IsInfinitesimalRDiagonal φ φ' (a i * a j) :=
  (isStarInfinitesimalFreeElements_iff.1 h).isInfinitesimalRDiagonal_mul_right hij hi
    (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (show Star.star (a i) ∈ StarAlgebra.adjoin R {a i} from
      star_mem (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _)))
    (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (show Star.star (a j) ∈ StarAlgebra.adjoin R {a j} from
      star_mem (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _)))

/-- If `a : ι → A` are star-infinitesimally free with respect to `(φ, φ')`, `i ≠ j`, and `a i` is
infinitesimally `R`-diagonal, then `a j * a i` is infinitesimally `R`-diagonal. -/
theorem IsStarInfinitesimalFreeElements.isInfinitesimalRDiagonal_mul_left {a : ι → A}
    (h : IsStarInfinitesimalFreeElements φ φ' a) {i j : ι} (hij : i ≠ j)
    (hi : IsInfinitesimalRDiagonal φ φ' (a i)) : IsInfinitesimalRDiagonal φ φ' (a j * a i) :=
  (isStarInfinitesimalFreeElements_iff.1 h).isInfinitesimalRDiagonal_mul_left hij hi
    (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (show Star.star (a i) ∈ StarAlgebra.adjoin R {a i} from
      star_mem (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _)))
    (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (show Star.star (a j) ∈ StarAlgebra.adjoin R {a j} from
      star_mem (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _)))

end StarElements

end ProductClosure

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private abbrev Mat2Q := Matrix (Fin 2) (Fin 2) ℚ

private def matE12 : Mat2Q := Matrix.single 0 1 1

private def matE21 : Mat2Q := Matrix.single 1 0 1

private def matE11 : Mat2Q := Matrix.single 0 0 1

private def matE22 : Mat2Q := Matrix.single 1 1 1

private lemma list_prod_matE_alt :
    ∀ {n : ℕ} (w : Fin (n + 1) → Bool),
      (List.ofFn fun i : Fin (n + 1) ↦ if w i then matE21 else matE12).prod =
      if ∀ i : Fin (n + 1), (h : i.1 + 1 < n + 1) → w ⟨i.1 + 1, h⟩ = !w i then
        if Even (n + 1) then if w 0 then matE22 else matE11
        else if w 0 then matE21 else matE12
      else 0 := by
  have hmul : matE12 * matE12 = 0 ∧ matE21 * matE21 = 0 ∧ matE12 * matE21 = matE11 ∧
      matE21 * matE12 = matE22 ∧ matE12 * matE11 = 0 ∧ matE12 * matE22 = matE12 ∧
      matE21 * matE11 = matE21 ∧ matE21 * matE22 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [matE12, matE21, matE11, matE22, Matrix.mul_apply, Fin.sum_univ_two])
  intro n; induction n with
  | zero =>
    intro w; rw [ite_eq_left (fun i h ↦ by omega), ite_eq_right (by decide)]
    simp [List.ofFn_succ, List.ofFn_zero]
  | succ k ih =>
    intro w; let w' : Fin (k + 1) → Bool := fun i ↦ w i.succ
    rw [List.ofFn_succ, List.prod_cons, ih w']
    by_cases halt : ∀ i : Fin (k + 1), (h : i.1 + 1 < k + 1) → w' ⟨i.1 + 1, h⟩ = !w' i
    · have halt1_iff (h01 : w 1 = !w 0) :
          ∀ i : Fin (k + 2), (h : i.1 + 1 < k + 2) → w ⟨i.1 + 1, h⟩ = !w i := fun i hi ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h01
        · simpa [w', Fin.succ] using halt j (by simp at hi; omega)
      by_cases h01 : w 1 = !w 0
      · rw [ite_eq_left halt, ite_eq_left (halt1_iff h01)]; have h0' : w' 0 = !w 0 := h01
        split_ifs <;> cases h0 : w 0 <;> simp_all [Nat.even_add_one]
      · have hnot : ¬∀ i : Fin (k + 2), (h : i.1 + 1 < k + 2) → w ⟨i.1 + 1, h⟩ = !w i :=
          fun h ↦ h01 (h 0 (by simp))
        have hw'0 : w' 0 = w 0 := by cases h0 : w 0 <;> cases h1 : w 1 <;> simp_all [w']
        rw [ite_eq_left halt, ite_eq_right hnot]; split_ifs <;> cases h0 : w 0 <;> simp_all
    · have hnot : ¬∀ i : Fin (k + 2), (h : i.1 + 1 < k + 2) → w ⟨i.1 + 1, h⟩ = !w i :=
        fun h ↦ halt fun i hi ↦ by simpa [w', Fin.succ] using h i.succ (by simp; omega)
      rw [ite_eq_right halt, ite_eq_right hnot, mul_zero]

/-- Domain-authentic non-vacuity and non-tautology witness on the non-commutative `*`-algebra
`ℚ × Matrix (Fin 2) (Fin 2) ℚ`: for `φ (r, M) = r` and `φ' (r, M) = M 0 0 - M 1 1`,
`a = (0, E₁₂)` is infinitesimally `R`-diagonal with `a * star a ≠ star a * a`, nonzero asymmetric
determining sequences (`α'_n = 1`, `β'_n = -1`), and `φ' ≠ 0`; meanwhile `b = (0, E₁₁)` is
`R`-diagonal for `φ` with `φ' 1 = 0` yet is not infinitesimally `R`-diagonal. -/
theorem exists_isInfinitesimalRDiagonal_matrix :
    ∃ (φ φ' : (ℚ × Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ] ℚ)
      (a b : ℚ × Matrix (Fin 2) (Fin 2) ℚ),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ φ' ≠ 0 ∧ a * star a ≠ star a * a ∧
      IsInfinitesimalRDiagonal φ φ' a ∧
      (∀ n : ℕ, infRDiagonalDeterminingSequence φ φ' a false n = 1) ∧
      (∀ n : ℕ, infRDiagonalDeterminingSequence φ φ' a true n = -1) ∧
      IsRDiagonal φ b ∧ ¬ IsInfinitesimalRDiagonal φ φ' b := by
  let φ : (ℚ × Mat2Q) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ Mat2Q
  let φ' : (ℚ × Mat2Q) →ₗ[ℚ] ℚ :=
    { toFun := fun p ↦ p.2 0 0 - p.2 1 1
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun c p ↦ by simp; ring }
  let a : ℚ × Mat2Q := (0, matE12); let b : ℚ × Mat2Q := (0, matE11)
  have hstar_a : star a = (0, matE21) := Prod.ext rfl (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, matE12, matE21])
  have hstar_b : star b = b := Prod.ext rfl (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, matE11])
  have hblock_zero : ∀ {n : ℕ} (w : Fin n → Bool) (x : ℚ × Mat2Q) (hx : x.1 = 0)
      (hsx : (star x).1 = 0) (B : Finset (Fin n)), B.Nonempty →
      φ (B.sort.map fun i ↦ if w i then star x else x).prod = 0 := by
    intro n w x hx hsx B ⟨u, hu⟩
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 hu)) with
      ⟨i0, _, hs⟩
    rw [hs, List.map_cons, List.prod_cons]; change ((if w i0 then star x else x) * _).1 = 0
    rw [Prod.fst_mul]; cases w i0 <;> simp [hx, hsx]
  have hinf_top : ∀ {n : ℕ}, n ≠ 0 → ∀ (w : Fin n → Bool) (x : ℚ × Mat2Q), x.1 = 0 →
      (star x).1 = 0 →
      infFreeCumulant φ φ' (fun i : Fin n ↦ if w i then star x else x) univ =
        φ' (List.ofFn fun i : Fin n ↦ if w i then star x else x).prod := by
    intro n hn w x hx hsx; have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [infFreeCumulant_def]
    refine (sum_eq_single_of_mem ⊤ (mem_univ _) fun π _ hπ ↦ ?_).trans ?_
    · rw [infPartitionMoment_def, infPartitionEval_def]
      have hsum0 : ∑ V ∈ π.1.parts, φ' (V.sort.map fun i ↦ if w i then star x else x).prod *
          ∏ C ∈ π.1.parts.erase V, φ (C.sort.map fun i ↦ if w i then star x else x).prod = 0 :=
        sum_eq_zero fun V hV ↦ by
          obtain ⟨C, hC, -⟩ := exists_ne_part_of_ne_top hπ hV
          rw [prod_eq_zero hC (hblock_zero w x hx hsx C
            (π.1.nonempty_of_mem_parts (mem_of_mem_erase hC))), mul_zero]
      rw [hsum0, mul_zero]
    · rw [NoncrossingPartition.coe_top, infPartitionMoment_top _ _ _ univ_nonempty,
        Fin.sort_univ, List.ofFn_eq_map]; simp
  have hord_zero : ∀ {n : ℕ}, n ≠ 0 → ∀ (w : Fin n → Bool) (x : ℚ × Mat2Q), x.1 = 0 →
      (star x).1 = 0 →
      freeCumulant φ (fun i : Fin n ↦ if w i then star x else x) univ = 0 := by
    intro n hn w x hx hsx; have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [freeCumulant_eq_sum_mu_mul_partitionMoment]; refine sum_eq_zero fun π _ ↦ ?_
    obtain ⟨C, hC⟩ := π.1.parts_nonempty (univ_nonempty (α := Fin n)).ne_empty
    rw [partitionMoment_def, prod_eq_zero hC
      (hblock_zero w x hx hsx C (π.1.nonempty_of_mem_parts hC)), mul_zero]
  have ha_prod_snd : ∀ {n : ℕ} (w : Fin n → Bool),
      (List.ofFn fun i : Fin n ↦ if w i then star a else a).prod.2 =
        (List.ofFn fun i : Fin n ↦ if w i then matE21 else matE12).prod := by
    intro n w; induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Prod.snd_mul,
        ih (fun i ↦ w i.succ)]; congr 1; cases w 0 <;> simp [a, hstar_a]
  have hdet (c : Bool) (n : ℕ) :
      infRDiagonalDeterminingSequence φ φ' a c n = if c then -1 else 1 := by
    rw [infRDiagonalDeterminingSequence_def, hinf_top (by omega) _ a rfl (by simp [hstar_a])]
    change (List.ofFn fun i : Fin (2 * (n + 1)) ↦
        if rDiagonalWord c (2 * (n + 1)) i then star a else a).prod.2 0 0 -
      (List.ofFn fun i : Fin (2 * (n + 1)) ↦
        if rDiagonalWord c (2 * (n + 1)) i then star a else a).prod.2 1 1 = _
    rw [ha_prod_snd]; have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    let w0 : Fin (2 * n + 1 + 1) → Bool :=
      fun i ↦ rDiagonalWord c (2 * (n + 1)) (Fin.cast h2n.symm i)
    have hcast : (List.ofFn fun i : Fin (2 * (n + 1)) ↦
        if rDiagonalWord c (2 * (n + 1)) i then matE21 else matE12) =
        List.ofFn fun i : Fin (2 * n + 1 + 1) ↦ if w0 i then matE21 else matE12 := by
      cases h2n; rfl
    rw [hcast, list_prod_matE_alt w0, ite_eq_left (fun i hi ↦ by
        dsimp [w0]; rw [rDiagonalWord_apply, rDiagonalWord_apply]
        exact bool_eq_not_of_even_succ _ _),
      ite_eq_left ⟨n + 1, by omega⟩, show w0 0 = c by simp [w0, rDiagonalWord_apply]]
    cases c <;> simp [matE11, matE22]
  refine ⟨φ, φ', a, b, rfl, by simp [φ'], ?_, ?_, ⟨⟨rfl, fun hn w _ ↦ hord_zero hn w a rfl
    (by simp [hstar_a])⟩, by simp [φ'], fun {n} hn w hw ↦ ?_⟩,
    fun n ↦ by simpa using hdet false n, fun n ↦ by simpa using hdet true n,
    ⟨rfl, fun hn w _ ↦ hord_zero hn w b rfl (by simp [hstar_b, b])⟩,
    fun hb ↦ by have h0 := hb.apply'_eq_zero; simp [φ', b, matE11] at h0⟩
  · intro h0; have := LinearMap.congr_fun h0 (0, matE11); simp [φ', matE11] at this
  · intro heq; have := congrArg (fun p : ℚ × Mat2Q ↦ p.2 0 0) heq
    simp [a, matE12, Matrix.mul_apply, Fin.sum_univ_two] at this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hinf_top hn w a rfl (by simp [hstar_a])]
    change (List.ofFn fun i : Fin (m + 1) ↦ if w i then star a else a).prod.2 0 0 -
      (List.ofFn fun i : Fin (m + 1) ↦ if w i then star a else a).prod.2 1 1 = 0
    rw [ha_prod_snd, list_prod_matE_alt w]
    split_ifs with halt hev h0 <;>
      first | exact absurd ((isAltWord_iff hn w).2 ⟨hev, halt⟩) hw | simp [matE21, matE12]

/-- Non-vacuity and non-tautology witness for `IsInfinitesimallyEven` on `Polynomial ℚ`:
`Polynomial.X` is infinitesimally even for `(lcoeff 0, lcoeff 2)` with nonzero second moment
`lcoeff 2 (X ^ 2) = 1`, whereas for `(lcoeff 0, lcoeff 3)` it is even under `φ` with `φ' 1 = 0`
yet fails to be infinitesimally even (`lcoeff 3 (X ^ 3) = 1 ≠ 0`). -/
theorem exists_isInfinitesimallyEven_polynomial :
    ∃ (φ φ' ψ' : Polynomial ℚ →ₗ[ℚ] ℚ) (a : Polynomial ℚ),
      IsInfinitesimallyEven φ φ' a ∧ φ' (a ^ 2) = 1 ∧
      IsEvenElement φ a ∧ ψ' 1 = 0 ∧ ¬ IsInfinitesimallyEven φ ψ' a := by
  have hev : IsEvenElement (Polynomial.lcoeff ℚ 0) (Polynomial.X : Polynomial ℚ) :=
    isEvenElement_iff.2 ⟨by simp, fun k ↦ by simp [Polynomial.coeff_X_pow]⟩
  refine ⟨Polynomial.lcoeff ℚ 0, Polynomial.lcoeff ℚ 2, Polynomial.lcoeff ℚ 3, Polynomial.X,
    isInfinitesimallyEven_iff.2 ⟨hev, by simp [Polynomial.coeff_one], fun k ↦ ?_⟩,
    by simp [Polynomial.coeff_X_pow], hev, by simp [Polynomial.coeff_one], fun h ↦ ?_⟩
  · simp [Polynomial.coeff_X_pow, show (2 : ℕ) ≠ 2 * k + 1 by omega]
  · have h3 := h.apply'_pow_two_mul_add_one 1; simp [Polynomial.coeff_X_pow] at h3

end Witnesses

end PaperLib.ProbabilityTheory
