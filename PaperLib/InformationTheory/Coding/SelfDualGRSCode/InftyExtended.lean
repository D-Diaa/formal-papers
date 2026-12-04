module

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.Duality

/-!
# Full-Locus Euclidean Duality and Tuple Formulations of Extended GRS Codes

This module establishes the finite-field power-sum identity at exponent `|F| - 1`, coordinate-
bijection transport of Euclidean self-duality and MDS optimality, full-locus Euclidean duality and
half-rate self-duality for `TauCeti.extendedReedSolomonCode` over finite fields, and the
coordinate-tuple `Fin (n + 1)` formulation of extended Generalized Reed–Solomon and Reed–Solomon
codes built on `TauCeti.extendedGRSEvalLinearMap` via Mathlib's `finSuccEquivLast`.

## Main definitions

* `PaperLib.Coding.finExtendedGRSEvalLinearMap`, `PaperLib.Coding.finExtendedGRSCode`,
  `PaperLib.Coding.finExtendedReedSolomonCode`: coordinate-tuple formulations of extended
  Generalized Reed–Solomon and Reed–Solomon codes on `Fin (n + 1)` via `finSuccEquivLast`, placing
  `(v i : F) * f(α i)` at `Fin.castSucc i` and `f.coeff (k - 1)` at `Fin.last n`.

## Main results

* `PaperLib.FiniteField.sum_pow_card_sub_one`: the power sum `∑ x : F, x ^ (|F| - 1)` over a
  finite field `F` equals `-1`.
* `PaperLib.Coding.isSelfDual_map_funCongrLeft_iff`, `PaperLib.Coding.isMDS_map_funCongrLeft_iff`:
  invariance of Euclidean self-duality and the MDS property under coordinate bijections
  `LinearEquiv.funCongrLeft`.
* `PaperLib.Coding.euclideanDual_extendedReedSolomonCode`,
  `PaperLib.Coding.isSelfDual_extendedReedSolomonCode_half`: full-locus Euclidean duality
  `(extendedReedSolomonCode α k)⊥ = extendedReedSolomonCode α (|F| + 1 - k)` for bijective
  `α : ι → F` and `1 ≤ k ≤ |F|`, and self-duality at `k = (|F| + 1) / 2` for odd `|F|`.
* `PaperLib.Coding.finrank_finExtendedGRSCode`, `PaperLib.Coding.hammingMinDist_finExtendedGRSCode`,
  `PaperLib.Coding.isMDS_finExtendedGRSCode`,
  `PaperLib.Coding.euclideanDual_finExtendedReedSolomonCode`,
  `PaperLib.Coding.isSelfDual_finExtendedReedSolomonCode_half`: exact dimension, minimum Hamming
  distance, MDS optimality, full-locus Euclidean duality, and half-rate self-duality for the
  `Fin (n + 1)` tuple extended GRS and Reed–Solomon codes.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, Amsterdam, 1977 (ISBN 0-444-85193-3).
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003 (ISBN 978-0-521-78280-7).
* A. Zhang and K. Feng, *A Unified Approach to Construct MDS Self-Dual Codes via Reed–Solomon
  Codes*, IEEE Transactions on Information Theory (2020), DOI: 10.1109/tit.2020.2963975.
-/

public section

noncomputable section

open Module Polynomial
open scoped Matrix

/-! ### Power sums over finite fields -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section PowerSums

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F`, the power sum `∑ x : F, x ^ (Fintype.card F - 1)` equals `-1`. -/
theorem sum_pow_card_sub_one :
    ∑ x : F, x ^ (Fintype.card F - 1) = (-1 : F) := by
  classical
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : Fintype.card F - 1 ≠ 0 := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow hpos, zero_add]
  have hcongr : ∑ x ∈ Finset.univ.erase (0 : F), x ^ (Fintype.card F - 1) =
      ∑ _x ∈ Finset.univ.erase (0 : F), (1 : F) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact _root_.FiniteField.pow_card_sub_one_eq_one x (Finset.mem_erase.mp hx).1
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub h1lt.le,
    _root_.FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]

end PowerSums

end PaperLib.FiniteField

namespace PaperLib.Coding

open TauCeti

/-! ### Coordinate-bijection invariance of Euclidean duality and MDS optimality -/

section CoordinateReindex

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- Reindexing a linear code along a coordinate bijection commutes with
`Submodule.euclideanDual`. -/
private theorem euclideanDual_map_funCongrLeft (e : ι ≃ κ) (C : LinearCode F ι) :
    Submodule.euclideanDual (C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap) =
      (Submodule.euclideanDual C).map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap := by
  simpa only [← monomialEquiv_one, inv_one] using
    euclideanDual_map_monomialEquiv (R := F) (1 : ι → Fˣ) e C

/-- Reindexing a linear code along a coordinate bijection preserves Euclidean self-duality. -/
theorem isSelfDual_map_funCongrLeft_iff (e : ι ≃ κ) (C : LinearCode F ι) :
    (C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap).IsSelfDual ↔ C.IsSelfDual := by
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff, euclideanDual_map_funCongrLeft]
  exact (Submodule.map_injective_of_injective
    (LinearEquiv.funCongrLeft F F e.symm).injective).eq_iff

/-- Reindexing a linear code along a coordinate bijection preserves `IsMDS`. -/
theorem isMDS_map_funCongrLeft_iff [DecidableEq F] (e : ι ≃ κ) (C : LinearCode F ι) :
    IsMDS (C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap) ↔ IsMDS C := by
  have hperm : IsPermutationEquivalent C
      (C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap) := by
    rw [isPermutationEquivalent_iff]
    exact ⟨e, rfl⟩
  rw [isMDS_def, isMDS_def]
  constructor
  · rintro ⟨hne, hmds⟩
    have hC0 : C ≠ ⊥ := by
      rintro rfl
      exact hne (Submodule.map_bot _)
    refine ⟨hC0, ?_⟩
    rw [hperm.finrank_eq, hperm.hammingMinDist_eq, Fintype.card_congr e]
    exact hmds
  · rintro ⟨hC0, hmds⟩
    have hne : C.map (LinearEquiv.funCongrLeft F F e.symm).toLinearMap ≠ ⊥ := by
      intro hbot
      apply hC0
      exact Submodule.map_injective_of_injective
        (LinearEquiv.funCongrLeft F F e.symm).injective (hbot.trans (Submodule.map_bot _).symm)
    refine ⟨hne, ?_⟩
    rw [← hperm.finrank_eq, ← hperm.hammingMinDist_eq, ← Fintype.card_congr e]
    exact hmds

end CoordinateReindex

/-! ### Full-locus Euclidean duality and self-duality over finite fields -/

section FullLocusDuality

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- Full-locus Euclidean duality for extended Reed–Solomon codes: when `α : ι → F` is a bijection
onto the finite field `F` and `1 ≤ k ≤ Fintype.card F`, the Euclidean dual of
`extendedReedSolomonCode α k` is `extendedReedSolomonCode α (Fintype.card F + 1 - k)`. -/
theorem euclideanDual_extendedReedSolomonCode {α : ι → F} (hα : Function.Bijective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F) :
    Submodule.euclideanDual (extendedReedSolomonCode α k) =
      extendedReedSolomonCode α (Fintype.card F + 1 - k) := by
  set q := Fintype.card F
  have hcard_ι : Fintype.card ι = q := Fintype.card_of_bijective hα
  have hle : extendedReedSolomonCode α (q + 1 - k) ≤
      Submodule.euclideanDual (extendedReedSolomonCode α k) := by
    rw [extendedReedSolomonCode_def, extendedGRSCode_def]
    rintro y ⟨g, rfl⟩
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [extendedReedSolomonCode_def, extendedGRSCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hdot :
        extendedGRSEvalLinearMap α 1 k f ⬝ᵥ extendedGRSEvalLinearMap α 1 (q + 1 - k) g =
          f.1.coeff (k - 1) * g.1.coeff (q - k) + ∑ a : F, (f.1 * g.1).eval a := by
      have hsub_idx : q + 1 - k - 1 = q - k := by omega
      rw [dotProduct, Fintype.sum_option, extendedGRSEvalLinearMap_apply_none,
        extendedGRSEvalLinearMap_apply_none, hsub_idx]
      congr 1
      have hsum_some :
          ∑ i : ι, extendedGRSEvalLinearMap α 1 k f (some i) *
              extendedGRSEvalLinearMap α 1 (q + 1 - k) g (some i) =
            ∑ i : ι, (f.1 * g.1).eval (α i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Polynomial.eval_mul]
      rw [hsum_some]
      exact Equiv.sum_comp (Equiv.ofBijective α hα) (fun a ↦ (f.1 * g.1).eval a)
    set h : F[X] := f.1 * g.1
    have hh_deg : h ∈ Polynomial.degreeLT F q := by
      rw [Polynomial.mem_degreeLT]
      by_cases hh0 : h = 0
      · rw [hh0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe q
      · have hf0 : f.1 ≠ 0 := left_ne_zero_of_mul hh0
        have hg0 : g.1 ≠ 0 := right_ne_zero_of_mul hh0
        have hdf : f.1.natDegree < k :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
        have hdg : g.1.natDegree < q + 1 - k :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp g.2)
        rw [Polynomial.degree_eq_natDegree hh0, Polynomial.natDegree_mul hf0 hg0]
        exact Nat.cast_lt.mpr (by omega)
    have hh_top : h.coeff (q - 1) = f.1.coeff (k - 1) * g.1.coeff (q - k) := by
      rw [Polynomial.coeff_mul]
      have hmem : (k - 1, q - k) ∈ Finset.antidiagonal (q - 1) := by
        rw [Finset.mem_antidiagonal]
        omega
      refine Finset.sum_eq_single (k - 1, q - k) (fun ab hab hne ↦ ?_)
        (fun hnot ↦ (hnot hmem).elim)
      have hab_eq : ab.1 + ab.2 = q - 1 := Finset.mem_antidiagonal.mp hab
      by_cases ha : k ≤ ab.1
      · have h0 : f.1.coeff ab.1 = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr ha))
        rw [h0, zero_mul]
      · have hb : q + 1 - k ≤ ab.2 := by
          have hne1 : ab.1 ≠ k - 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
          omega
        have h0 : g.1.coeff ab.2 = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp g.2).trans_le (Nat.cast_le.mpr hb))
        rw [h0, mul_zero]
    have hh_expand : h = ∑ m ∈ Finset.range q, Polynomial.monomial m (h.coeff m) := by
      ext m
      change h.coeff m =
        Polynomial.lcoeff F m (∑ j ∈ Finset.range q, Polynomial.monomial j (h.coeff j))
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
      by_cases hmq : m < q
      · rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm])
          (fun hmnot ↦ (hmnot (Finset.mem_range.mpr hmq)).elim)]
        simp
      · rw [Finset.sum_eq_zero (fun j hj ↦ by
          have hne : j ≠ m := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hmq))
          simp [hne])]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hh_deg).trans_le (Nat.cast_le.mpr (not_lt.mp hmq)))
    have hsum_eval : ∑ a : F, h.eval a = -h.coeff (q - 1) := by
      have h1lt : 1 < q := Fintype.one_lt_card
      have hexp_eval : ∀ a : F, h.eval a = ∑ m ∈ Finset.range q, h.coeff m * a ^ m := by
        intro a
        conv_lhs => rw [hh_expand]
        rw [Polynomial.eval_finsetSum]
        exact Finset.sum_congr rfl fun m _ ↦ Polynomial.eval_monomial
      simp_rw [hexp_eval]
      rw [Finset.sum_comm]
      have hterm : ∀ m ∈ Finset.range q,
          ∑ a : F, h.coeff m * a ^ m =
            if m = q - 1 then -h.coeff (q - 1) else 0 := by
        intro m hm
        rw [← Finset.mul_sum]
        have hmq : m < q := Finset.mem_range.mp hm
        by_cases hmeq : m = q - 1
        · subst hmeq
          rw [ite_eq_left rfl, PaperLib.FiniteField.sum_pow_card_sub_one (F := F), mul_neg_one]
        · simp [hmeq, _root_.FiniteField.sum_pow_lt_card_sub_one (K := F) m (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (by omega : q - 1 < q)]
    rw [hdot, hsum_eval, hh_top, add_neg_cancel]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim := Submodule.finrank_add_finrank_euclideanDual (extendedReedSolomonCode α k)
  have hfk1 : Module.finrank F (extendedReedSolomonCode α k) = k :=
    finrank_extendedReedSolomonCode hα.injective (by rw [hcard_ι]; omega)
  have hfk2 : Module.finrank F (extendedReedSolomonCode α (q + 1 - k)) = q + 1 - k :=
    finrank_extendedReedSolomonCode hα.injective (by rw [hcard_ι]; omega)
  rw [hfk1, Fintype.card_option, hcard_ι] at hdim
  rw [hfk2]
  omega

/-- Over a finite field `F` of odd cardinality, when `α : ι → F` is bijective, the half-length
extended Reed–Solomon code `extendedReedSolomonCode α ((Fintype.card F + 1) / 2)` is Euclidean
self-dual. -/
theorem isSelfDual_extendedReedSolomonCode_half {α : ι → F} (hα : Function.Bijective α)
    (hodd : Odd (Fintype.card F)) :
    (extendedReedSolomonCode α ((Fintype.card F + 1) / 2)).IsSelfDual := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := hodd
  have hk1 : 1 ≤ (Fintype.card F + 1) / 2 := by omega
  have hk : (Fintype.card F + 1) / 2 ≤ Fintype.card F := by omega
  have hsub : Fintype.card F + 1 - (Fintype.card F + 1) / 2 = (Fintype.card F + 1) / 2 := by
    omega
  rw [Submodule.isSelfDual_iff, euclideanDual_extendedReedSolomonCode hα hk1 hk, hsub]

end FullLocusDuality

/-! ### Coordinate-tuple `Fin (n + 1)` formulation of extended GRS codes -/

section FinExtended

variable {F : Type*} [Field F]

/-- Coordinate-tuple extended GRS evaluation map `Polynomial.degreeLT F k →ₗ[F] (Fin (n + 1) → F)`,
built from `extendedGRSEvalLinearMap` via `finSuccEquivLast`: it places `(v i : F) * f.eval (α i)`
in `Fin.castSucc i` and `f.coeff (k - 1)` in `Fin.last n`. -/
def finExtendedGRSEvalLinearMap {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (Fin (n + 1) → F) :=
  (LinearEquiv.funCongrLeft F F finSuccEquivLast).toLinearMap.comp
    (extendedGRSEvalLinearMap α v k)

/-- Explicit definition of `finExtendedGRSEvalLinearMap`. -/
theorem finExtendedGRSEvalLinearMap_def {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) :
    finExtendedGRSEvalLinearMap α v k =
      (LinearEquiv.funCongrLeft F F finSuccEquivLast).toLinearMap.comp
        (extendedGRSEvalLinearMap α v k) := (rfl)

/-- At `Fin.castSucc i`, `finExtendedGRSEvalLinearMap α v k f` evaluates `(v i : F) * f(α i)`. -/
@[simp]
theorem finExtendedGRSEvalLinearMap_castSucc {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : Fin n) :
    finExtendedGRSEvalLinearMap α v k f (Fin.castSucc i) = (v i : F) * f.1.eval (α i) := by
  simp [finExtendedGRSEvalLinearMap_def, finSuccEquivLast_castSucc]

/-- At `Fin.last n`, `finExtendedGRSEvalLinearMap α v k f` extracts `f.coeff (k - 1)`. -/
@[simp]
theorem finExtendedGRSEvalLinearMap_last {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) :
    finExtendedGRSEvalLinearMap α v k f (Fin.last n) = f.1.coeff (k - 1) := by
  simp [finExtendedGRSEvalLinearMap_def, finSuccEquivLast_last]

/-- Coordinate-tuple extended GRS code `GRS_k(α, v, ∞) ≤ (Fin (n + 1) → F)`. -/
def finExtendedGRSCode {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) :
    LinearCode F (Fin (n + 1)) :=
  LinearMap.range (finExtendedGRSEvalLinearMap α v k)

/-- Explicit bridge from `finExtendedGRSCode` to `extendedGRSCode` via `finSuccEquivLast`. -/
theorem finExtendedGRSCode_eq_map {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) :
    finExtendedGRSCode α v k =
      (extendedGRSCode α v k).map
        (LinearEquiv.funCongrLeft F F finSuccEquivLast).toLinearMap := by
  rw [finExtendedGRSCode, finExtendedGRSEvalLinearMap_def, LinearMap.range_comp,
    extendedGRSCode_def]

/-- Coordinate-tuple extended standard Reed–Solomon code `GRS_k(α, 1, ∞)`. -/
def finExtendedReedSolomonCode {n : ℕ} (α : Fin n → F) (k : ℕ) : LinearCode F (Fin (n + 1)) :=
  finExtendedGRSCode α 1 k

/-- Unfolding equation `finExtendedReedSolomonCode α k = finExtendedGRSCode α 1 k`. -/
theorem finExtendedReedSolomonCode_def {n : ℕ} (α : Fin n → F) (k : ℕ) :
    finExtendedReedSolomonCode α k = finExtendedGRSCode α 1 k := (rfl)

/-- Dimension of `finExtendedGRSCode α v k` for injective `α` and `k ≤ n + 1`. -/
@[simp]
theorem finrank_finExtendedGRSCode {n : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) {k : ℕ} (hk : k ≤ n + 1) :
    Module.finrank F (finExtendedGRSCode α v k) = k := by
  rw [finExtendedGRSCode_eq_map, LinearEquiv.finrank_map_eq]
  exact finrank_extendedGRSCode hα v (by simpa using hk)

/-- Minimum Hamming distance `n + 2 - k` of `finExtendedGRSCode α v k` for `1 ≤ k ≤ n + 1`. -/
@[simp]
theorem hammingMinDist_finExtendedGRSCode [DecidableEq F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    (finExtendedGRSCode α v k : Set (Fin (n + 1) → F)).hammingMinDist = n + 2 - k := by
  have hperm : IsPermutationEquivalent (extendedGRSCode α v k) (finExtendedGRSCode α v k) := by
    rw [isPermutationEquivalent_iff]
    exact ⟨finSuccEquivLast.symm, (finExtendedGRSCode_eq_map α v k).symm⟩
  rw [← hperm.hammingMinDist_eq, hammingMinDist_extendedGRSCode hα v hk1 (by simpa using hk),
    Fintype.card_option, Fintype.card_fin]
  omega

/-- Maximum Distance Separable optimality of `finExtendedGRSCode α v k` for `1 ≤ k ≤ n + 1`. -/
theorem isMDS_finExtendedGRSCode [DecidableEq F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    IsMDS (finExtendedGRSCode α v k) := by
  rw [finExtendedGRSCode_eq_map]
  exact (isMDS_map_funCongrLeft_iff finSuccEquivLast.symm (extendedGRSCode α v k)).mpr
    (isMDS_extendedGRSCode hα v hk1 (by simpa using hk))

/-- Full-locus Euclidean dual of `finExtendedReedSolomonCode α k` for bijective `α : Fin n → F`. -/
theorem euclideanDual_finExtendedReedSolomonCode [Fintype F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Bijective α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F) :
    Submodule.euclideanDual (finExtendedReedSolomonCode α k) =
      finExtendedReedSolomonCode α (Fintype.card F + 1 - k) := by
  rw [finExtendedReedSolomonCode_def, finExtendedReedSolomonCode_def, finExtendedGRSCode_eq_map,
    finExtendedGRSCode_eq_map]
  have hdual : Submodule.euclideanDual
      ((extendedGRSCode α 1 k).map (LinearEquiv.funCongrLeft F F finSuccEquivLast).toLinearMap) =
      (Submodule.euclideanDual (extendedGRSCode α 1 k)).map
        (LinearEquiv.funCongrLeft F F finSuccEquivLast).toLinearMap :=
    euclideanDual_map_funCongrLeft finSuccEquivLast.symm (extendedGRSCode α 1 k)
  rw [hdual, ← extendedReedSolomonCode_def, ← extendedReedSolomonCode_def,
    euclideanDual_extendedReedSolomonCode hα hk1 hk]

/-- Euclidean self-duality of `finExtendedReedSolomonCode α ((|F| + 1) / 2)` for bijective `α` and
odd `|F|`. -/
theorem isSelfDual_finExtendedReedSolomonCode_half [Fintype F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Bijective α) (hodd : Odd (Fintype.card F)) :
    (finExtendedReedSolomonCode α ((Fintype.card F + 1) / 2)).IsSelfDual := by
  rw [finExtendedReedSolomonCode_def, finExtendedGRSCode_eq_map]
  refine (isSelfDual_map_funCongrLeft_iff finSuccEquivLast.symm (extendedGRSCode α 1 _)).mpr ?_
  rw [← extendedReedSolomonCode_def]
  exact isSelfDual_extendedReedSolomonCode_half hα hodd

end FinExtended

/-! ### Concrete `[6, 3, 4]_5` MDS self-dual witness over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveInfty : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem isMDS_extendedReedSolomonCode_zmod_five :
    IsMDS (extendedReedSolomonCode (id : ZMod 5 → ZMod 5) 3) :=
  isMDS_extendedReedSolomonCode Function.injective_id (by decide) (by simp)

private theorem isSelfDual_extendedReedSolomonCode_zmod_five :
    (extendedReedSolomonCode (id : ZMod 5 → ZMod 5) 3).IsSelfDual := by
  simpa using isSelfDual_extendedReedSolomonCode_half
    (α := (id : ZMod 5 → ZMod 5)) Function.bijective_id (by rw [ZMod.card]; decide)

end ConcreteWitness

end PaperLib.Coding
