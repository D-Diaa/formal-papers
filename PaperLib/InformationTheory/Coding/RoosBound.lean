module

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.BCHCode.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The Roos Minimum-Distance Bound for Cyclic Codes

Vandermonde and polynomial-space proofs of the Roos minimum-distance bound for cyclic linear
codes over arbitrary fields, together with its classical Hartmann--Tzeng and BCH specializations
and concrete optimality and sharpness witnesses:

1. **Roos bound for words, defining sets, and cyclic codes**:
   `Coding.roos_bound_of_forall_aeval_eq_zero`, `Coding.roos_bound_of_definingSet`,
   `Coding.roos_bound_cyclicCodeOfGenPoly`,
   `Coding.roos_bound_cyclicCodeOfGenPoly_of_aeval_eq_zero`, and `Coding.roos_bound_bchCode`.
2. **Base-case and Hartmann--Tzeng specializations**:
   `Coding.bch_bound_of_roos_bound` (recovering the BCH bound at `s = 0`, `M = {0}`, `b = 1`),
   `Coding.hartmann_tzeng_bound_of_forall_aeval_eq_zero`, and
   `Coding.hartmann_tzeng_bound_of_definingSet`.
3. **Strict-improvement and sharpness witnesses**:
   non-vacuity of primitive `15`-th roots in `GaloisField 2 4`
   (`Coding.exists_isPrimitiveRoot_galoisField_two_four`), exact `[15, 9, 4]_2` binary cyclic
   witness improving BCH `3` to `4` (`Coding.roos_witness_binary_fifteen`), `[10, 5]_{11}`
   ground-field witness improving both BCH and Hartmann--Tzeng `4` to `5` via a gapped index set
   (`Coding.roos_witness_zmod_eleven`), quantifier-order sharpness over `ZMod 7`
   (`Coding.roos_sharpness_per_row_zmod_seven`), and coprimality sharpness over `ZMod 7`
   (`Coding.roos_sharpness_coprime_zmod_seven`).

## Main declarations

* `Coding.roos_bound_of_forall_aeval_eq_zero`, `Coding.roos_bound_of_definingSet`,
  `Coding.roos_bound_cyclicCodeOfGenPoly`,
  `Coding.roos_bound_cyclicCodeOfGenPoly_of_aeval_eq_zero`, `Coding.roos_bound_bchCode`.
* `Coding.bch_bound_of_roos_bound`, `Coding.hartmann_tzeng_bound_of_forall_aeval_eq_zero`,
  `Coding.hartmann_tzeng_bound_of_definingSet`.
* `Coding.exists_isPrimitiveRoot_galoisField_two_four`, `Coding.roos_witness_binary_fifteen`,
  `Coding.roos_witness_zmod_eleven`, `Coding.roos_sharpness_per_row_zmod_seven`,
  `Coding.roos_sharpness_coprime_zmod_seven`.
-/

public section

namespace Coding

open Finset Polynomial TauCeti

section RoosBound

private lemma pow_val_eq_pow_of_zmod_eq {E : Type*} [Field E] {n : ℕ}
    {β : E} (hβ : IsPrimitiveRoot β n) {z : ZMod n} {m : ℕ} (hm : z = (m : ZMod n)) :
    β ^ z.val = β ^ m := by
  subst hm
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [pow_add, pow_mul, hβ.pow_eq_one, one_pow, mul_one]

private lemma pow_roos_val_pow {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) (a b : ℤ) (l₁ l₂ j : ℕ) :
    (β ^ ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n).val) ^ j =
      (β ^ (a : ZMod n).val) ^ j * (β ^ j) ^ l₁ * ((β ^ (b : ZMod n).val) ^ j) ^ l₂ := by
  have hmod : ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) =
      (((a : ZMod n).val + l₁ + l₂ * (b : ZMod n).val : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hz : β ^ ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n).val =
      β ^ (a : ZMod n).val * β ^ l₁ * (β ^ (b : ZMod n).val) ^ l₂ := by
    rw [pow_val_eq_pow_of_zmod_eq hβ hmod, pow_add, pow_add, mul_comm l₂, pow_mul]
  rw [hz, mul_pow, mul_pow]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · rw [← pow_mul, mul_comm _ j, pow_mul]
  · rw [← pow_mul]
    conv_rhs => rw [← pow_mul]
    rw [mul_comm l₂ j]

private lemma pow_val_mul_fin_injective {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {b : ℤ} (hb : Nat.Coprime n b.natAbs) :
    Function.Injective (fun j : Fin n ↦ (β ^ (b : ZMod n).val) ^ (j : ℕ)) := by
  have hcop_int : IsCoprime (n : ℤ) b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hb
  have hunit : IsUnit (b : ZMod n) := (ZMod.isUnit_intCast_iff_isCoprime b n).mpr hcop_int
  intro j₁ j₂ heq
  have hpow : ∀ j : Fin n,
      (β ^ (b : ZMod n).val) ^ (j : ℕ) = β ^ ((b : ZMod n) * (j.val : ZMod n)).val := by
    intro j
    have hm : (b : ZMod n) * (j.val : ZMod n) = (((b : ZMod n).val * j.val : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [pow_val_eq_pow_of_zmod_eq hβ hm, pow_mul]
  dsimp only at heq
  rw [hpow j₁, hpow j₂] at heq
  have hz := hunit.mul_right_injective (ZMod.pow_val_injective hβ heq)
  apply Fin.ext
  have hval := congrArg ZMod.val hz
  rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hval

/-- **Roos word-weight bound**: if `v : Fin n → F` is nonzero, `hβ : IsPrimitiveRoot β n`,
`Nat.Coprime n b.natAbs`, `M ⊆ Finset.range (δ - 1)` has cardinality at least `s + 1`, and
`codewordToPoly v` vanishes at `β ^ ((a + l₁ + l₂ * b : ℤ) : ZMod n).val` for all
`l₁ ≤ δ - s - 2` and `l₂ ∈ M`, then `δ ≤ hammingNorm v`. -/
theorem roos_bound_of_forall_aeval_eq_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ s : ℕ} (a b : ℤ) (hb : Nat.Coprime n b.natAbs)
    {M : Finset ℕ} (hM_sub : M ⊆ Finset.range (δ - 1)) (hM_card : s + 1 ≤ M.card)
    {v : Fin n → F} (hv0 : v ≠ 0)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ ∈ M,
      aeval (β ^ ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n).val) (codewordToPoly v) = 0) :
    δ ≤ hammingNorm v := by
  classical
  have hM_le : M.card ≤ δ - 1 := by simpa using Finset.card_le_card hM_sub
  set k₁ : ℕ := δ - s - 1
  have hk₁_pos : 1 ≤ k₁ := by omega
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hS_card : S.card = hammingNorm v := rfl
  have hS_lt : S.card < δ := hlt
  by_cases hw_le : S.card ≤ k₁
  · obtain ⟨l₂, hl₂⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hbch : k₁ + 1 ≤ hammingNorm v := by
      refine bch_bound_of_forall_aeval_eq_zero hβ (a + (l₂ : ℤ) * b) hv0 fun k hk ↦ ?_
      have hk_le : k ≤ δ - s - 2 := by omega
      have hcast : ((a + (l₂ : ℤ) * b + (k : ℤ) : ℤ) : ZMod n) =
          ((a + (k : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) := by ring_nf
      rw [hcast]
      exact hzeros k hk_le l₂ hl₂
    rw [← hS_card] at hbch
    omega
  · have hk₁_lt : k₁ < S.card := Nat.lt_of_not_ge hw_le
    let R : Finset ℕ := Finset.range (δ - 1) \ M
    have hR_card : R.card ≤ k₁ - 1 := by
      rw [Finset.card_sdiff_of_subset hM_sub, Finset.card_range]
      omega
    let u : S → E := fun j ↦ algebraMap F E (v j) * (β ^ (a : ZMod n).val) ^ (j : ℕ)
    let x : S → E := fun j ↦ β ^ (j : ℕ)
    let y : S → E := fun j ↦ (β ^ (b : ZMod n).val) ^ (j : ℕ)
    have hu_ne : ∀ j : S, u j ≠ 0 := fun j ↦ by
      have hvj : v j ≠ 0 := (Finset.mem_filter.mp j.2).2
      exact mul_ne_zero ((map_ne_zero_iff (algebraMap F E)
        (algebraMap F E).injective).mpr hvj)
        (pow_ne_zero _ (pow_ne_zero _ (hβ.ne_zero (NeZero.ne n))))
    let Ψ : Polynomial.degreeLT E k₁ →ₗ[E] (S → E) :=
      { toFun := fun P j ↦ u j * P.1.eval (x j)
        map_add' := fun P Q ↦ funext fun j ↦ by simp [Polynomial.eval_add, mul_add]
        map_smul' := fun c P ↦ funext fun j ↦ by
          simp only [Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul, Pi.smul_apply,
            RingHom.id_apply]
          ring }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      by_contra hP0
      have hP1_ne : P.1 ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
      have heval0 : ∀ j ∈ S, P.1.eval (β ^ (j : ℕ)) = 0 := fun j hj ↦ by
        have hmul := congrFun hP ⟨j, hj⟩
        exact (mul_eq_zero.mp hmul).resolve_left (hu_ne ⟨j, hj⟩)
      let Z : Finset E := S.image (fun j : Fin n ↦ β ^ (j : ℕ))
      have hZ_card : Z.card = S.card := Finset.card_image_of_injOn fun j₁ _ j₂ _ heq ↦
        Fin.ext (hβ.pow_inj j₁.isLt j₂.isLt heq)
      have hZ_sub : Z.val ⊆ P.1.roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        rcases hz with ⟨j, hj, rfl⟩
        exact (Polynomial.mem_roots hP1_ne).mpr (heval0 j hj)
      have hdeg_le := Polynomial.card_le_degree_of_subset_roots hZ_sub
      have hdeg_lt : P.1.natDegree < k₁ :=
        (Polynomial.natDegree_lt_iff_degree_lt hP1_ne).mpr (Polynomial.mem_degreeLT.mp P.2)
      omega
    let Φ : (S → E) →ₗ[E] (R → E) :=
      { toFun := fun z r ↦ ∑ j : S, z j * (y j) ^ (r : ℕ)
        map_add' := fun z₁ z₂ ↦ funext fun r ↦ by
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    have hcomp_inj : Function.Injective (Φ.comp Ψ) := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply hΨ_inj
      have hrow_all : ∀ r ∈ Finset.range (δ - 1), ∑ j : S, Ψ P j * (y j) ^ r = 0 := by
        intro r hr
        by_cases hrM : r ∈ M
        · have hev : ∀ j : S, P.1.eval (x j) =
              ∑ l₁ : Fin k₁, Polynomial.degreeLTEquiv E k₁ P l₁ * (x j) ^ (l₁ : ℕ) :=
            fun j ↦ Polynomial.eval_eq_sum_degreeLTEquiv P.2 (x j)
          calc ∑ j : S, Ψ P j * (y j) ^ r
              = ∑ j : S, u j *
                  (∑ l₁ : Fin k₁, Polynomial.degreeLTEquiv E k₁ P l₁ * (x j) ^ (l₁ : ℕ)) *
                  (y j) ^ r := by
                refine Finset.sum_congr rfl fun j _ ↦ by
                  change u j * P.1.eval (x j) * (y j) ^ r = _
                  rw [hev j]
            _ = ∑ l₁ : Fin k₁, Polynomial.degreeLTEquiv E k₁ P l₁ *
                  (∑ j : S, u j * (x j) ^ (l₁ : ℕ) * (y j) ^ r) := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by
                refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
                have hl₁_le : (l₁ : ℕ) ≤ δ - s - 2 := by omega
                have hzero := hzeros l₁ hl₁_le r hrM
                rw [aeval_codewordToPoly] at hzero
                have hzero_S : ∑ j ∈ S, algebraMap F E (v j) *
                    (β ^ ((a + ((l₁ : ℕ) : ℤ) + (r : ℤ) * b : ℤ) : ZMod n).val) ^
                      (j : ℕ) = 0 := by
                  rw [← hzero]
                  exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
                    have hvj : v j = 0 := by simpa [S] using hjS
                    simp [hvj]
                have hsum_eq : ∑ j : S, u j * (x j) ^ (l₁ : ℕ) * (y j) ^ r = 0 := by
                  rw [← hzero_S, ← Finset.sum_coe_sort S]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [u, x, y, pow_roos_val_pow hβ a b (l₁ : ℕ) r (j : ℕ)]
                  ring
                rw [hsum_eq, mul_zero]
        · have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨hr, hrM⟩
          exact congrFun hP ⟨r, hrR⟩
      let e : Fin S.card ≃ S := (Finset.equivFin S).symm
      have hy_inj : Function.Injective (fun j : Fin S.card ↦ y (e j)) := by
        intro j₁ j₂ heq
        have hfin := pow_val_mul_fin_injective hβ hb heq
        exact e.injective (Subtype.ext hfin)
      have hvand : ∀ i : Fin S.card,
          ∑ j : Fin S.card, Ψ P (e j) * (y (e j)) ^ (i : ℕ) = 0 := by
        intro i
        have hi : (i : ℕ) ∈ Finset.range (δ - 1) := Finset.mem_range.mpr (by omega)
        rw [← hrow_all i hi]
        exact Fintype.sum_equiv e _ (fun j ↦ Ψ P j * (y j) ^ (i : ℕ)) fun _ ↦ rfl
      have hvec0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy_inj hvand
      ext j
      simpa using congrFun hvec0 (e.symm j)
    have hfin := LinearMap.finrank_le_finrank_of_injective hcomp_inj
    rw [(Polynomial.degreeLTEquiv E k₁).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
    omega

/-- **Roos bound for linear codes via defining sets**: if `C : LinearCode F (Fin n)` is nonzero
(`C ≠ ⊥`), `hβ : IsPrimitiveRoot β n`, `Nat.Coprime n b.natAbs`, `M ⊆ Finset.range (δ - 1)` has
`s + 1 ≤ M.card`, and `((a + l₁ + l₂ * b : ℤ) : ZMod n) ∈ definingSet β C` for all
`l₁ ≤ δ - s - 2` and `l₂ ∈ M`, then `δ ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem roos_bound_of_definingSet {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) {δ s : ℕ} (a b : ℤ)
    (hb : Nat.Coprime n b.natAbs) {M : Finset ℕ} (hM_sub : M ⊆ Finset.range (δ - 1))
    (hM_card : s + 1 ≤ M.card)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ ∈ M,
      ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) ∈ definingSet β C) :
    δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  change δ ≤ (C.toAddSubgroup : Set (Fin n → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hC']
  intro v hv hv0
  rw [Submodule.mem_toAddSubgroup] at hv
  exact roos_bound_of_forall_aeval_eq_zero hβ a b hb hM_sub hM_card hv0 fun l₁ hl₁ l₂ hl₂ ↦
    (mem_definingSet.mp (hzeros l₁ hl₁ l₂ hl₂)) v hv

/-- **Roos bound for cyclic codes via defining sets**: specialization of
`Coding.roos_bound_of_definingSet` to `C = cyclicCodeOfGenPoly n g` when `C ≠ ⊥`. -/
theorem roos_bound_cyclicCodeOfGenPoly {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {g : F[X]} (hC : cyclicCodeOfGenPoly n g ≠ ⊥) {δ s : ℕ} (a b : ℤ)
    (hb : Nat.Coprime n b.natAbs) {M : Finset ℕ} (hM_sub : M ⊆ Finset.range (δ - 1))
    (hM_card : s + 1 ≤ M.card)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ ∈ M,
      ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) ∈
        definingSet β (cyclicCodeOfGenPoly n g)) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist :=
  roos_bound_of_definingSet hβ hC a b hb hM_sub hM_card hzeros

/-- **Roos bound for cyclic codes via generator-polynomial roots**: if
`cyclicCodeOfGenPoly n g ≠ ⊥` and `g` vanishes at `β ^ ((a + l₁ + l₂ * b : ℤ) : ZMod n).val`
for all `l₁ ≤ δ - s - 2` and `l₂ ∈ M`, then
`δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist`. -/
theorem roos_bound_cyclicCodeOfGenPoly_of_aeval_eq_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {g : F[X]} (hC : cyclicCodeOfGenPoly n g ≠ ⊥) {δ s : ℕ} (a b : ℤ)
    (hb : Nat.Coprime n b.natAbs) {M : Finset ℕ} (hM_sub : M ⊆ Finset.range (δ - 1))
    (hM_card : s + 1 ≤ M.card)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ ∈ M,
      aeval (β ^ ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n).val) g = 0) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  refine roos_bound_of_definingSet hβ hC a b hb hM_sub hM_card fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [mem_definingSet]
  intro v hv
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
  rw [hq, map_mul, hzeros l₁ hl₁ l₂ hl₂, zero_mul]

/-- **Roos bound for `TauCeti.bchCode`**: whenever `bchCode F n β δ₀ b₀ ≠ ⊥` and
`bchDefiningSet (Fintype.card F) n δ₀ b₀` contains a Roos pattern `(δ, s, a, b, M)` with
`Nat.Coprime n b.natAbs`, `δ ≤ (bchCode F n β δ₀ b₀ : Set (Fin n → F)).hammingMinDist`. -/
theorem roos_bound_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ₀ : ℕ} {b₀ : ℤ} (hC : bchCode F n β δ₀ b₀ ≠ ⊥)
    {δ s : ℕ} (a b : ℤ) (hb : Nat.Coprime n b.natAbs)
    {M : Finset ℕ} (hM_sub : M ⊆ Finset.range (δ - 1)) (hM_card : s + 1 ≤ M.card)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ ∈ M,
      ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) ∈
        bchDefiningSet (Fintype.card F) n δ₀ b₀) :
    δ ≤ (bchCode F n β δ₀ b₀ : Set (Fin n → F)).hammingMinDist := by
  refine roos_bound_of_definingSet hβ hC a b hb hM_sub hM_card fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [definingSet_bchCode F hβ δ₀ b₀]
  exact hzeros l₁ hl₁ l₂ hl₂

end RoosBound

section Specializations

/-- **BCH bound recovered from the Roos bound**: taking `s = 0`, `M = {0}`, and `b = 1` in
`Coding.roos_bound_of_forall_aeval_eq_zero` recovers the consecutive-root BCH word-weight bound for
all `δ : ℕ`. -/
theorem bch_bound_of_roos_bound {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} (a : ℤ) {v : Fin n → F} (hv0 : v ≠ 0)
    (hzeros : ∀ k < δ - 1, aeval (β ^ ((a + k : ℤ) : ZMod n).val) (codewordToPoly v) = 0) :
    δ ≤ hammingNorm v := by
  by_cases hδ : 2 ≤ δ
  · refine roos_bound_of_forall_aeval_eq_zero hβ (δ := δ) (s := 0) a 1
      (Nat.coprime_one_right n) (M := {0})
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))
      (by simp) hv0 fun l₁ hl₁ l₂ hl₂ ↦ ?_
    rw [Finset.mem_singleton] at hl₂
    subst hl₂
    have h0 := hzeros l₁ (by omega)
    rwa [show ((a + (l₁ : ℤ) + ((0 : ℕ) : ℤ) * 1 : ℤ) : ZMod n) =
      ((a + (l₁ : ℤ) : ℤ) : ZMod n) by push_cast; ring]
  · have hpos : 0 < hammingNorm v :=
      Nat.pos_of_ne_zero fun h ↦ hv0 (hammingNorm_eq_zero.mp h)
    omega

/-- **Hartmann--Tzeng word-weight bound** (coprime-step case `Nat.Coprime n b.natAbs`): taking
`M = Finset.range (s + 1)` in `Coding.roos_bound_of_forall_aeval_eq_zero` proves `δ ≤ hammingNorm v`
whenever `s + 1 ≤ δ - 1` and `codewordToPoly v` vanishes at
`β ^ ((a + l₁ + l₂ * b : ℤ) : ZMod n).val` for all `l₁ ≤ δ - s - 2` and `l₂ ≤ s`. -/
theorem hartmann_tzeng_bound_of_forall_aeval_eq_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ s : ℕ} (hs : s + 1 ≤ δ - 1) (a b : ℤ) (hb : Nat.Coprime n b.natAbs)
    {v : Fin n → F} (hv0 : v ≠ 0)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ : ℕ, l₂ ≤ s →
      aeval (β ^ ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n).val) (codewordToPoly v) = 0) :
    δ ≤ hammingNorm v := by
  refine roos_bound_of_forall_aeval_eq_zero hβ (δ := δ) (s := s) a b hb
    (M := Finset.range (s + 1)) (Finset.range_mono hs) (by simp) hv0 fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [Finset.mem_range] at hl₂
  exact hzeros l₁ hl₁ l₂ (Nat.lt_succ_iff.mp hl₂)

/-- **Hartmann--Tzeng bound for linear codes** (coprime-step case `Nat.Coprime n b.natAbs`). -/
theorem hartmann_tzeng_bound_of_definingSet {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) {δ s : ℕ} (hs : s + 1 ≤ δ - 1) (a b : ℤ)
    (hb : Nat.Coprime n b.natAbs)
    (hzeros : ∀ l₁ : ℕ, l₁ ≤ δ - s - 2 → ∀ l₂ : ℕ, l₂ ≤ s →
      ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod n) ∈ definingSet β C) :
    δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  refine roos_bound_of_definingSet hβ hC (δ := δ) (s := s) a b hb
    (M := Finset.range (s + 1)) (Finset.range_mono hs) (by simp) fun l₁ hl₁ l₂ hl₂ ↦ ?_
  rw [Finset.mem_range] at hl₂
  exact hzeros l₁ hl₁ l₂ (Nat.lt_succ_iff.mp hl₂)

end Specializations

section ConcreteWitnesses

local instance instFactPrimeTwoRoos : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeSevenRoos : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

local instance instFactPrimeElevenRoos : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

/-- Non-vacuity witness for length-`15` binary cyclic codes: `GaloisField 2 4` contains a
primitive `15`-th root of unity. -/
theorem exists_isPrimitiveRoot_galoisField_two_four :
    ∃ β : GaloisField 2 4, IsPrimitiveRoot β 15 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 4)ˣ)
  have hord : orderOf u = 15 := by
    rw [hu, Nat.card_units, GaloisField.card 2 4 (by decide)]
    decide
  refine ⟨(u : GaloisField 2 4), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have hu15 : u ^ 15 = 1 := by rw [← hord, pow_orderOf_eq_one]
    rw [← Units.val_pow_eq_pow_val, hu15, Units.val_one]
  · have hul : u ^ l = 1 := Units.val_eq_one.mp (by simpa using hl)
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hul

private lemma zmod_two_poly_dvd_fifteen :
    ((X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) ∣ (X ^ 15 - 1) := by
  refine ⟨X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1, ?_⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination -(X ^ 14 + 2 * X ^ 13 + 3 * X ^ 12 + 4 * X ^ 11 + 4 * X ^ 10 + 4 * X ^ 9 +
    4 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 4 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + X + 1) *
    h2

private lemma mem_definingSet_binary_fifteen {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 15) (i : ZMod 15) :
    i ∈ definingSet β (cyclicCodeOfGenPoly (R := ZMod 2) 15
      ((X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1))) ↔
      i ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
  rw [mem_definingSet_cyclicCodeOfGenPoly hβ zmod_two_poly_dvd_fifteen]
  change aeval (β ^ i.val) ((X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = 0 ↔ _
  rw [map_mul, mul_eq_zero]
  have h2E : (2 : E) = 0 := by
    calc (2 : E) = algebraMap (ZMod 2) E 2 := (map_ofNat (algebraMap (ZMod 2) E) 2).symm
      _ = algebraMap (ZMod 2) E 0 := by rw [show (2 : ZMod 2) = 0 by decide]
      _ = 0 := map_zero _
  have hne1 : ∀ x : E, x ≠ 1 → (x ^ 2 + x + 1 = 0 ↔ x ^ 3 = 1) := fun x hx1 ↦ by
    have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    constructor
    · intro h
      have h0 : (x - 1) * (x ^ 2 + x + 1) = 0 := by rw [h, mul_zero]
      linear_combination h0
    · intro h
      apply mul_left_cancel₀ hsub
      rw [mul_zero]
      linear_combination h
  have hne1' : ∀ x : E, x ≠ 1 → (x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 ↔ x ^ 5 = 1) :=
    fun x hx1 ↦ by
    have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    constructor
    · intro h
      have h0 : (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 := by rw [h, mul_zero]
      linear_combination h0
    · intro h
      apply mul_left_cancel₀ hsub
      rw [mul_zero]
      linear_combination h
  have hpow3 : (β ^ i.val) ^ 3 = 1 ↔ 5 ∣ i.val := by
    rw [← pow_mul, hβ.pow_eq_one_iff_dvd]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
  have hpow5 : (β ^ i.val) ^ 5 = 1 ↔ 3 ∣ i.val := by
    rw [← pow_mul, hβ.pow_eq_one_iff_dvd]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
  have hpow1 : β ^ i.val = 1 ↔ i.val = 0 := by
    rw [hβ.pow_eq_one_iff_dvd]
    have hi : i.val < 15 := i.val_lt
    exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd hi, fun h ↦ h ▸ dvd_zero 15⟩
  simp only [map_add, map_pow, aeval_X, map_one]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := ZMod.val_injective 15 (by simpa using hi0)
    subst hi_eq
    have h3 : (1 : E) + 1 + 1 = 1 := by linear_combination h2E
    have h5 : (1 : E) + 1 + 1 + 1 + 1 = 1 := by linear_combination 2 * h2E
    simp only [ZMod.val_zero, pow_zero, one_pow]
    rw [h5, h3]
    simp only [one_ne_zero, or_self]
    decide
  · have hx1 : β ^ i.val ≠ 1 := fun h ↦ hi0 (hpow1.mp h)
    rw [hne1 _ hx1, hne1' _ hx1, hpow3, hpow5]
    have hival : i.val < 15 := i.val_lt
    have hi_cast : i = (i.val : ZMod 15) := (ZMod.natCast_zmod_val i).symm
    rw [hi_cast]
    set k := i.val
    interval_cases k
    · exact absurd rfl hi0
    all_goals decide

/-- **Strict improvement over BCH on a binary cyclic `[15, 9, 4]_2` code**: over any extension
`E / ZMod 2` with a primitive `15`-th root of unity `β`, the cyclic code generated by
`g = (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)` has dimension `9`, defining set
`{3, 5, 6, 9, 10, 12}` (containing no `3` consecutive residues modulo `15`, so the BCH bound
reaches at most `3`), and exact minimum Hamming distance `4` proved via the Roos bound. -/
theorem roos_witness_binary_fifteen {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 15) :
    let g : (ZMod 2)[X] := (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
    let C := cyclicCodeOfGenPoly (R := ZMod 2) 15 g
    Module.finrank (ZMod 2) C = 9 ∧
      definingSet β C = ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) ∧
      (¬ ∃ a : ℤ, ∀ k < 3, ((a + k : ℤ) : ZMod 15) ∈ definingSet β C) ∧
      (C : Set (Fin 15 → ZMod 2)).hammingMinDist = 4 := by
  intro g code
  have hdvd : g ∣ X ^ 15 - 1 := zmod_two_poly_dvd_fifteen
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hg_eq : g = X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
    dsimp only [g]
    linear_combination (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
  have hdeg : g.natDegree = 6 := by
    refine le_antisymm (by dsimp only [g]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    rw [hg_eq]
    have hc : (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).coeff 6 = 1 := by
      simp [coeff_one]
    rw [hc]
    decide
  have hdim : Module.finrank (ZMod 2) code = 9 := by
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 2) 15 g from rfl,
      finrank_cyclicCodeOfGenPoly hdvd, hdeg]
  have hC_ne : code ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hdef : definingSet β code = ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
    ext i
    exact mem_definingSet_binary_fifteen hβ i
  have hno_bch : ¬ ∃ a : ℤ, ∀ k < 3, ((a + k : ℤ) : ZMod 15) ∈ definingSet β code := by
    rintro ⟨a, ha⟩
    rw [hdef] at ha
    have ha0 : (a : ZMod 15) + 0 ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
      simpa using ha 0 (by decide)
    have ha1 : (a : ZMod 15) + 1 ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
      simpa using ha 1 (by decide)
    have ha2 : (a : ZMod 15) + 2 ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := by
      simpa using ha 2 (by decide)
    set r : ZMod 15 := (a : ZMod 15)
    rw [← ZMod.natCast_zmod_val r] at ha0 ha1 ha2
    set m := r.val
    have hm : m < 15 := r.val_lt
    interval_cases m <;>
      first
        | exact absurd ha0 (by decide)
        | exact absurd ha1 (by decide)
        | exact absurd ha2 (by decide)
  have hlb : 4 ≤ (code : Set (Fin 15 → ZMod 2)).hammingMinDist := by
    refine roos_bound_of_definingSet hβ hC_ne (δ := 4) (s := 1) 1 4 (by decide)
      (M := {1, 2}) (by decide) (by decide) fun l₁ hl₁ l₂ hl₂ ↦ ?_
    rw [hdef]
    have hl₁' : l₁ < 2 := by omega
    rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
    · interval_cases l₁ <;> decide
    · rw [Finset.mem_singleton] at hl₂'
      subst hl₂'
      interval_cases l₁ <;> decide
  have hub : (code : Set (Fin 15 → ZMod 2)).hammingMinDist ≤ 4 := by
    let w : Fin 15 → ZMod 2 := ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    have hw_mem : w ∈ code := by
      rw [show code = cyclicCodeOfGenPoly (R := ZMod 2) 15 g from rfl, mem_cyclicCodeOfGenPoly]
      refine ⟨X ^ 2 + 1, ?_⟩
      have hw_poly : codewordToPoly w = X ^ 8 + X ^ 5 + X ^ 3 + 1 := by
        simp only [w, codewordToPoly_def, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Polynomial.monomial_zero_left,
          map_zero, add_zero, zero_add]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
        ring
      rw [hw_poly, hg_eq]
      linear_combination -(X ^ 6 + X ^ 4 + X ^ 2) * h2
    have hw0 : w ≠ 0 := by decide
    have hw_norm : hammingNorm w = 4 := by decide
    calc (code : Set (Fin 15 → ZMod 2)).hammingMinDist
        ≤ hammingNorm w := Set.hammingMinDist_le_hammingNorm code.zero_mem hw_mem hw0
      _ = 4 := hw_norm
  exact ⟨hdim, hdef, hno_bch, le_antisymm hub hlb⟩

/-- **Strict improvement over both BCH and Hartmann--Tzeng on a ground-field `[10, 5]_{11}`
code**: over `ZMod 11` with primitive `10`-th root of unity `β = 2`, the code generated by
`g = (X - 1) * (X - 2) * (X - 4) * (X - 5) * (X - 10)` has defining set `{0, 1, 2, 4, 5}`, so
neither consecutive BCH (`≤ 4`) nor contiguous Hartmann--Tzeng (`≤ 4`) reaches `5`, whereas the
Roos bound with `M = {0, 2, 3}`, `a = 0`, `b = 7` gives `5 ≤ hammingMinDist`. -/
theorem roos_witness_zmod_eleven :
    let β : ZMod 11 := 2
    let g : (ZMod 11)[X] := (X - 1) * (X - 2) * (X - 4) * (X - 5) * (X - 10)
    let C := cyclicCodeOfGenPoly (R := ZMod 11) 10 g
    IsPrimitiveRoot β 10 ∧
      Module.finrank (ZMod 11) C = 5 ∧
      definingSet β C = ({0, 1, 2, 4, 5} : Finset (ZMod 10)) ∧
      (¬ ∃ a : ℤ, ∀ k < 4, ((a + k : ℤ) : ZMod 10) ∈ definingSet β C) ∧
      (¬ ∃ (s : ℕ) (a b : ℤ), s + 1 ≤ 4 ∧ Nat.Coprime 10 b.natAbs ∧
        ∀ l₁ ≤ 5 - s - 2, ∀ l₂ ≤ s,
          ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod 10) ∈ definingSet β C) ∧
      5 ≤ (C : Set (Fin 10 → ZMod 11)).hammingMinDist := by
  intro β g code
  have hβ : IsPrimitiveRoot β 10 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : β ^ (l % 10) = 1 := by
      have hid := Nat.div_add_mod l 10
      have h10 : β ^ 10 = 1 := by decide
      rw [← hid, pow_add, pow_mul, h10, one_pow, one_mul] at hl
      exact hl
    set r := l % 10
    have hr : r < 10 := Nat.mod_lt l (by decide)
    have hr0 : r = 0 := by
      interval_cases r <;> first | rfl | exact absurd hmod (by decide)
    exact Nat.dvd_of_mod_eq_zero hr0
  have h11 : (11 : (ZMod 11)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 11, show (11 : ZMod 11) = 0 by decide, map_zero]
  let q : (ZMod 11)[X] := X ^ 5 + 7 * X ^ 3 + 7 * X ^ 2 + 10 * X + 3
  have hdvd : g ∣ X ^ 10 - 1 := by
    refine ⟨q, ?_⟩
    dsimp only [g, q]
    linear_combination (2 * X ^ 9 - 16 * X ^ 8 + 65 * X ^ 7 - 169 * X ^ 6 + 310 * X ^ 5 -
      308 * X ^ 4 + 203 * X ^ 3 - 336 * X ^ 2 + 140 * X + 109) * h11
  have hdeg : g.natDegree = 5 := by
    have hmon1 : (X - 1 : (ZMod 11)[X]).Monic := by simpa using monic_X_sub_C (1 : ZMod 11)
    have hmon2 : (X - 2 : (ZMod 11)[X]).Monic := by
      simpa only [map_ofNat] using monic_X_sub_C (2 : ZMod 11)
    have hmon4 : (X - 4 : (ZMod 11)[X]).Monic := by
      simpa only [map_ofNat] using monic_X_sub_C (4 : ZMod 11)
    have hmon5 : (X - 5 : (ZMod 11)[X]).Monic := by
      simpa only [map_ofNat] using monic_X_sub_C (5 : ZMod 11)
    have hmon10 : (X - 10 : (ZMod 11)[X]).Monic := by
      simpa only [map_ofNat] using monic_X_sub_C (10 : ZMod 11)
    have hd1 : (X - 1 : (ZMod 11)[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ZMod 11)
    have hd2 : (X - 2 : (ZMod 11)[X]).natDegree = 1 := by
      simpa only [map_ofNat] using natDegree_X_sub_C (2 : ZMod 11)
    have hd4 : (X - 4 : (ZMod 11)[X]).natDegree = 1 := by
      simpa only [map_ofNat] using natDegree_X_sub_C (4 : ZMod 11)
    have hd5 : (X - 5 : (ZMod 11)[X]).natDegree = 1 := by
      simpa only [map_ofNat] using natDegree_X_sub_C (5 : ZMod 11)
    have hd10 : (X - 10 : (ZMod 11)[X]).natDegree = 1 := by
      simpa only [map_ofNat] using natDegree_X_sub_C (10 : ZMod 11)
    dsimp only [g]
    rw [((hmon1.mul hmon2).mul hmon4 |>.mul hmon5).natDegree_mul hmon10,
      ((hmon1.mul hmon2).mul hmon4).natDegree_mul hmon5,
      (hmon1.mul hmon2).natDegree_mul hmon4,
      hmon1.natDegree_mul hmon2, hd1, hd2, hd4, hd5, hd10]
  have hdim : Module.finrank (ZMod 11) code = 5 := by
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 11) 10 g from rfl,
      finrank_cyclicCodeOfGenPoly hdvd, hdeg]
  have hC_ne : code ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hdef : definingSet β code = ({0, 1, 2, 4, 5} : Finset (ZMod 10)) := by
    ext i
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 11) 10 g from rfl,
      mem_definingSet_cyclicCodeOfGenPoly hβ hdvd]
    have hi_cast : i = (i.val : ZMod 10) := (ZMod.natCast_zmod_val i).symm
    rw [hi_cast]
    set k := i.val
    have hk : k < 10 := i.val_lt
    dsimp only [g, β]
    simp only [map_mul, map_sub, aeval_X, map_one, map_ofNat]
    interval_cases k <;> decide
  have hno_bch : ¬ ∃ a : ℤ, ∀ k < 4, ((a + k : ℤ) : ZMod 10) ∈ definingSet β code := by
    rintro ⟨a, ha⟩
    rw [hdef] at ha
    have h0 : (a : ZMod 10) + 0 ∈ ({0, 1, 2, 4, 5} : Finset (ZMod 10)) := by
      simpa using ha 0 (by decide)
    have h1 : (a : ZMod 10) + 1 ∈ ({0, 1, 2, 4, 5} : Finset (ZMod 10)) := by
      simpa using ha 1 (by decide)
    have h2 : (a : ZMod 10) + 2 ∈ ({0, 1, 2, 4, 5} : Finset (ZMod 10)) := by
      simpa using ha 2 (by decide)
    have h3 : (a : ZMod 10) + 3 ∈ ({0, 1, 2, 4, 5} : Finset (ZMod 10)) := by
      simpa using ha 3 (by decide)
    set r : ZMod 10 := (a : ZMod 10)
    rw [← ZMod.natCast_zmod_val r] at h0 h1 h2 h3
    set m := r.val
    have hm : m < 10 := r.val_lt
    interval_cases m <;>
      first
        | exact absurd h0 (by decide)
        | exact absurd h1 (by decide)
        | exact absurd h2 (by decide)
        | exact absurd h3 (by decide)
  have hno_ht : ¬ ∃ (s : ℕ) (a b : ℤ), s + 1 ≤ 4 ∧ Nat.Coprime 10 b.natAbs ∧
      ∀ l₁ ≤ 5 - s - 2, ∀ l₂ ≤ s,
        ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod 10) ∈ definingSet β code := by
    have hcheck : ∀ (s : Fin 4) (ma mb : Fin 10), Nat.Coprime 10 mb.1 →
        ¬ (∀ l₁ : Fin (5 - s.1 - 1), ∀ l₂ : Fin (s.1 + 1),
          ((ma.1 : ZMod 10) + (l₁.1 : ZMod 10) + (l₂.1 : ZMod 10) * (mb.1 : ZMod 10)) ∈
            ({0, 1, 2, 4, 5} : Finset (ZMod 10))) := by
      decide
    rintro ⟨s, a, b, hs, hb, hht⟩
    rw [hdef] at hht
    have hcast : ∀ l₁ l₂ : ℕ,
        ((a + (l₁ : ℤ) + (l₂ : ℤ) * b : ℤ) : ZMod 10) =
          (a : ZMod 10) + (l₁ : ZMod 10) + (l₂ : ZMod 10) * (b : ZMod 10) := fun l₁ l₂ ↦ by
      push_cast; rfl
    set ra : ZMod 10 := (a : ZMod 10)
    set rb : ZMod 10 := (b : ZMod 10)
    have hrb_cop : Nat.Coprime 10 rb.val := by
      have h1 : IsCoprime (10 : ℤ) b := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact hb
      have h2 := ZMod.val_coe_unit_coprime ((ZMod.isUnit_intCast_iff_isCoprime b 10).mpr h1).unit
      simpa [rb, Nat.coprime_comm] using h2
    refine hcheck ⟨s, by omega⟩ ⟨ra.val, ra.val_lt⟩ ⟨rb.val, rb.val_lt⟩ hrb_cop fun l₁ l₂ ↦ ?_
    have hl₁ : l₁.1 ≤ 5 - s - 2 := by
      have hlt := l₁.isLt
      dsimp only at hlt
      omega
    have hl₂ : l₂.1 ≤ s := by
      have hlt := l₂.isLt
      dsimp only at hlt
      omega
    simpa only [hcast, ZMod.natCast_zmod_val] using hht l₁.1 hl₁ l₂.1 hl₂
  have hroos : 5 ≤ (code : Set (Fin 10 → ZMod 11)).hammingMinDist := by
    refine roos_bound_of_definingSet hβ hC_ne (δ := 5) (s := 2) 0 7 (by decide)
      (M := {0, 2, 3}) (by decide) (by decide) fun l₁ hl₁ l₂ hl₂ ↦ ?_
    rw [hdef]
    have hl₁' : l₁ < 2 := by omega
    rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
    · interval_cases l₁ <;> decide
    · rcases Finset.mem_insert.mp hl₂' with rfl | hl₂''
      · interval_cases l₁ <;> decide
      · rw [Finset.mem_singleton] at hl₂''
        subst hl₂''
        interval_cases l₁ <;> decide
  exact ⟨hβ, hdim, hdef, hno_bch, hno_ht, hroos⟩

private lemma isPrimitiveRoot_three_zmod_seven : IsPrimitiveRoot (3 : ZMod 7) 6 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (3 : ZMod 7) ^ (l % 6) = 1 := by
    have hid := Nat.div_add_mod l 6
    have h6 : (3 : ZMod 7) ^ 6 = 1 := by decide
    rw [← hid, pow_add, pow_mul, h6, one_pow, one_mul] at hl
    exact hl
  set r := l % 6
  have hr : r < 6 := Nat.mod_lt l (by decide)
  have hr0 : r = 0 := by
    interval_cases r <;> first | rfl | exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hr0

/-- **Quantifier-order sharpness witness over `ZMod 7`**: for `n = 6`, `β = 3`, and
`g = X ^ 4 - 3 * X ^ 2 + 2`, the code `C = cyclicCodeOfGenPoly 6 g` is nonzero of dimension `2`
and defining set `{0, 1, 3, 4}`. At `δ = 5`, `s = 2`, `a = 0`, `b = 1` (`Nat.Coprime 6 1`), for
each `l₁ ≤ 1` there exists a subset `M₁ ⊆ Finset.range 4` of size at least `3` with
`(0 + l₁ + l₂ * 1 : ℤ) ∈ definingSet β C` for all `l₂ ∈ M₁`, yet
`(C : Set (Fin 6 → ZMod 7)).hammingMinDist = 3 < 5`. -/
theorem roos_sharpness_per_row_zmod_seven :
    let β : ZMod 7 := 3
    let g : (ZMod 7)[X] := X ^ 4 - 3 * X ^ 2 + 2
    let C := cyclicCodeOfGenPoly (R := ZMod 7) 6 g
    IsPrimitiveRoot β 6 ∧
      C ≠ ⊥ ∧
      definingSet β C = ({0, 1, 3, 4} : Finset (ZMod 6)) ∧
      Nat.Coprime 6 (1 : ℤ).natAbs ∧
      (∀ l₁ : ℕ, l₁ ≤ 5 - 2 - 2 →
        ∃ M₁ ⊆ Finset.range (5 - 1), 2 + 1 ≤ M₁.card ∧
          ∀ l₂ ∈ M₁, ((0 + (l₁ : ℤ) + (l₂ : ℤ) * 1 : ℤ) : ZMod 6) ∈ definingSet β C) ∧
      (C : Set (Fin 6 → ZMod 7)).hammingMinDist = 3 := by
  intro β g code
  have hβ := isPrimitiveRoot_three_zmod_seven
  have h7 : (7 : (ZMod 7)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 7, show (7 : ZMod 7) = 0 by decide, map_zero]
  have hdvd : g ∣ X ^ 6 - 1 := by
    refine ⟨X ^ 2 + 3, ?_⟩
    dsimp only [g]
    linear_combination (X ^ 2 - 1) * h7
  have hdeg : g.natDegree = 4 := by
    refine le_antisymm (by dsimp only [g]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    have hc : g.coeff 4 = 1 := by
      dsimp only [g]
      rw [show (3 : (ZMod 7)[X]) = Polynomial.C 3 by rw [map_ofNat],
        show (2 : (ZMod 7)[X]) = Polynomial.C 2 by rw [map_ofNat]]
      simp [coeff_C_mul]
    rw [hc]
    decide
  have hdim : Module.finrank (ZMod 7) code = 2 := by
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl,
      finrank_cyclicCodeOfGenPoly hdvd, hdeg]
  have hC_ne : code ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hdef : definingSet β code = ({0, 1, 3, 4} : Finset (ZMod 6)) := by
    ext i
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl,
      mem_definingSet_cyclicCodeOfGenPoly hβ hdvd]
    have hi_cast : i = (i.val : ZMod 6) := (ZMod.natCast_zmod_val i).symm
    rw [hi_cast]
    set k := i.val
    have hk : k < 6 := i.val_lt
    dsimp only [g, β]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    interval_cases k <;> decide
  have hper_row : ∀ l₁ : ℕ, l₁ ≤ 5 - 2 - 2 →
      ∃ M₁ ⊆ Finset.range (5 - 1), 2 + 1 ≤ M₁.card ∧
        ∀ l₂ ∈ M₁, ((0 + (l₁ : ℤ) + (l₂ : ℤ) * 1 : ℤ) : ZMod 6) ∈ definingSet β code := by
    intro l₁ hl₁
    have hl₁' : l₁ < 2 := by omega
    rw [hdef]
    interval_cases l₁
    · refine ⟨{0, 1, 3}, by decide, by decide, fun l₂ hl₂ ↦ ?_⟩
      rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
      · decide
      · rcases Finset.mem_insert.mp hl₂' with rfl | hl₂''
        · decide
        · rw [Finset.mem_singleton] at hl₂''
          subst hl₂''
          decide
    · refine ⟨{0, 2, 3}, by decide, by decide, fun l₂ hl₂ ↦ ?_⟩
      rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
      · decide
      · rcases Finset.mem_insert.mp hl₂' with rfl | hl₂''
        · decide
        · rw [Finset.mem_singleton] at hl₂''
          subst hl₂''
          decide
  have hlb : 3 ≤ (code : Set (Fin 6 → ZMod 7)).hammingMinDist := by
    refine bch_bound_of_definingSet hβ hC_ne 0 fun k hk ↦ ?_
    rw [hdef]
    interval_cases k <;> decide
  have hub : (code : Set (Fin 6 → ZMod 7)).hammingMinDist ≤ 3 := by
    let w : Fin 6 → ZMod 7 := ![2, 0, 4, 0, 1, 0]
    have hw_mem : w ∈ code := by
      rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl, mem_cyclicCodeOfGenPoly]
      refine ⟨1, ?_⟩
      rw [mul_one]
      have hw_poly : codewordToPoly w = 2 + 4 * X ^ 2 + X ^ 4 := by
        simp only [w, codewordToPoly_def, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Polynomial.monomial_zero_left,
          map_zero, add_zero, zero_add]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul,
          show Polynomial.C (2 : ZMod 7) = 2 by rw [map_ofNat],
          show Polynomial.C (4 : ZMod 7) = 4 by rw [map_ofNat]]
        ring
      rw [hw_poly]
      dsimp only [g]
      linear_combination X ^ 2 * h7
    have hw0 : w ≠ 0 := by decide
    have hw_norm : hammingNorm w = 3 := by decide
    calc (code : Set (Fin 6 → ZMod 7)).hammingMinDist
        ≤ hammingNorm w := Set.hammingMinDist_le_hammingNorm code.zero_mem hw_mem hw0
      _ = 3 := hw_norm
  exact ⟨hβ, hC_ne, hdef, by decide, hper_row, le_antisymm hub hlb⟩

/-- **Coprimality sharpness witness over `ZMod 7`**: for `n = 6`, `β = 3`, and `g = X ^ 3 - 1`,
`C = cyclicCodeOfGenPoly 6 g` is nonzero with defining set `{0, 2, 4}`. The fixed-`M` pattern
`δ = 4`, `s = 2`, `a = 0`, `b = 2`, `M = {0, 1, 2}` satisfies every hypothesis of the Roos bound
except `Nat.Coprime 6 2`, while `(C : Set (Fin 6 → ZMod 7)).hammingMinDist = 2 < 4`. -/
theorem roos_sharpness_coprime_zmod_seven :
    let β : ZMod 7 := 3
    let g : (ZMod 7)[X] := X ^ 3 - 1
    let C := cyclicCodeOfGenPoly (R := ZMod 7) 6 g
    C ≠ ⊥ ∧
      ¬ Nat.Coprime 6 (2 : ℤ).natAbs ∧
      ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (4 - 1) ∧
      2 + 1 ≤ ({0, 1, 2} : Finset ℕ).card ∧
      (∀ l₁ : ℕ, l₁ ≤ 4 - 2 - 2 → ∀ l₂ ∈ ({0, 1, 2} : Finset ℕ),
        ((0 + (l₁ : ℤ) + (l₂ : ℤ) * 2 : ℤ) : ZMod 6) ∈ definingSet β C) ∧
      (C : Set (Fin 6 → ZMod 7)).hammingMinDist = 2 := by
  intro β g code
  have hβ := isPrimitiveRoot_three_zmod_seven
  have hdvd : g ∣ X ^ 6 - 1 := by
    refine ⟨X ^ 3 + 1, ?_⟩
    dsimp only [g]
    ring
  have hdeg : g.natDegree = 3 := by
    dsimp only [g]
    simpa only [C_1] using natDegree_X_pow_sub_C (n := 3) (a := (1 : ZMod 7))
  have hdim : Module.finrank (ZMod 7) code = 3 := by
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl,
      finrank_cyclicCodeOfGenPoly hdvd, hdeg]
  have hC_ne : code ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hdef : definingSet β code = ({0, 2, 4} : Finset (ZMod 6)) := by
    ext i
    rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl,
      mem_definingSet_cyclicCodeOfGenPoly hβ hdvd]
    have hi_cast : i = (i.val : ZMod 6) := (ZMod.natCast_zmod_val i).symm
    rw [hi_cast]
    set k := i.val
    have hk : k < 6 := i.val_lt
    dsimp only [g, β]
    simp only [map_sub, map_pow, aeval_X, map_one]
    interval_cases k <;> decide
  have hpat : ∀ l₁ : ℕ, l₁ ≤ 4 - 2 - 2 → ∀ l₂ ∈ ({0, 1, 2} : Finset ℕ),
      ((0 + (l₁ : ℤ) + (l₂ : ℤ) * 2 : ℤ) : ZMod 6) ∈ definingSet β code := by
    intro l₁ hl₁ l₂ hl₂
    have hl₁0 : l₁ = 0 := by omega
    subst hl₁0
    rw [hdef]
    rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
    · decide
    · rcases Finset.mem_insert.mp hl₂' with rfl | hl₂''
      · decide
      · rw [Finset.mem_singleton] at hl₂''
        subst hl₂''
        decide
  have hlb : 2 ≤ (code : Set (Fin 6 → ZMod 7)).hammingMinDist := by
    refine bch_bound_of_definingSet hβ hC_ne 0 fun k hk ↦ ?_
    rw [hdef]
    interval_cases k
    decide
  have hub : (code : Set (Fin 6 → ZMod 7)).hammingMinDist ≤ 2 := by
    let w : Fin 6 → ZMod 7 := ![6, 0, 0, 1, 0, 0]
    have hw_mem : w ∈ code := by
      rw [show code = cyclicCodeOfGenPoly (R := ZMod 7) 6 g from rfl, mem_cyclicCodeOfGenPoly]
      refine ⟨1, ?_⟩
      rw [mul_one]
      have hw_poly : codewordToPoly w = 6 + X ^ 3 := by
        simp only [w, codewordToPoly_def, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Polynomial.monomial_zero_left,
          map_zero, add_zero, zero_add]
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul,
          show Polynomial.C (6 : ZMod 7) = 6 by rw [map_ofNat]]
      rw [hw_poly]
      dsimp only [g]
      have h7 : (7 : (ZMod 7)[X]) = 0 := by
        rw [← map_ofNat Polynomial.C 7, show (7 : ZMod 7) = 0 by decide, map_zero]
      linear_combination h7
    have hw0 : w ≠ 0 := by decide
    have hw_norm : hammingNorm w = 2 := by decide
    calc (code : Set (Fin 6 → ZMod 7)).hammingMinDist
        ≤ hammingNorm w := Set.hammingMinDist_le_hammingNorm code.zero_mem hw_mem hw0
      _ = 2 := hw_norm
  exact ⟨hC_ne, by decide, by decide, by decide, hpat, le_antisymm hub hlb⟩

end ConcreteWitnesses

end Coding
