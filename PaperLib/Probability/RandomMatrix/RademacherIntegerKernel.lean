/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Chebyshev

/-!
# Integer Minimal-Kernel Extraction, Prime-Modulus Pigeonhole, and Small-Support Bounds

This module provides deterministic and probabilistic tools for kernel vectors of integer and
Rademacher matrices under standard Lean axioms:

- `PaperLib.Matrix`: signed cofactor kernel vectors over arbitrary commutative rings, minimal
  row-basis extraction over fields, and primitive full-support integer kernel vector construction
  with `(s - 1)!` coefficient bounds for integer matrices with entries in `{-1, 0, 1}`.
- `PaperLib.NumberTheory`: explicit Chebyshev prime-counting lower bounds in multiplicative
  intervals `(x, c * x]` and general prime-modulus support pigeonhole bounds.
- `PaperLib.ProbabilityTheory`: small-support Rademacher kernel probability bounds over
  `ProbabilityTheory.uniformBoolCubeMeasure`.

## Main definitions

- `PaperLib.Matrix.cofactorKernelVec`: signed $(m \times m)$-minor cofactor vector in the kernel
  of an $m \times (m + 1)$ matrix over a commutative ring.

## Main results

- `PaperLib.Matrix.cofactorKernelVec_def`, `PaperLib.Matrix.mulVec_cofactorKernelVec_eq_zero`,
  `PaperLib.Matrix.abs_cofactorKernelVec_le_factorial`: defining formula, kernel membership, and
  factorial entry bound for `PaperLib.Matrix.cofactorKernelVec`.
- `PaperLib.Matrix.exists_rowBasis_finset`,
  `PaperLib.Matrix.exists_int_fullSupport_ker_of_minimal`: small row-basis extraction over a field
  and primitive full-support integer kernel vector construction.
- `PaperLib.NumberTheory.card_primes_Ioc_mul_ge_chebyshev`,
  `PaperLib.NumberTheory.eventually_card_primes_Ioc_mul_ge`,
  `PaperLib.NumberTheory.exists_prime_mod_support_ge`: Chebyshev prime-counting bounds in
  `(x, c * x]` and prime-modulus support pigeonhole.
- `PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_exists_smallSupport_ker_le`:
  small-support kernel probability bound over `Fin h × Fin N → Bool`.

## References

- P. L. Chebyshev, *Mémoire sur les nombres premiers*, J. Math. Pures Appl. 17 (1852), 366–390.
- J. Kahn, J. Komlós, and E. Szemerédi, *On the probability that a random ±1-matrix is singular*,
  J. Amer. Math. Soc. 8 (1995), no. 1, 223–240.
- M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), no. 2, 600–633.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-! ### Cofactor Kernel Vectors -/

/-- Signed $(m \times m)$-minor cofactor vector associated with an $m \times (m + 1)$ matrix `B`
over a commutative ring `R`. -/
@[expose]
def cofactorKernelVec {R : Type*} [CommRing R] {m : ℕ}
    (B : _root_.Matrix (Fin m) (Fin (m + 1)) R) (j : Fin (m + 1)) : R :=
  (-1 : R) ^ (j : ℕ) * (B.submatrix id j.succAbove).det

/-- Definitional equation for `PaperLib.Matrix.cofactorKernelVec`. -/
theorem cofactorKernelVec_def {R : Type*} [CommRing R] {m : ℕ}
    (B : _root_.Matrix (Fin m) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    cofactorKernelVec B j = (-1 : R) ^ (j : ℕ) * (B.submatrix id j.succAbove).det :=
  rfl

/-- The cofactor vector `cofactorKernelVec B` lies in the right kernel of `B`. -/
theorem mulVec_cofactorKernelVec_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    (B : _root_.Matrix (Fin m) (Fin (m + 1)) R) :
    B *ᵥ cofactorKernelVec B = 0 := by
  ext i
  let r0 : Fin (m + 1) → R := B i
  let A : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) R := _root_.Matrix.of (Fin.cons r0 B)
  have h0 : A 0 = r0 := Fin.cons_zero (α := fun _ ↦ Fin (m + 1) → R) r0 B
  have hs (k : Fin m) : A k.succ = B k := Fin.cons_succ (α := fun _ ↦ Fin (m + 1) → R) r0 B k
  have hsub (j : Fin (m + 1)) :
      A.submatrix Fin.succ j.succAbove = B.submatrix id j.succAbove := by
    ext k l; exact congrFun (hs k) (j.succAbove l)
  have hsum : (∑ j : Fin (m + 1), (-1 : R) ^ (j : ℕ) * A 0 j *
      (A.submatrix Fin.succ j.succAbove).det) = (B *ᵥ cofactorKernelVec B) i := by
    simp only [_root_.Matrix.mulVec, dotProduct, cofactorKernelVec_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub j, congrFun h0 j]; ring
  rw [← hsum, ← _root_.Matrix.det_succ_row_zero A]
  exact _root_.Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (h0.trans (hs i).symm)

/-- Each coordinate of `cofactorKernelVec B` has absolute value at most `m!` whenever every entry
of `B` has absolute value at most `1`. -/
theorem abs_cofactorKernelVec_le_factorial {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (B : _root_.Matrix (Fin m) (Fin (m + 1)) R)
    (hB : ∀ i j, |B i j| ≤ 1) (j : Fin (m + 1)) :
    |cofactorKernelVec B j| ≤ (m.factorial : R) := by
  rw [cofactorKernelVec_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    _root_.Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      |((Equiv.Perm.sign σ : ℤˣ) : R) * ∏ i : Fin m, (B.submatrix id j.succAbove) (σ i) i| ≤
        (1 : R) := fun σ _ ↦ by
    rw [abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤˣ) : R)| = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [*]
    rw [hsign, one_mul, Finset.abs_prod]
    exact (Finset.prod_induction _ (fun x : R ↦ 0 ≤ x ∧ x ≤ 1)
      (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
        ⟨mul_nonneg ha0 hb0, (mul_le_mul_of_nonneg_right ha1 hb0).trans (by simpa using hb1)⟩)
      ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ⟨abs_nonneg _, hB (σ i) (j.succAbove i)⟩).2
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [Fintype.card_perm, Fintype.card_fin])

/-! ### Row-Basis Extraction and Primitive Full-Support Kernel Vectors -/

private lemma exists_linearIndependent_span_eq {K α : Type*} [Field K] [Finite α]
    {n : ℕ} (v : α → (Fin n → K)) :
    ∃ I : Finset α,
      LinearIndependent K (fun x : I ↦ v x.1) ∧
      Submodule.span K (v '' (I : Set α)) = Submodule.span K (Set.range v) := by
  have := Fintype.ofFinite α
  classical
  let cands : Finset (Finset α) := Finset.univ.filter fun J ↦
    Submodule.span K (v '' (J : Set α)) = Submodule.span K (Set.range v)
  obtain ⟨I, hIcands, hImin⟩ := Finset.exists_min_image cands Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hIspan := (Finset.mem_filter.mp hIcands).2
  refine ⟨I, Fintype.linearIndependent_iff.mpr fun c hc x₀ ↦ by_contra fun hcx₀ ↦ ?_, hIspan⟩
  let I' := I.erase x₀.1
  have hsum0 : c x₀ • v x₀.1 + ∑ x ∈ (Finset.univ : Finset I).erase x₀, c x • v x.1 = 0 := by
    rwa [Finset.add_sum_erase Finset.univ (fun x : I ↦ c x • v x.1) (Finset.mem_univ x₀)]
  have hsplit : v x₀.1 = ∑ x ∈ (Finset.univ : Finset I).erase x₀, (-(c x₀)⁻¹ * c x) • v x.1 := by
    rw [show v x₀.1 = (c x₀)⁻¹ • (-(∑ x ∈ Finset.univ.erase x₀, c x • v x.1)) by
      rw [← eq_neg_of_add_eq_zero_left hsum0, smul_smul, inv_mul_cancel₀ hcx₀, one_smul],
      smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← neg_smul, smul_smul, neg_mul]
  have hMem : v x₀.1 ∈ Submodule.span K (v '' (I' : Set α)) := hsplit ▸
    Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩), rfl⟩
  have hI'span : Submodule.span K (v '' (I' : Set α)) = Submodule.span K (Set.range v) := by
    rw [← hIspan]
    refine le_antisymm (Submodule.span_mono (Set.image_mono (Finset.erase_subset _ _))) ?_
    rw [Submodule.span_le]; rintro y ⟨k, hkI, rfl⟩
    by_cases hk : k = x₀.1
    · subst hk; exact hMem
    · exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hk, hkI⟩), rfl⟩
  have hcard_le := hImin I' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'span⟩)
  have hcard_lt : I'.card < I.card := Finset.card_erase_lt_of_mem x₀.2; omega

private lemma exists_linearIndependent_row_basis {K : Type*} [Field K] {h s : ℕ}
    (M : _root_.Matrix (Fin h) (Fin s) K) :
    ∃ I : Finset (Fin h), LinearIndependent K (fun x : I ↦ M x.1) ∧
      ∀ v : Fin s → K, (∀ i ∈ I, ∑ j : Fin s, M i j * v j = 0) → M *ᵥ v = 0 := by
  obtain ⟨I, hli, hspan⟩ := exists_linearIndependent_span_eq M
  refine ⟨I, hli, fun v hv ↦ ?_⟩; ext i
  let φ : (Fin s → K) →ₗ[K] K :=
    { toFun := fun u ↦ ∑ j : Fin s, u j * v j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker : Submodule.span K (M '' (I : Set (Fin h))) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]; rintro y ⟨k, hkI, rfl⟩; exact hv k (Finset.mem_coe.mp hkI)
  exact hker (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- Every `h × s` matrix over a field `K` admits a subset of at most `s` rows whose vanishing on
a vector `v` forces `M *ᵥ v = 0`. -/
theorem exists_rowBasis_finset {K : Type*} [Field K] {h s : ℕ}
    (M : _root_.Matrix (Fin h) (Fin s) K) :
    ∃ I : Finset (Fin h), I.card ≤ s ∧
      ∀ v : Fin s → K, (∀ i ∈ I, ∑ j : Fin s, M i j * v j = 0) → M *ᵥ v = 0 := by
  obtain ⟨I, hli, hspan⟩ := exists_linearIndependent_row_basis M
  exact ⟨I, by simpa [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using
    hli.fintype_card_le_finrank, hspan⟩

private lemma exists_col_submatrix_det_ne_zero_of_row_linearIndependent {K : Type*} [Field K]
    {m : ℕ} (B : _root_.Matrix (Fin m) (Fin (m + 1)) K)
    (hli : LinearIndependent K (fun k : Fin m ↦ B k)) :
    ∃ j₀ : Fin (m + 1), (B.submatrix id j₀.succAbove).det ≠ 0 := by
  classical
  have hW_top : Submodule.span K (Set.range B.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← _root_.Matrix.rank_eq_finrank_span_cols, hli.rank_matrix, Module.finrank_pi])
  obtain ⟨J, hJli, hJspan⟩ := exists_linearIndependent_span_eq B.col
  have hJspan_top : Submodule.span K (Set.range fun x : J ↦ B.col x.1) = ⊤ :=
    (show Set.range (fun x : J ↦ B.col x.1) = B.col '' (J : Set (Fin (m + 1))) by
      ext y; simp) ▸ hJspan.trans hW_top
  have hJcard : J.card = m := by
    have h1 := finrank_span_eq_card hJli
    rw [hJspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp
    (by have := J.card_compl; simp only [Fintype.card_fin] at this; omega : Jᶜ.card = 1)
  have himg : ∀ k : Fin m, j₀.succAbove k ∈ J := fun k ↦ by
    by_contra hk
    have hmem : j₀.succAbove k ∈ Jᶜ := Finset.mem_compl.mpr hk
    rw [hj₀eq, Finset.mem_singleton] at hmem; exact j₀.succAbove_ne k hmem
  have hcols_li : LinearIndependent K (B.submatrix id j₀.succAbove).col :=
    (show (B.submatrix id j₀.succAbove).col =
      (fun x : J ↦ B.col x.1) ∘ (fun k : Fin m ↦ ⟨j₀.succAbove k, himg k⟩) from rfl) ▸
      hJli.comp _ fun _ _ h ↦ j₀.succAbove_right_injective (congrArg Subtype.val h)
  exact ⟨j₀, (_root_.Matrix.isUnit_iff_isUnit_det _).mp
    (_root_.Matrix.linearIndependent_col_iff_isUnit.mp hcols_li) |>.ne_zero⟩

private lemma exists_rowBasis_cofactorKernelVec {K : Type*} [Field K] [CharZero K] {h m : ℕ}
    {M : _root_.Matrix (Fin h) (Fin (m + 1)) ℤ}
    (hmin : ∃ u : Fin (m + 1) → K, u ≠ 0 ∧ M.map (Int.cast : ℤ → K) *ᵥ u = 0)
    (hfull : ∀ v : Fin (m + 1) → K, v ≠ 0 → M.map (Int.cast : ℤ → K) *ᵥ v = 0 →
      ∀ j : Fin (m + 1), v j ≠ 0) :
    ∃ (I : Finset (Fin h)) (hI : I.card = m),
      let B : _root_.Matrix (Fin m) (Fin (m + 1)) ℤ :=
        _root_.Matrix.of fun k j ↦ M (I.orderEmbOfFin hI k) j
      cofactorKernelVec B ≠ 0 ∧ (∀ j : Fin (m + 1), cofactorKernelVec B j ≠ 0) ∧
        M *ᵥ cofactorKernelVec B = 0 := by
  classical
  let MK : _root_.Matrix (Fin h) (Fin (m + 1)) K := M.map (Int.cast : ℤ → K)
  obtain ⟨I, hli, hspan⟩ := exists_linearIndependent_row_basis MK
  obtain ⟨u, hu0, hMu⟩ := hmin
  let A_I : _root_.Matrix I (Fin (m + 1)) K := _root_.Matrix.of fun x j ↦ MK x.1 j
  have hli_AI : LinearIndependent K A_I.row := hli
  have hrank : A_I.rank = I.card := by simpa [Fintype.card_coe] using hli_AI.rank_matrix
  have hI_le : I.card ≤ m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A_I.mulVecLin
    have hker_pos : 0 < Module.finrank K (LinearMap.ker A_I.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨u, by ext x; exact congrFun hMu x.1⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    rw [← _root_.Matrix.rank, hrank, Module.finrank_pi, Fintype.card_fin] at hrn; omega
  have hm_le : m ≤ I.card := by
    by_contra hlt; have hIlt : I.card < m := Nat.lt_of_not_le hlt
    have hrn := LinearMap.finrank_range_add_finrank_ker A_I.mulVecLin
    have hcod : Module.finrank K (LinearMap.range A_I.mulVecLin) ≤ I.card := by
      simpa [Module.finrank_pi, Fintype.card_coe] using
        Submodule.finrank_le (LinearMap.range A_I.mulVecLin)
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    let coord0 : LinearMap.ker A_I.mulVecLin →ₗ[K] K :=
      ⟨⟨fun v ↦ (v : Fin (m + 1) → K) 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hnot_inj : ¬ Function.Injective coord0 := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_self] at hle; omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨v, hv0, hvne⟩ := hnot_inj
    exact hfull _ (fun h ↦ hvne (Subtype.ext h)) (hspan _ fun i hi ↦ congrFun v.2 ⟨i, hi⟩) 0 hv0
  have hI : I.card = m := le_antisymm hI_le hm_le
  let emb := I.orderEmbOfFin hI
  let B : _root_.Matrix (Fin m) (Fin (m + 1)) ℤ := _root_.Matrix.of fun k j ↦ M (emb k) j
  have hB_cast (k : Fin m) (j : Fin (m + 1)) : (B k j : K) = MK (emb k) j := rfl
  have hB_li : LinearIndependent K (fun k : Fin m ↦ (B.map (Int.cast : ℤ → K)) k) :=
    (show (fun k : Fin m ↦ (B.map (Int.cast : ℤ → K)) k) =
      (fun x : I ↦ MK x.1) ∘ (fun k : Fin m ↦ ⟨emb k, I.orderEmbOfFin_mem hI k⟩) from
      funext fun k ↦ funext (hB_cast k)) ▸
      hli.comp _ fun _ _ h ↦ emb.injective (congrArg Subtype.val h)
  obtain ⟨j₀, hj₀⟩ :=
    exists_col_submatrix_det_ne_zero_of_row_linearIndependent (B.map (Int.cast : ℤ → K)) hB_li
  have hdet_ne : (B.submatrix id j₀.succAbove).det ≠ 0 := fun h0 ↦ hj₀ <| by
    change ((Int.castRingHom K).mapMatrix (B.submatrix id j₀.succAbove)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hck_ne : cofactorKernelVec B ≠ 0 := fun h0 ↦ by
    have hj := congrFun h0 j₀; rw [cofactorKernelVec_def] at hj
    exact hdet_ne ((mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ (by norm_num)))
  have hck_ker_field : MK *ᵥ (fun j ↦ (cofactorKernelVec (R := ℤ) B j : K)) = 0 := by
    refine hspan _ fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
    have hk := congrArg (Int.cast : ℤ → K) (congrFun (mulVec_cofactorKernelVec_eq_zero B) k)
    simpa [_root_.Matrix.mulVec, dotProduct, hB_cast] using hk
  have hck_field_ne : (fun j ↦ (cofactorKernelVec (R := ℤ) B j : K)) ≠ 0 := fun h0 ↦
    hck_ne <| funext fun j ↦ (Int.cast_eq_zero (α := K)).mp (congrFun h0 j)
  have hck_ker_int : M *ᵥ cofactorKernelVec B = 0 := by
    ext i
    have hi := congrFun hck_ker_field i
    change ∑ j : Fin (m + 1), (M i j : K) * (cofactorKernelVec (R := ℤ) B j : K) = 0 at hi
    exact Int.cast_injective (α := K) (by
      simpa [_root_.Matrix.mulVec, dotProduct] using hi)
  exact ⟨I, hI, hck_ne, fun j hj ↦ hfull _ hck_field_ne hck_ker_field j
    (by have hj' : cofactorKernelVec B j = 0 := hj; rw [hj', Int.cast_zero]), hck_ker_int⟩

/-- Any integer matrix `M : Matrix (Fin h) (Fin s) ℤ` with `|M i j| ≤ 1` admitting a nonzero
kernel vector over a characteristic-zero field `K` and having every nonzero kernel vector over `K`
fully supported admits a primitive full-support integer kernel vector `w : Fin s → ℤ` with
`|w j| ≤ (s - 1)!` for all `j`. -/
theorem exists_int_fullSupport_ker_of_minimal {K : Type*} [Field K] [CharZero K] {h s : ℕ}
    {M : _root_.Matrix (Fin h) (Fin s) ℤ} (hM : ∀ i j, |M i j| ≤ 1)
    (hmin : ∃ u : Fin s → K, u ≠ 0 ∧ M.map (Int.cast : ℤ → K) *ᵥ u = 0)
    (hfull : ∀ v : Fin s → K, v ≠ 0 → M.map (Int.cast : ℤ → K) *ᵥ v = 0 →
      ∀ j : Fin s, v j ≠ 0) :
    ∃ w : Fin s → ℤ,
      (∀ j : Fin s, w j ≠ 0 ∧ |w j| ≤ ((s - 1).factorial : ℤ)) ∧
      (Finset.univ.gcd (fun j : Fin s ↦ (w j).natAbs) = 1) ∧
      M *ᵥ w = 0 := by
  have hs_ne : s ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu0, _⟩ := hmin
    exact hu0 (Subsingleton.elim u 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne
  obtain ⟨I, hI, _, hck_full, hck_ker⟩ := exists_rowBasis_cofactorKernelVec hmin hfull
  let B : _root_.Matrix (Fin m) (Fin (m + 1)) ℤ :=
    _root_.Matrix.of fun k j ↦ M (I.orderEmbOfFin hI k) j
  let u₀ : Fin (m + 1) → ℤ := cofactorKernelVec B
  have hu₀_full : ∀ j : Fin (m + 1), u₀ j ≠ 0 := hck_full
  let g : ℕ := Finset.univ.gcd (fun j : Fin (m + 1) ↦ (u₀ j).natAbs)
  have hg_ne : g ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ _, Int.natAbs_ne_zero.mpr (hu₀_full 0)⟩
  let w : Fin (m + 1) → ℤ := fun j ↦ u₀ j / (g : ℤ)
  have hw_eq (j : Fin (m + 1)) : (g : ℤ) * w j = u₀ j :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))
  have hB_le (k : Fin m) (j : Fin (m + 1)) : |B k j| ≤ 1 := hM (I.orderEmbOfFin hI k) j
  refine ⟨w, fun j ↦ ⟨fun hwj ↦ hu₀_full j (by rw [← hw_eq j, hwj, mul_zero]), ?_⟩, ?_, ?_⟩
  · have habs_le : |w j| ≤ |u₀ j| := by
      have h1 : |w j| ≤ (g : ℤ) * |w j| := by
        simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ g) (abs_nonneg (w j))
      rwa [← Int.abs_natCast g, ← abs_mul, hw_eq j] at h1
    simpa [Nat.succ_sub_one] using habs_le.trans (abs_cofactorKernelVec_le_factorial B hB_le j)
  · refine Finset.extract_gcd' (fun j ↦ (u₀ j).natAbs) (fun j ↦ (w j).natAbs)
      ⟨0, Finset.mem_univ _, Int.natAbs_ne_zero.mpr (hu₀_full 0)⟩ fun j _ ↦ ?_
    rw [← hw_eq j, Int.natAbs_mul, Int.natAbs_natCast]
  · ext i
    have hmul0 : (g : ℤ) * (M *ᵥ w) i = 0 := by
      simp only [_root_.Matrix.mulVec, dotProduct, Finset.mul_sum]
      calc ∑ j : Fin (m + 1), (g : ℤ) * (M i j * w j)
          = ∑ j : Fin (m + 1), M i j * u₀ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← hw_eq j]; ring
        _ = (M *ᵥ u₀) i := rfl
        _ = 0 := congrFun hck_ker i
    exact (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr hg_ne)

end PaperLib.Matrix

namespace PaperLib.NumberTheory

/-! ### Chebyshev Prime Counting and Prime-Modulus Support Pigeonhole -/

private lemma theta_sub_theta_nat {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
  have hsub : (Finset.Ioc 0 a).filter Nat.Prime ⊆ (Finset.Ioc 0 b).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hab)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  congr 1; ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨⟨_, hpb⟩, hp⟩, hna⟩ ↦
    ⟨⟨lt_of_not_ge fun hpa ↦ hna ⟨⟨hp.pos, hpa⟩, hp⟩, hpb⟩, hp⟩,
    fun ⟨⟨hpa, hpb⟩, hp⟩ ↦ ⟨⟨⟨hp.pos, hpb⟩, hp⟩, fun h ↦ absurd h.1.2 (not_le_of_gt hpa)⟩⟩

/-- Explicit Chebyshev lower bound on the number of primes in `(x, c * x]` for `1 ≤ c`, `1 ≤ x`,
and `2 ≤ c * x`. -/
theorem card_primes_Ioc_mul_ge_chebyshev {c x : ℕ} (hc : 1 ≤ c) (hx : 1 ≤ x) (hcx : 2 ≤ c * x) :
    ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log ((c * x : ℝ) + 2)) /
        Real.log (c * x : ℝ) - 2 * Real.sqrt (c * x : ℝ) ≤
      (((Finset.Ioc x (c * x)).filter Nat.Prime).card : ℝ) := by
  let P_fin : Finset ℕ := (Finset.Ioc x (c * x)).filter Nat.Prime
  have hx_le_cx : x ≤ c * x := Nat.le_mul_of_pos_left x hc
  have hcx_ge1 : (1 : ℝ) ≤ (c * x : ℝ) := by exact_mod_cast (by omega : 1 ≤ c * x)
  have hcx_gt1 : (1 : ℝ) < (c * x : ℝ) := by exact_mod_cast (by omega : 1 < c * x)
  have hlog_pos : 0 < Real.log (c * x : ℝ) := Real.log_pos hcx_gt1
  have htheta_diff :
      Chebyshev.theta (c * x : ℝ) - Chebyshev.theta (x : ℝ) ≤
        (P_fin.card : ℝ) * Real.log (c * x : ℝ) := by
    have hterm : ∀ p ∈ P_fin, Real.log (p : ℝ) ≤ Real.log (c * x : ℝ) := fun p hp ↦ by
      simp only [P_fin, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (by exact_mod_cast hp.1.2)
    have hsum := (Finset.sum_le_sum hterm).trans
      (by simp : ∑ _p ∈ P_fin, Real.log (c * x : ℝ) ≤ (P_fin.card : ℝ) * Real.log (c * x : ℝ))
    have hcx_nat : (c * x : ℝ) = ((c * x : ℕ) : ℝ) := by push_cast; rfl
    rwa [hcx_nat, theta_sub_theta_nat hx_le_cx, ← hcx_nat]
  have hpsi := Chebyshev.psi_ge' (x := (c * x : ℝ)) (by positivity)
  have hsub_th := Chebyshev.psi_sub_theta_le hcx_ge1
  have hth_x := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (x : ℝ) by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hth_x
  have hcomb :
      ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log ((c * x : ℝ) + 2)) -
          2 * Real.sqrt (c * x : ℝ) * Real.log (c * x : ℝ) ≤
        (P_fin.card : ℝ) * Real.log (c * x : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hlog_pos.le
  have hsimp_lhs :
      (((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log ((c * x : ℝ) + 2)) -
          2 * Real.sqrt (c * x : ℝ) * Real.log (c * x : ℝ)) / Real.log (c * x : ℝ) =
        ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log ((c * x : ℝ) + 2)) /
          Real.log (c * x : ℝ) - 2 * Real.sqrt (c * x : ℝ) := by
    field_simp [hlog_pos.ne']
  have hsimp_rhs : (P_fin.card : ℝ) * Real.log (c * x : ℝ) / Real.log (c * x : ℝ) =
      (P_fin.card : ℝ) := by
    field_simp [hlog_pos.ne']
  rw [hsimp_lhs, hsimp_rhs] at hdiv
  exact hdiv

/-- Asymptotic Chebyshev prime-counting lower bound in multiplicative intervals `(x, c * x]`: for
every integer `c ≥ 3` and every real `α < (c - 2) * log 2`, for all sufficiently large `x : ℕ`,
the interval `(x, c * x]` contains at least `α * x / log (c * x)` primes. -/
theorem eventually_card_primes_Ioc_mul_ge {c : ℕ} (hc : 3 ≤ c) {α : ℝ}
    (hα : α < ((c : ℝ) - 2) * Real.log 2) :
    ∀ᶠ x : ℕ in Filter.atTop,
      α * (x : ℝ) / Real.log ((c * x : ℕ) : ℝ) ≤
        (((Finset.Ioc x (c * x)).filter Nat.Prime).card : ℝ) := by
  let δ : ℝ := ((c : ℝ) - 2) * Real.log 2 - α
  have hδ : 0 < δ := sub_pos.mpr hα
  let Cerr : ℝ := 14 * (c : ℝ) ^ (3 / 4 : ℝ)
  let X₀ : ℕ := max 1 (Nat.ceil ((Cerr / δ) ^ 4))
  rw [Filter.eventually_atTop]
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_ceil : Nat.ceil ((Cerr / δ) ^ 4) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hcx : 2 ≤ c * x := by nlinarith
  let y : ℝ := (c : ℝ) * (x : ℝ)
  have hy_ge3 : (3 : ℝ) ≤ y := by
    have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    dsimp [y]; nlinarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  let u : ℝ := y ^ (1 / 4 : ℝ)
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by positivity)
  have hu4 : u ^ 4 = y := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hu2 : u ^ 2 = Real.sqrt y := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]; nlinarith [hu4]
  have hlogy : Real.log y ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
  have hlog_add : Real.log (y + 2) ≤ 1 + 4 * u := by
    have h1 := Real.log_le_log (by positivity) (by linarith : y + 2 ≤ 2 * y)
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hu1_le_u3 : 1 ≤ u ^ 3 := one_le_pow₀ hu_ge1
  have hu_le_u3 : u ≤ u ^ 3 := by nlinarith [hu_ge1]
  have hsqrt_le : 2 * Real.sqrt y * Real.log y ≤ 8 * u ^ 3 := by
    rw [← hu2]
    have hmul := mul_le_mul_of_nonneg_left hlogy (show 0 ≤ 2 * u ^ 2 by positivity)
    linarith
  have herr_u3 : Real.log 2 + Real.log (y + 2) + 2 * Real.sqrt y * Real.log y ≤ 14 * u ^ 3 := by
    linarith
  have hu3_eq : u ^ 3 = (c : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [u, y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hc_pos.le hx_pos.le]
    norm_num
  have hx_rpow_le : Cerr * (x : ℝ) ^ (3 / 4 : ℝ) ≤ δ * (x : ℝ) := by
    have hCerr_nn : 0 ≤ Cerr := by dsimp [Cerr]; positivity
    have hx_pow : (Cerr / δ) ^ 4 ≤ (x : ℝ) := Nat.ceil_le.mp hx_ceil
    have hx_rpow4 : Cerr / δ ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hx_pow (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast (Cerr / δ) 4, ← Real.rpow_mul (by positivity),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmul :
        (Cerr / δ) * (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hx_rpow4 (by positivity)
    rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    have hmul' := mul_le_mul_of_nonneg_left hmul hδ.le
    have hlhs : δ * ((Cerr / δ) * (x : ℝ) ^ (3 / 4 : ℝ)) = Cerr * (x : ℝ) ^ (3 / 4 : ℝ) := by
      field_simp [hδ.ne']
    linarith
  have herr_le_δx :
      Real.log 2 + Real.log (y + 2) + 2 * Real.sqrt y * Real.log y ≤ δ * (x : ℝ) := by
    calc Real.log 2 + Real.log (y + 2) + 2 * Real.sqrt y * Real.log y
        ≤ 14 * u ^ 3 := herr_u3
      _ = Cerr * (x : ℝ) ^ (3 / 4 : ℝ) := by rw [hu3_eq]; dsimp [Cerr]; ring
      _ ≤ δ * (x : ℝ) := hx_rpow_le
  have hmain_num :
      α * (x : ℝ) ≤ ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log (y + 2)) -
        2 * Real.sqrt y * Real.log y := by
    dsimp [δ] at herr_le_δx; linarith
  have hmain_div :
      α * (x : ℝ) / Real.log y ≤
        ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y -
          2 * Real.sqrt y := by
    have hdiv := div_le_div_of_nonneg_right hmain_num hlog_pos.le
    have hrhs :
        (((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log (y + 2)) -
            2 * Real.sqrt y * Real.log y) / Real.log y =
          ((((c : ℝ) - 2) * (x : ℝ) - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y -
            2 * Real.sqrt y := by
      field_simp [hlog_pos.ne']
    linarith
  have hy_cast : ((c * x : ℕ) : ℝ) = y := by push_cast [y]; rfl
  rw [hy_cast]
  exact hmain_div.trans (by simpa [y] using card_primes_Ioc_mul_ge_chebyshev (by omega) hx1 hcx)

private lemma finset_prod_dvd_of_pairwise_coprime {Q : Finset ℕ} {m : ℕ}
    (hcop : (Q : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ p ∈ Q, p ∣ m) : (∏ p ∈ Q, p) ∣ m := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (Nat.coprime_prod_right_iff.mpr fun p hp ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp)
          (fun h ↦ ha (h ▸ hp))).mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
          fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

/-- Prime-modulus support pigeonhole: if `w : ι → ℤ` has nonzero entries bounded by `|w j| ≤ B`
with `B ≤ q ^ (k + 1)`, and `P_fin` is a nonempty finite set of primes strictly exceeding `q`,
then some `p ∈ P_fin` keeps at least `Fintype.card ι - (Fintype.card ι * k) / P_fin.card`
coordinates of `w` nonzero modulo `p`. -/
theorem exists_prime_mod_support_ge {ι : Type*} [Fintype ι] {B q k : ℕ}
    {w : ι → ℤ} (hw : ∀ j : ι, w j ≠ 0 ∧ |w j| ≤ (B : ℤ)) (hB : B ≤ q ^ (k + 1))
    {P_fin : Finset ℕ} (hP : ∀ p ∈ P_fin, p.Prime ∧ q < p) (hPne : P_fin.Nonempty) :
    ∃ p ∈ P_fin,
      Fintype.card ι - (Fintype.card ι * k) / P_fin.card ≤
        (Finset.univ.filter fun j : ι ↦ ((w j : ZMod p) ≠ 0)).card := by
  classical
  by_contra hnone; push Not at hnone
  let zeroCount (p : ℕ) : ℕ := (Finset.univ.filter fun j : ι ↦ (w j : ZMod p) = 0).card
  have hzero_ge : ∀ p ∈ P_fin, (Fintype.card ι * k) / P_fin.card + 1 ≤ zeroCount p :=
    fun p hp ↦ by
      have hlt := hnone p hp; simp only [ne_eq] at hlt
      have hpart := Finset.card_filter_add_card_filter_not (fun j : ι ↦ (w j : ZMod p) = 0)
        (s := Finset.univ)
      rw [Finset.card_univ] at hpart; dsimp [zeroCount]; omega
  let divCount (j : ι) : ℕ := (P_fin.filter fun p ↦ (w j : ZMod p) = 0).card
  have hdiv_le : ∀ j : ι, divCount j ≤ k := fun j ↦ by
    by_contra hlt
    have hk_le : k + 1 ≤ divCount j := Nat.lt_of_not_le hlt
    let Q := P_fin.filter fun p ↦ (w j : ZMod p) = 0
    have hQ_eq : Q.card = divCount j := rfl
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hw_nat : 1 ≤ (w j).natAbs ∧ (w j).natAbs ≤ B :=
      ⟨Int.natAbs_pos.mpr (hw j).1, Int.ofNat_le.mp (by simpa using (hw j).2)⟩
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have hq_eq : q = 0 := by omega
      rw [hq_eq, zero_pow (Nat.succ_ne_zero k)] at hB
      omega
    have hQ_dvd : ∀ p ∈ Q, p ∣ (w j).natAbs := fun p hp ↦
      Int.natCast_dvd.mp (ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp (Finset.mem_filter.mp hp).2)
    have hQ_cop : (Q : Set ℕ).Pairwise Nat.Coprime := fun p₁ hp₁ p₂ hp₂ hne ↦
      ((hP p₁ (Finset.mem_filter.mp hp₁).1).1.coprime_iff_not_dvd).mpr fun hdvd ↦
        hne ((Nat.prime_dvd_prime_iff_eq (hP p₁ (Finset.mem_filter.mp hp₁).1).1
          (hP p₂ (Finset.mem_filter.mp hp₂).1).1).mp hdvd)
    have hprod_le : ∏ p ∈ Q, p ≤ B := (Nat.le_of_dvd hw_nat.1
      (finset_prod_dvd_of_pairwise_coprime hQ_cop hQ_dvd)).trans hw_nat.2
    have hpow_lt : q ^ Q.card < (q + 1) ^ Q.card :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self q) (Finset.card_pos.mpr hQne).ne'
    have hpow_prod : (q + 1) ^ Q.card ≤ ∏ p ∈ Q, p := by
      simpa [Finset.prod_const] using
        Finset.prod_le_prod fun p hp ↦ Nat.succ_le_of_lt (hP p (Finset.mem_filter.mp hp).1).2
    have hpow_k : q ^ (k + 1) ≤ q ^ Q.card := Nat.pow_le_pow_right hq1 (hQ_eq ▸ hk_le)
    omega
  have hsum_eq : ∑ p ∈ P_fin, zeroCount p = ∑ j : ι, divCount j := by
    simp only [zeroCount, divCount, Finset.card_filter]; rw [Finset.sum_comm]
  have hlower : P_fin.card * ((Fintype.card ι * k) / P_fin.card + 1) ≤ ∑ p ∈ P_fin, zeroCount p :=
    (by simp : P_fin.card * ((Fintype.card ι * k) / P_fin.card + 1) =
        ∑ _p ∈ P_fin, ((Fintype.card ι * k) / P_fin.card + 1)).trans_le
      (Finset.sum_le_sum hzero_ge)
  have hupper : ∑ j : ι, divCount j ≤ Fintype.card ι * k :=
    (Finset.sum_le_sum fun j _ ↦ hdiv_le j).trans (by simp)
  have hlt_mul := Nat.lt_mul_div_succ (Fintype.card ι * k) (Finset.card_pos.mpr hPne)
  omega

end PaperLib.NumberTheory

namespace PaperLib.ProbabilityTheory

open MeasureTheory _root_.ProbabilityTheory

/-! ### Small-Support Kernel Probability Bound on the Boolean Cube -/

private lemma ncard_boolCube_rademacher_sum_eq_zero_le {s : ℕ} {v : Fin s → ℝ}
    (hv : ∀ j : Fin s, v j ≠ 0) :
    ({x : Fin s → Bool | (∑ j : Fin s, (if x j then (1 : ℝ) else -1) * v j) = 0}.ncard : ℝ) ≤
      2 ^ s * (Real.sqrt ((s : ℝ) + 1))⁻¹ := by
  have heq_set :
      {x : Fin s → Bool | (∑ j : Fin s, (if x j then (1 : ℝ) else -1) * v j) = 0} =
      {x : Fin s → Bool | (∑ j : Fin s, if x j then 2 * v j else 0) = ∑ j : Fin s, v j} := by
    ext x; simp only [Set.mem_ofPred_eq]
    have hlin : (∑ j : Fin s, (if x j then (1 : ℝ) else -1) * v j) =
        (∑ j : Fin s, if x j then 2 * v j else 0) - ∑ j : Fin s, v j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by cases x j <;> simp; ring
    rw [hlin, sub_eq_zero]
  have hsupp : (Function.support (fun j : Fin s ↦ 2 * v j)).ncard = s := by
    have hsu : Function.support (fun j : Fin s ↦ 2 * v j) = Set.univ := by ext j; simp [hv j]
    simp [hsu]
  have hlo := sqrt_support_add_one_mul_ncard_boolCube_sum_eq_le (fun j : Fin s ↦ 2 * v j)
    (∑ j : Fin s, v j)
  rw [hsupp, Fintype.card_fin] at hlo
  rw [heq_set, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_comm]
  exact hlo

private lemma uniformBoolCubeMeasure_real_colEmb_eq {h N k : ℕ}
    (colEmb : Fin k → Fin N) (hcol : Function.Injective colEmb)
    (P : (Fin h × Fin k → Bool) → Prop) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real
      {ω | P (fun p ↦ ω (p.1, colEmb p.2))} =
      (uniformBoolCubeMeasure (Fin h × Fin k)).real {ω' | P ω'} := by
  classical
  let Rng : Set (Fin N) := Set.range colEmb
  let Comp := {j : Fin N // j ∉ Rng}
  let toPair (ω : Fin h × Fin N → Bool) : (Fin h × Fin k → Bool) × (Fin h × Comp → Bool) :=
    (fun p ↦ ω (p.1, colEmb p.2), fun q ↦ ω (q.1, q.2.1))
  let ofPair (x : (Fin h × Fin k → Bool) × (Fin h × Comp → Bool)) (p : Fin h × Fin N) : Bool :=
    if hp : p.2 ∈ Rng then x.1 (p.1, Classical.choose hp) else x.2 (p.1, ⟨p.2, hp⟩)
  let e : (Fin h × Fin N → Bool) ≃ (Fin h × Fin k → Bool) × (Fin h × Comp → Bool) :=
    ⟨toPair, ofPair,
      fun ω ↦ by
        ext ⟨i, j⟩; dsimp [toPair, ofPair]
        split_ifs with hj
        · rw [Classical.choose_spec hj]
        · rfl,
      fun ⟨ω₁, ω₂⟩ ↦ by
        ext p
        · have hp : colEmb p.2 ∈ Rng := ⟨p.2, rfl⟩
          dsimp [toPair, ofPair]; simp only [hp, ↓reduceDIte]; rw [hcol (Classical.choose_spec hp)]
        · dsimp [toPair, ofPair]; simp [p.2.2]⟩
  let A := Finset.univ.filter fun ω : Fin h × Fin N → Bool ↦ P (fun p ↦ ω (p.1, colEmb p.2))
  let B := Finset.univ.filter fun ω' : Fin h × Fin k → Bool ↦ P ω'
  have hcard_eq : A.card = B.card * Fintype.card (Fin h × Comp → Bool) := by
    have hbij : A.card = (B ×ˢ (Finset.univ : Finset (Fin h × Comp → Bool))).card :=
      Finset.card_bij (fun ω _ ↦ e ω)
        (fun ω hω ↦ by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                       simp [B, Finset.mem_product, e, toPair, hω])
        (fun _ _ _ _ h ↦ e.injective h)
        (fun ⟨ω₁, ω₂⟩ hm ↦ ⟨e.symm (ω₁, ω₂), by
          simp only [Finset.mem_product, Finset.mem_univ, and_true, B, Finset.mem_filter,
            true_and] at hm
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (fun p ↦ (e.symm (ω₁, ω₂)) (p.1, colEmb p.2)) = ω₁ from
            congrArg Prod.fst (e.apply_symm_apply (ω₁, ω₂))]; exact hm, e.apply_symm_apply _⟩)
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcomp_card : Fintype.card Comp = N - k := by
    let T := Finset.univ.image colEmb
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp [Rng, T] :
        Comp ≃ {j : Fin N // j ∉ T}), Fintype.card_subtype_compl (fun j : Fin N ↦ j ∈ T),
      Fintype.card_coe T, Finset.card_image_of_injective _ hcol, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hk_le : k ≤ N := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective colEmb hcol
  have hprod_card : Fintype.card (Fin h × Comp → Bool) = 2 ^ (h * (N - k)) := by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hcomp_card]
  have hA_coe : (A : Set (Fin h × Fin N → Bool)) = {ω | P (fun p ↦ ω (p.1, colEmb p.2))} := by
    ext ω; simp [A]
  have hB_coe : (B : Set (Fin h × Fin k → Bool)) = {ω' | P ω'} := by ext ω'; simp [B]
  rw [← hA_coe, ← hB_coe, uniformBoolCubeMeasure_real_finset, uniformBoolCubeMeasure_real_finset,
    hcard_eq, hprod_card]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show h * N = h * k + h * (N - k) by rw [← Nat.mul_add, Nat.add_sub_of_le hk_le], pow_add]
  field_simp

private lemma uniformBoolCubeMeasure_real_fullSupport_ker_le {h m : ℕ} (hmh : m ≤ h) :
    (uniformBoolCubeMeasure (Fin h × Fin (m + 1))).real
      {ω | ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        (∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
          (_root_.Matrix.of fun i j ↦ if ω (i, j) then (1 : ℝ) else -1) *ᵥ v = 0 →
          ∀ j, v j ≠ 0) ∧
        (_root_.Matrix.of fun i j ↦ if ω (i, j) then (1 : ℝ) else -1) *ᵥ u = 0} ≤
      (h.choose m : ℝ) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m) := by
  classical
  let E : Finset (Fin h × Fin (m + 1) → Bool) := Finset.univ.filter fun ω ↦
    ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
      (∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
        (_root_.Matrix.of fun i j ↦ if ω (i, j) then (1 : ℝ) else -1) *ᵥ v = 0 → ∀ j, v j ≠ 0) ∧
      (_root_.Matrix.of fun i j ↦ if ω (i, j) then (1 : ℝ) else -1) *ᵥ u = 0
  let Psets : Finset (Finset (Fin h)) := (Finset.univ : Finset (Fin h)).powersetCard m
  let B_of (I : Finset (Fin h)) (hI : I.card = m) (y : I × Fin (m + 1) → Bool) :
      _root_.Matrix (Fin m) (Fin (m + 1)) ℤ :=
    _root_.Matrix.of fun k j ↦
      if y (⟨I.orderEmbOfFin hI k, I.orderEmbOfFin_mem hI k⟩, j) then 1 else -1
  let E_of (I : Finset (Fin h)) (hI : I.card = m) : Finset (Fin h × Fin (m + 1) → Bool) :=
    Finset.univ.filter fun ω ↦
      let v := PaperLib.Matrix.cofactorKernelVec (B_of I hI fun p ↦ ω (p.1.1, p.2))
      (∀ j, v j ≠ 0) ∧ (∀ i : Fin h, i ∉ I →
        ∑ j : Fin (m + 1), (if ω (i, j) then (1 : ℝ) else -1) * (v j : ℝ) = 0)
  have hE_sub : E ⊆ Psets.attach.biUnion fun I ↦ E_of I.1 (Finset.mem_powersetCard.mp I.2).2 := by
    intro ω hω; obtain ⟨u, hu0, hfull, hker⟩ := (Finset.mem_filter.mp hω).2
    let M : _root_.Matrix (Fin h) (Fin (m + 1)) ℤ :=
      _root_.Matrix.of fun i j ↦ if ω (i, j) then 1 else -1
    have hM_map : M.map (Int.cast : ℤ → ℝ) =
        _root_.Matrix.of fun i j ↦ if ω (i, j) then (1 : ℝ) else -1 := by
      ext i j; simp only [M, _root_.Matrix.map_apply, _root_.Matrix.of_apply]
      split_ifs <;> norm_num
    obtain ⟨I, hI, _, hck_full, hck_ker⟩ := PaperLib.Matrix.exists_rowBasis_cofactorKernelVec
      (K := ℝ) (M := M) ⟨u, hu0, hM_map ▸ hker⟩ fun v hv0 hMv ↦ hfull v hv0 (hM_map ▸ hMv)
    refine Finset.mem_biUnion.mpr ⟨⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
      Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hB_eq : B_of I hI (fun p ↦ ω (p.1.1, p.2)) =
        _root_.Matrix.of fun k j ↦ M (I.orderEmbOfFin hI k) j := by
      ext k j; simp [B_of, M]
    rw [hB_eq]
    refine ⟨hck_full, fun i _ ↦ ?_⟩
    have hi := congrArg (Int.cast : ℤ → ℝ) (congrFun hck_ker i)
    simpa [M, _root_.Matrix.mulVec, dotProduct, apply_ite (Int.cast : ℤ → ℝ)] using hi
  have hE_I_bound (I : Finset (Fin h)) (hI : I.card = m) : ((E_of I hI).card : ℝ) ≤
      2 ^ (h * (m + 1)) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m) := by
    let restrictIn (ω : Fin h × Fin (m + 1) → Bool) (p : I × Fin (m + 1)) : Bool := ω (p.1.1, p.2)
    have hfib_le (y : I × Fin (m + 1) → Bool) :
        (((E_of I hI).filter fun ω ↦ restrictIn ω = y).card : ℝ) ≤
          (2 ^ (m + 1) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹) ^ (h - m) := by
      let Fy := (E_of I hI).filter fun ω ↦ restrictIn ω = y
      let v := PaperLib.Matrix.cofactorKernelVec (B_of I hI y)
      by_cases hv : ∀ j, v j ≠ 0
      · let RowKer : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun x ↦
          (∑ j : Fin (m + 1), (if x j then (1 : ℝ) else -1) * (v j : ℝ)) = 0
        let outSet := Fintype.piFinset fun _ : {i : Fin h // i ∉ I} ↦ RowKer
        let toOut (ω : Fin h × Fin (m + 1) → Bool) (i : {i : Fin h // i ∉ I})
            (j : Fin (m + 1)) : Bool := ω (i.1, j)
        have hmaps : ∀ ω ∈ Fy, toOut ω ∈ outSet := fun ω hω ↦ by
          obtain ⟨hE, hy⟩ := Finset.mem_filter.mp hω
          rw [Fintype.mem_piFinset]; intro i
          simp only [RowKer, Finset.mem_filter, Finset.mem_univ, true_and, toOut]
          have hveq : PaperLib.Matrix.cofactorKernelVec (B_of I hI (restrictIn ω)) = v := by
            rw [hy]
          rw [← hveq]; exact (Finset.mem_filter.mp hE).2.2 i.1 i.2
        have hinj : Set.InjOn toOut (Fy : Set (Fin h × Fin (m + 1) → Bool)) := by
          intro ω₁ hω₁ ω₂ hω₂ h12; ext ⟨i, j⟩
          by_cases hi : i ∈ I
          · exact congrFun ((Finset.mem_filter.mp hω₁).2.trans
              (Finset.mem_filter.mp hω₂).2.symm) (⟨i, hi⟩, j)
          · exact congrFun (congrFun h12 ⟨i, hi⟩) j
        have hout_card : outSet.card = RowKer.card ^ (h - m) := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hI]
        have hrow_le : (RowKer.card : ℝ) ≤
            2 ^ (m + 1) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ := by
          have hcoe : (RowKer : Set (Fin (m + 1) → Bool)) =
              {x | (∑ j : Fin (m + 1), (if x j then (1 : ℝ) else -1) * (v j : ℝ)) = 0} := by
            ext x; simp [RowKer]
          rw [← Set.ncard_coe_finset, hcoe]
          exact ncard_boolCube_rademacher_sum_eq_zero_le fun j ↦ Int.cast_ne_zero.mpr (hv j)
        calc (Fy.card : ℝ) ≤ (RowKer.card : ℝ) ^ (h - m) :=
              by exact_mod_cast (Finset.card_le_card_of_injOn toOut hmaps hinj).trans_eq hout_card
          _ ≤ (2 ^ (m + 1) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹) ^ (h - m) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hrow_le (h - m)
      · have hemp : (E_of I hI).filter (fun ω ↦ restrictIn ω = y) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
            obtain ⟨hE, hy⟩ := Finset.mem_filter.mp hω
            have h1 : ∀ j, PaperLib.Matrix.cofactorKernelVec (B_of I hI (restrictIn ω)) j ≠ 0 :=
              (Finset.mem_filter.mp hE).2.1
            rw [hy] at h1; exact hv h1
        rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hcard_sum : ((E_of I hI).card : ℝ) ≤ (2 ^ (m * (m + 1)) : ℝ) *
        (2 ^ (m + 1) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹) ^ (h - m) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := restrictIn) fun _ _ ↦ Finset.mem_univ _,
        Nat.cast_sum]
      exact (Finset.sum_le_sum fun y _ ↦ hfib_le y).trans_eq (by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_coe, Fintype.card_fin, hI])
    refine hcard_sum.trans_eq ?_
    rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add,
      show m * (m + 1) + (m + 1) * (h - m) = h * (m + 1) by
        calc m * (m + 1) + (m + 1) * (h - m) = (m + (h - m)) * (m + 1) := by ring
          _ = h * (m + 1) := by rw [Nat.add_sub_of_le hmh]]
  have hE_card : (E.card : ℝ) ≤ (h.choose m : ℝ) * (2 ^ (h * (m + 1)) *
      (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m)) :=
    (by exact_mod_cast (Finset.card_le_card hE_sub).trans Finset.card_biUnion_le :
      (E.card : ℝ) ≤ ∑ I ∈ Psets.attach,
        ((E_of I.1 (Finset.mem_powersetCard.mp I.2).2).card : ℝ)).trans <|
      (Finset.sum_le_sum fun I _ ↦ hE_I_bound I.1 (Finset.mem_powersetCard.mp I.2).2).trans_eq
        (by simp [Psets])
  rw [show {ω : Fin h × Fin (m + 1) → Bool | _} = (E : Set _) by ext ω; simp [E],
    uniformBoolCubeMeasure_real_finset]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [div_le_iff₀ (by positivity)]
  linarith [hE_card]

private lemma not_fullSupport_ker_of_rows_lt {h m : ℕ} (hhm : h < m)
    (M : _root_.Matrix (Fin h) (Fin (m + 1)) ℝ)
    (hfull : ∀ v : Fin (m + 1) → ℝ, v ≠ 0 → M *ᵥ v = 0 → ∀ j, v j ≠ 0) : False := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hcod : Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤ h := by
    simpa [Module.finrank_pi, Fintype.card_fin] using
      Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  let coord0 : LinearMap.ker M.mulVecLin →ₗ[ℝ] ℝ :=
    ⟨⟨fun v ↦ (v : Fin (m + 1) → ℝ) 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hnot_inj : ¬ Function.Injective coord0 := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hle; omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv0, hvne⟩ := hnot_inj
  exact hfull v.1 (fun h0 ↦ hvne (Subtype.ext h0)) v.2 0 hv0

/-- **Small-support Rademacher kernel regime**: under `uniformBoolCubeMeasure (Fin h × Fin N)`,
the probability that there exists an `s`-element column subset `S` whose induced `h × s` $\pm 1$
submatrix has a nonzero kernel vector and has every nonzero kernel vector fully supported on `S` is
at most `(N.choose s) * (h.choose (s - 1)) * (√(s + 1))⁻¹ ^ (h - (s - 1))`. -/
theorem uniformBoolCubeMeasure_real_exists_smallSupport_ker_le (h N s : ℕ) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real
      {ω | ∃ (S : Finset (Fin N)) (hS : S.card = s),
        ∃ u : Fin s → ℝ, u ≠ 0 ∧
          (∀ v : Fin s → ℝ, v ≠ 0 →
            (_root_.Matrix.of fun i j ↦ if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ
              v = 0 →
            ∀ j, v j ≠ 0) ∧
          (_root_.Matrix.of fun i j ↦ if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ
            u = 0} ≤
      (N.choose s : ℝ) * (h.choose (s - 1) : ℝ) *
        (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hemp :
        {ω : Fin h × Fin N → Bool | ∃ (S : Finset (Fin N)) (hS : S.card = 0),
          ∃ u : Fin 0 → ℝ, u ≠ 0 ∧
            (∀ v : Fin 0 → ℝ, v ≠ 0 →
              (_root_.Matrix.of fun i j ↦
                if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ v = 0 →
              ∀ j, v j ≠ 0) ∧
            (_root_.Matrix.of fun i j ↦
              if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ u = 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro _ _ u hu _; exact absurd (Subsingleton.elim u 0) hu
    rw [hemp, measureReal_empty]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  by_cases hm_le_h : m ≤ h
  · let Ssets : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard (m + 1)
    let Good : (Fin h × Fin (m + 1) → Bool) → Prop := fun ω' ↦
      ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
        (∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
          (_root_.Matrix.of fun i j ↦ if ω' (i, j) then (1 : ℝ) else -1) *ᵥ v = 0 →
          ∀ j, v j ≠ 0) ∧
        (_root_.Matrix.of fun i j ↦ if ω' (i, j) then (1 : ℝ) else -1) *ᵥ u = 0
    let Ev (S : Finset (Fin N)) (hS : S.card = m + 1) : Finset (Fin h × Fin N → Bool) :=
      Finset.univ.filter fun ω ↦ Good (fun p ↦ ω (p.1, S.orderEmbOfFin hS p.2))
    let E : Finset (Fin h × Fin N → Bool) := Finset.univ.filter fun ω ↦
      ∃ (S : Finset (Fin N)) (hS : S.card = m + 1), Good (fun p ↦ ω (p.1, S.orderEmbOfFin hS p.2))
    have hsub : E ⊆ Ssets.attach.biUnion fun S ↦ Ev S.1 (Finset.mem_powersetCard.mp S.2).2 := by
      intro ω hω; obtain ⟨S, hS, hrest⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩,
        Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩⟩
    have hEv_bound (S : Ssets) :
        ((Ev S.1 (Finset.mem_powersetCard.mp S.2).2).card : ℝ) ≤
          2 ^ (h * N) * ((h.choose m : ℝ) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m)) := by
      have hS : S.1.card = m + 1 := (Finset.mem_powersetCard.mp S.2).2
      have hcoe : ((Ev S.1 hS : Finset _) : Set (Fin h × Fin N → Bool)) =
          {ω | Good (fun p ↦ ω (p.1, S.1.orderEmbOfFin hS p.2))} := by ext ω; simp [Ev]
      have hle := (uniformBoolCubeMeasure_real_colEmb_eq (S.1.orderEmbOfFin hS)
        (S.1.orderEmbOfFin hS).injective Good) ▸
        uniformBoolCubeMeasure_real_fullSupport_ker_le hm_le_h
      rw [← hcoe, uniformBoolCubeMeasure_real_finset] at hle
      simp only [Fintype.card_prod, Fintype.card_fin] at hle
      rwa [div_le_iff₀ (by positivity), mul_comm] at hle
    have hE_le : (uniformBoolCubeMeasure (Fin h × Fin N)).real (E : Set _) ≤
        (N.choose (m + 1) : ℝ) *
          ((h.choose m : ℝ) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m)) := by
      have hcard : (E.card : ℝ) ≤ (N.choose (m + 1) : ℝ) * (2 ^ (h * N) *
          ((h.choose m : ℝ) * (Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))⁻¹ ^ (h - m))) :=
        (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le :
          (E.card : ℝ) ≤ ∑ S ∈ Ssets.attach,
            ((Ev S.1 (Finset.mem_powersetCard.mp S.2).2).card : ℝ)).trans <|
          (Finset.sum_le_sum fun S _ ↦ hEv_bound S).trans_eq (by simp [Ssets])
      rw [uniformBoolCubeMeasure_real_finset]; simp only [Fintype.card_prod, Fintype.card_fin]
      rw [div_le_iff₀ (by positivity)]; linarith [hcard]
    have hE_eq :
        {ω : Fin h × Fin N → Bool | ∃ (S : Finset (Fin N)) (hS : S.card = m + 1),
          ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
            (∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
              (_root_.Matrix.of fun i j ↦
                if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ v = 0 →
              ∀ j, v j ≠ 0) ∧
            (_root_.Matrix.of fun i j ↦
              if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ u = 0} = (E : Set _) := by
      ext ω; simp [E, Good]
    rw [hE_eq]
    exact hE_le.trans_eq (by simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring)
  · have hhm : h < m := Nat.lt_of_not_le hm_le_h
    have hemp :
        {ω : Fin h × Fin N → Bool | ∃ (S : Finset (Fin N)) (hS : S.card = m + 1),
          ∃ u : Fin (m + 1) → ℝ, u ≠ 0 ∧
            (∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
              (_root_.Matrix.of fun i j ↦
                if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ v = 0 →
              ∀ j, v j ≠ 0) ∧
            (_root_.Matrix.of fun i j ↦
              if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ u = 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, hS, _, _, hfull, _⟩
      exact not_fullSupport_ker_of_rows_lt hhm _ hfull
    rw [hemp, measureReal_empty]; positivity

end PaperLib.ProbabilityTheory
