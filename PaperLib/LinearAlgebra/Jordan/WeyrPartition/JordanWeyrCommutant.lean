/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.End.RangePow

/-!
# Weyr Characteristics, Conjugate Jordan Partitions, and Commutant Dimensions

This module develops the Weyr characteristic of a finite-dimensional linear endomorphism,
its Ferrers-conjugate duality with the nilpotent Jordan block partition, cyclic Jordan chain
decompositions, complete similarity invariants, Frobenius's commutant dimension formula via the
sum of squares of Weyr characteristics, the Fitting and primary commutant decompositions for
split endomorphisms, and concrete four-dimensional rational witnesses.

All results are proved from standard Lean axioms without additional assumptions.

## Main definitions

* `weyrCharacteristic`: the `k`-th Weyr characteristic
  `dim ker(N ^ k) - dim ker(N ^ (k - 1))`.
* `jordanBlockSizes`: the nilpotent Jordan block-size partition of `finrank K V`.
* `weyrPartition`: the Ferrers conjugate partition of `jordanBlockSizes`.
* `jordanCyclicSubmodule`: the cyclic Jordan block subspace spanned by a single Jordan chain.
* `jordanChainBasisCommutantEquiv`: linear equivalence between `Z(N)` and `∀ i, ker(N ^ c.len i)`.
* `splitCommutantEquivPi`: primary linear equivalence decomposing `Z(f)` over the eigenvalues of
  a split endomorphism `f`.
* `nilpotentTwoTwoRat`, `nilpotentThreeOneRat`: concrete four-dimensional rational nilpotent
  operators of Jordan types `(2, 2)` and `(3, 1)`.

## Main results

* `sum_weyrCharacteristic_Icc`, `sum_weyrCharacteristic_eq_finrank`,
  `weyrCharacteristic_antitoneOn`: telescoping kernel dimension sums and monotonicity of Weyr
  characteristics.
* `count_jordanBlockSizes_succ`, `count_jordanBlockSizes_int`,
  `weyrCharacteristic_succ_eq_card_filter`, `sum_sq_weyrPartition_eq_sum_sq_weyrCharacteristic`:
  Jordan block multiplicity formulas and Ferrers–Weyr partition duality.
* `isInternal_jordanCyclicSubmodule`, `nilpotent_exists_jordanCyclicDecomposition`: internal
  direct sum decomposition into invariant cyclic Jordan block subspaces.
* `nilpotent_similar_iff_weyrEq`, `nilpotent_similar_iff_jordanBlockSizes_parts_eq`: complete
  similarity invariants for nilpotent endomorphisms.
* `nilpotent_commutant_finrank_eq_sumSqWeyr`,
  `nilpotent_commutant_finrank_eq_finrank_iff_single_block`: Frobenius's commutant dimension
  formula and minimal-centralizer characterization.
* `fitting_isCompl_ker_range`, `split_commutant_finrank_eq_sum_sumSqWeyr`: Fitting decomposition
  and primary commutant dimension formula for split endomorphisms.

## References

* K. C. O'Meara, J. Clark, and C. I. Vinsonhaler, *Advanced Topics in Linear Algebra: Weaving
  Matrix Problems through the Weyr Form*, Oxford University Press (2011).
* H. Shapiro, *The Weyr Characteristic*, American Mathematical Monthly 106 (1999),
  doi:10.1080/00029890.1999.12005141.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  doi:10.1017/cbo9781139020411.
* S. Roman, *Advanced Linear Algebra*, Graduate Texts in Mathematics, Springer (2007),
  doi:10.1007/978-0-387-72831-5.
* N. Karcanias and G. I. Kalogeropoulos, *On the Segré, Weyr characteristics of right (left)
  regular matrix pencils*, Internat. J. Control 44 (1986), doi:10.1080/00207178608933647.

## Tags

Weyr characteristic, Jordan normal form, Ferrers conjugate, commutant dimension, Fitting splitting
-/

public section

namespace PaperLib.LinearAlgebra.Jordan.WeyrPartition.JordanWeyrCommutant

universe u v w

/-! ### 1. Weyr characteristic -/

section WeyrCharacteristic

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private lemma ker_pow_le_succ (N : Module.End K V) (k : ℕ) :
    LinearMap.ker (N ^ k) ≤ LinearMap.ker (N ^ (k + 1)) := by
  rw [pow_succ']
  exact LinearMap.ker_le_ker_comp (N ^ k) N

private lemma finrank_ker_pow_le_succ [FiniteDimensional K V] (N : Module.End K V) (k : ℕ) :
    Module.finrank K (LinearMap.ker (N ^ k)) ≤
      Module.finrank K (LinearMap.ker (N ^ (k + 1))) :=
  Submodule.finrank_mono (ker_pow_le_succ N k)

/-- The `k`-th Weyr characteristic `w_k(N) = dim ker(N ^ k) - dim ker(N ^ (k - 1))` of a
linear endomorphism `N : Module.End K V`. -/
@[expose] noncomputable def weyrCharacteristic (N : Module.End K V) (k : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (N ^ k)) - Module.finrank K (LinearMap.ker (N ^ (k - 1)))

/-- Definitional expansion of `weyrCharacteristic`. -/
theorem weyrCharacteristic_def (N : Module.End K V) (k : ℕ) :
    weyrCharacteristic N k =
      Module.finrank K (LinearMap.ker (N ^ k)) -
        Module.finrank K (LinearMap.ker (N ^ (k - 1))) := rfl

/-- The zeroth Weyr characteristic vanishes identically. -/
@[simp]
theorem weyrCharacteristic_zero (N : Module.End K V) : weyrCharacteristic N 0 = 0 := by
  rw [weyrCharacteristic_def, Nat.zero_sub, Nat.sub_self]

/-- The `(k + 1)`-st Weyr characteristic is the kernel dimension increment from `N ^ k` to
`N ^ (k + 1)`. -/
theorem weyrCharacteristic_succ (N : Module.End K V) (k : ℕ) :
    weyrCharacteristic N (k + 1) =
      Module.finrank K (LinearMap.ker (N ^ (k + 1))) -
        Module.finrank K (LinearMap.ker (N ^ k)) := rfl

/-- The first Weyr characteristic is the nullity `dim ker N`. -/
@[simp]
theorem weyrCharacteristic_one (N : Module.End K V) :
    weyrCharacteristic N 1 = Module.finrank K (LinearMap.ker N) := by
  rw [weyrCharacteristic_def, Nat.sub_self, pow_one, pow_zero, Module.End.one_eq_id,
    LinearMap.ker_id, finrank_bot, Nat.sub_zero]

/-- For the zero endomorphism, `weyrCharacteristic 0 1 = finrank K V` and all other Weyr
characteristics vanish. -/
@[simp]
theorem weyrCharacteristic_zero_end (k : ℕ) :
    weyrCharacteristic (0 : Module.End K V) k =
      if k = 1 then Module.finrank K V else 0 := by
  rcases k with _ | _ | k
  · simp
  · rw [weyrCharacteristic_one, LinearMap.ker_zero, finrank_top]
    rfl
  · rw [weyrCharacteristic_succ, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
      Nat.sub_self]
    rfl

/-- All Weyr characteristics beyond `finrank K V` vanish. -/
@[simp]
theorem weyrCharacteristic_eq_zero_of_finrank_lt [FiniteDimensional K V]
    (N : Module.End K V) {k : ℕ} (hk : Module.finrank K V < k) :
    weyrCharacteristic N k = 0 := by
  rw [weyrCharacteristic_def,
    Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega : Module.finrank K V ≤ k),
    Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega : Module.finrank K V ≤ k - 1),
    Nat.sub_self]

/-- Conjugating an endomorphism by a linear equivalence preserves all Weyr characteristics. -/
@[simp]
theorem weyrCharacteristic_conj {W : Type w} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (N : Module.End K V) (k : ℕ) :
    weyrCharacteristic (e.conj N) k = weyrCharacteristic N k := by
  rw [weyrCharacteristic_def, weyrCharacteristic_def,
    ← LinearEquiv.conj_pow, ← LinearEquiv.conj_pow,
    LinearEquiv.finrank_ker_conj, LinearEquiv.finrank_ker_conj]

/-- Telescoping sum of the first `m` Weyr characteristics equals `dim ker(N ^ m)`. -/
theorem sum_weyrCharacteristic_Icc [FiniteDimensional K V] (N : Module.End K V) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, weyrCharacteristic N k =
      Module.finrank K (LinearMap.ker (N ^ m)) := by
  induction m with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, weyrCharacteristic_succ]
    have hle := finrank_ker_pow_le_succ N m
    omega

/-- For a nilpotent endomorphism, the Weyr characteristics sum to `finrank K V`. -/
theorem sum_weyrCharacteristic_eq_finrank [FiniteDimensional K V]
    (N : Module.End K V) (hN : IsNilpotent N) :
    ∑ k ∈ Finset.Icc 1 (Module.finrank K V), weyrCharacteristic N k =
      Module.finrank K V := by
  rw [sum_weyrCharacteristic_Icc]
  obtain ⟨m, hm⟩ := hN
  have hker : LinearMap.ker (N ^ Module.finrank K V) = ⊤ := by
    rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_add_left (Module.finrank K V) m),
      pow_add, hm, zero_mul, LinearMap.ker_zero]
  rw [hker, finrank_top]

/-- The Weyr characteristic sequence is nonincreasing from index `1` onward:
`w_{k+2}(N) ≤ w_{k+1}(N)` for all `k`. -/
theorem weyrCharacteristic_succ_succ_le [FiniteDimensional K V]
    (N : Module.End K V) (k : ℕ) :
    weyrCharacteristic N (k + 2) ≤ weyrCharacteristic N (k + 1) := by
  rw [weyrCharacteristic_succ, weyrCharacteristic_succ]
  let K0 := LinearMap.ker (N ^ k)
  let K1 := LinearMap.ker (N ^ (k + 1))
  let K2 := LinearMap.ker (N ^ (k + 2))
  let K0' : Submodule K K1 := K0.comap K1.subtype
  have hmaps : ∀ x ∈ K2, N x ∈ K1 := fun x hx ↦ by
    rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp] at hx
    exact LinearMap.mem_ker.mpr hx
  let φ : K2 →ₗ[K] K1 := N.restrict hmaps
  let ψ : K2 →ₗ[K] (K1 ⧸ K0') := K0'.mkQ ∘ₗ φ
  have hker_eq : LinearMap.ker ψ = K1.comap K2.subtype := by
    ext ⟨x, hx⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.restrict_apply, φ, K0', K1, K0]
    rw [pow_succ, mul_apply_eq_comp]
  have hfin_ker : Module.finrank K (LinearMap.ker ψ) = Module.finrank K K1 := by
    rw [hker_eq]
    exact (Submodule.comapSubtypeEquivOfLe (ker_pow_le_succ N (k + 1))).finrank_eq
  have hfin_K0' : Module.finrank K K0' = Module.finrank K K0 :=
    (Submodule.comapSubtypeEquivOfLe (ker_pow_le_succ N k)).finrank_eq
  have h1 := ψ.finrank_range_add_finrank_ker
  have h2 : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (K1 ⧸ K0') :=
    Submodule.finrank_le _
  have h3 := K0'.finrank_quotient_add_finrank
  have hle01 : Module.finrank K (LinearMap.ker (N ^ k)) ≤
      Module.finrank K (LinearMap.ker (N ^ (k + 1))) := finrank_ker_pow_le_succ N k
  have hle12 : Module.finrank K (LinearMap.ker (N ^ (k + 1))) ≤
      Module.finrank K (LinearMap.ker (N ^ (k + 2))) := finrank_ker_pow_le_succ N (k + 1)
  rw [hfin_ker] at h1
  rw [hfin_K0'] at h3
  change Module.finrank K (LinearMap.range ψ) +
      Module.finrank K (LinearMap.ker (N ^ (k + 1))) =
    Module.finrank K (LinearMap.ker (N ^ (k + 2))) at h1
  change Module.finrank K (K1 ⧸ K0') + Module.finrank K (LinearMap.ker (N ^ k)) =
    Module.finrank K (LinearMap.ker (N ^ (k + 1))) at h3
  rw [show k + 1 + 1 = k + 2 by omega] at hle12 ⊢
  omega

/-- The Weyr characteristic `k ↦ weyrCharacteristic N k` is antitone on `{k | 1 ≤ k}`. -/
theorem weyrCharacteristic_antitoneOn [FiniteDimensional K V] (N : Module.End K V) :
    AntitoneOn (weyrCharacteristic N) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = m + 1 + d := ⟨b - (m + 1), by omega⟩
  clear hab ha hb
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show m + 1 + (d + 1) = m + d + 2 by omega]
    refine le_trans (weyrCharacteristic_succ_succ_le N (m + d)) ?_
    rw [show m + d + 1 = m + 1 + d by omega]
    exact ih

end WeyrCharacteristic

/-! ### 2. Conjugate Ferrers partition (`jordanBlockSizes`) and Weyr duality -/

section PartitionDuality

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The partition of `finrank K V` given by the nilpotent Jordan block sizes of `N`. -/
@[expose] noncomputable def jordanBlockSizes (N : Module.End K V) (hN : IsNilpotent N) :
    Nat.Partition (Module.finrank K V) :=
  N.jordanPartition hN

/-- Definitional expansion of `jordanBlockSizes`. -/
theorem jordanBlockSizes_def (N : Module.End K V) (hN : IsNilpotent N) :
    jordanBlockSizes N hN = N.jordanPartition hN := rfl

/-- Multiplicity of Jordan blocks of size `k + 1` as the first difference of Weyr
characteristics `w_{k+1}(N) - w_{k+2}(N)`. -/
theorem count_jordanBlockSizes_succ (N : Module.End K V) (hN : IsNilpotent N) (k : ℕ) :
    (jordanBlockSizes N hN).parts.count (k + 1) =
      weyrCharacteristic N (k + 1) - weyrCharacteristic N (k + 2) := by
  rw [jordanBlockSizes_def, Module.End.count_jordanPartition_parts_succ,
    weyrCharacteristic_succ, weyrCharacteristic_succ]

/-- Signed second-difference formula for the multiplicity of Jordan blocks of size `j ≥ 1`. -/
theorem count_jordanBlockSizes_int (N : Module.End K V) (hN : IsNilpotent N) {j : ℕ}
    (hj : 1 ≤ j) :
    ((jordanBlockSizes N hN).parts.count j : ℤ) =
      2 * (Module.finrank K (LinearMap.ker (N ^ j)) : ℤ) -
        (Module.finrank K (LinearMap.ker (N ^ (j - 1))) : ℤ) -
        (Module.finrank K (LinearMap.ker (N ^ (j + 1))) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  let d0 := Module.finrank K (LinearMap.ker (N ^ k))
  let d1 := Module.finrank K (LinearMap.ker (N ^ (k + 1)))
  let d2 := Module.finrank K (LinearMap.ker (N ^ (k + 2)))
  have hle01 : d0 ≤ d1 := finrank_ker_pow_le_succ N k
  have hle12 : d1 ≤ d2 := finrank_ker_pow_le_succ N (k + 1)
  have hweyr : d2 - d1 ≤ d1 - d0 := weyrCharacteristic_succ_succ_le N k
  have hcnt : (jordanBlockSizes N hN).parts.count (k + 1) = (d1 - d0) - (d2 - d1) :=
    count_jordanBlockSizes_succ N hN k
  have hnat : (jordanBlockSizes N hN).parts.count (k + 1) + d0 + d2 = 2 * d1 := by
    rw [hcnt]
    omega
  have hint := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hint
  have hk2 : k + 1 + 1 = k + 2 := by omega
  rw [Nat.add_sub_cancel_right, hk2]
  exact (eq_sub_of_add_eq (eq_sub_of_add_eq hint)).trans (sub_right_comm _ _ _)

/-- Ferrers-conjugate duality: `w_{k+1}(N)` equals the number of Jordan blocks of size strictly
greater than `k`. -/
theorem weyrCharacteristic_succ_eq_card_filter (N : Module.End K V) (hN : IsNilpotent N)
    (k : ℕ) :
    weyrCharacteristic N (k + 1) =
      ((jordanBlockSizes N hN).parts.filter (k < ·)).card := by
  rw [jordanBlockSizes_def, Module.End.card_filter_jordanPartition_parts,
    weyrCharacteristic_succ]

/-- The Weyr partition of a nilpotent endomorphism, defined as the Ferrers conjugate of its
Jordan block-size partition. -/
@[expose] noncomputable def weyrPartition (N : Module.End K V) (hN : IsNilpotent N) :
    Nat.Partition (Module.finrank K V) :=
  (jordanBlockSizes N hN).conjugate

/-- Definitional expansion of `weyrPartition`. -/
theorem weyrPartition_def (N : Module.End K V) (hN : IsNilpotent N) :
    weyrPartition N hN = (jordanBlockSizes N hN).conjugate := rfl

/-- Summing any zero-preserving function over the parts of `weyrPartition N hN` equals summing
it over the Weyr characteristics `weyrCharacteristic N k` for `1 ≤ k ≤ finrank K V`. -/
theorem sum_map_weyrPartition_eq_sum_weyrCharacteristic (N : Module.End K V)
    (hN : IsNilpotent N) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((weyrPartition N hN).parts.map g).sum =
      ∑ k ∈ Finset.Icc 1 (Module.finrank K V), g (weyrCharacteristic N k) := by
  have hm : ∀ i ∈ (jordanBlockSizes N hN).parts, i ≤ Module.finrank K V := fun i hi ↦
    (Multiset.le_sum_of_mem hi).trans_eq (jordanBlockSizes N hN).parts_sum
  rw [weyrPartition, Nat.Partition.sum_map_conjugate_parts _ g hg hm,
    ← Finset.Ico_succ_right_eq_Icc 1 (Module.finrank K V), Order.succ_eq_add_one,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k, weyrCharacteristic_succ_eq_card_filter]

/-- Sum of squares of the parts of `weyrPartition N hN` equals the sum of squares of the Weyr
characteristics. -/
theorem sum_sq_weyrPartition_eq_sum_sq_weyrCharacteristic (N : Module.End K V)
    (hN : IsNilpotent N) :
    ((weyrPartition N hN).parts.map (· ^ 2)).sum =
      ∑ k ∈ Finset.Icc 1 (Module.finrank K V), (weyrCharacteristic N k) ^ 2 :=
  sum_map_weyrPartition_eq_sum_weyrCharacteristic N hN (· ^ 2) (by norm_num)

/-- Conjugation preserves the Jordan block-size partition. -/
@[simp]
theorem jordanBlockSizes_conj (N : Module.End K V) (e : V ≃ₗ[K] V)
    (h : IsNilpotent (e.conj N)) :
    jordanBlockSizes (e.conj N) h =
      jordanBlockSizes N ((IsNilpotent.map_iff e.conjRingEquiv.injective).mp h) :=
  Module.End.jordanPartition_conj N e h

end PartitionDuality

/-! ### 3. Jordan cyclic chain basis and internal direct sum decomposition -/

section CyclicDecomposition

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Every nilpotent endomorphism admits a Jordan-chain basis whose chain lengths realize the
multiset of parts of `jordanBlockSizes N hN`. -/
theorem nilpotent_exists_jordanCyclicBasis [FiniteDimensional K V]
    (N : Module.End K V) (hN : IsNilpotent N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : N.JordanChainBasis ι),
      Finset.univ.val.map c.len = (jordanBlockSizes N hN).parts := by
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hN
  refine ⟨ι, hfin, c, ?_⟩
  rw [jordanBlockSizes_def, c.jordanPartition_eq hN, c.partition_parts]

/-- The cyclic Jordan block subspace spanned by the chain `(N ^ j) (c.head i)` for
`j < c.len i`. -/
@[expose] noncomputable def jordanCyclicSubmodule {N : Module.End K V} {ι : Type*}
    (c : N.JordanChainBasis ι) (i : ι) : Submodule K V :=
  Submodule.span K (Set.range fun j : Fin (c.len i) ↦ (N ^ (j : ℕ)) (c.head i))

/-- Definitional expansion of `jordanCyclicSubmodule`. -/
theorem jordanCyclicSubmodule_def {N : Module.End K V} {ι : Type*}
    (c : N.JordanChainBasis ι) (i : ι) :
    jordanCyclicSubmodule c i =
      Submodule.span K (Set.range fun j : Fin (c.len i) ↦ (N ^ (j : ℕ)) (c.head i)) := rfl

/-- Each cyclic Jordan block subspace `jordanCyclicSubmodule c i` is `N`-invariant. -/
theorem mapsTo_jordanCyclicSubmodule {N : Module.End K V} {ι : Type*}
    (c : N.JordanChainBasis ι) (i : ι) :
    ∀ x ∈ jordanCyclicSubmodule c i, N x ∈ jordanCyclicSubmodule c i := by
  intro x hx
  rw [jordanCyclicSubmodule_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    dsimp only
    have hgen : (N ^ (j : ℕ)) (c.head i) = c.basis ⟨i, j⟩ := (c.basis_apply ⟨i, j⟩).symm
    rw [hgen, c.apply_basis]
    split_ifs with hj
    · exact Submodule.subset_span ⟨⟨j + 1, hj⟩, (c.basis_apply ⟨i, ⟨j + 1, hj⟩⟩).symm⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul a _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ a ih

/-- The dimension of `jordanCyclicSubmodule c i` equals the chain length `c.len i`. -/
@[simp]
theorem finrank_jordanCyclicSubmodule {N : Module.End K V} {ι : Type*}
    (c : N.JordanChainBasis ι) (i : ι) :
    Module.finrank K (jordanCyclicSubmodule c i) = c.len i := by
  have hinj : Function.Injective fun j : Fin (c.len i) ↦
      (⟨i, j⟩ : Σ i, Fin (c.len i)) := fun j₁ j₂ h ↦ by simpa using h
  have hli : LinearIndependent K fun j : Fin (c.len i) ↦ (N ^ (j : ℕ)) (c.head i) := by
    simpa only [Function.comp_def, c.basis_apply] using
      c.basis.linearIndependent.comp (fun j : Fin (c.len i) ↦ (⟨i, j⟩ : Σ i, Fin (c.len i))) hinj
  rw [jordanCyclicSubmodule_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- A finite-dimensional space is the internal direct sum of the cyclic Jordan block subspaces
of any Jordan-chain basis. -/
theorem isInternal_jordanCyclicSubmodule {N : Module.End K V} {ι : Type*} [DecidableEq ι]
    (c : N.JordanChainBasis ι) :
    DirectSum.IsInternal (jordanCyclicSubmodule c) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    have hci : jordanCyclicSubmodule c i ≤
        Submodule.span K (c.basis '' {p : Σ j, Fin (c.len j) | p.1 = i}) := by
      rw [jordanCyclicSubmodule_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨i, k⟩, rfl, c.basis_apply ⟨i, k⟩⟩
    have hsup : (⨆ j ≠ i, jordanCyclicSubmodule c j) ≤
        Submodule.span K (c.basis '' {p : Σ j, Fin (c.len j) | p.1 ≠ i}) := by
      refine iSup₂_le fun j hij ↦ ?_
      rw [jordanCyclicSubmodule_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨j, k⟩, hij, c.basis_apply ⟨j, k⟩⟩
    have hdisj : Disjoint
        {p : Σ j, Fin (c.len j) | p.1 = i} {p : Σ j, Fin (c.len j) | p.1 ≠ i} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    exact (c.basis.linearIndependent.disjoint_span_image hdisj).mono hci hsup
  · rw [eq_top_iff, ← c.span_eq_top, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact le_iSup (jordanCyclicSubmodule c) i (Submodule.subset_span ⟨j, rfl⟩)

/-- Existence of a Jordan cyclic chain basis together with `N`-invariance, dimension equality,
and internal direct sum decomposition into cyclic Jordan blocks. -/
theorem nilpotent_exists_jordanCyclicDecomposition [FiniteDimensional K V]
    (N : Module.End K V) (hN : IsNilpotent N) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (c : N.JordanChainBasis ι),
      Finset.univ.val.map c.len = (jordanBlockSizes N hN).parts ∧
        (∀ i, ∀ x ∈ jordanCyclicSubmodule c i, N x ∈ jordanCyclicSubmodule c i) ∧
        (∀ i, Module.finrank K (jordanCyclicSubmodule c i) = c.len i) ∧
        DirectSum.IsInternal (jordanCyclicSubmodule c) := by
  classical
  obtain ⟨ι, hfin, c, hparts⟩ := nilpotent_exists_jordanCyclicBasis N hN
  exact ⟨ι, hfin, inferInstance, c, hparts, mapsTo_jordanCyclicSubmodule c,
    finrank_jordanCyclicSubmodule c, isInternal_jordanCyclicSubmodule c⟩

end CyclicDecomposition

/-! ### 4. Complete similarity classification via Weyr characteristics -/

section SimilarityClassification

variable {K : Type u} {V : Type v} {W : Type w}
  [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Two nilpotent endomorphisms over `K` (possibly on different finite-dimensional spaces) are
similar if and only if they have identical Weyr characteristic functions. -/
theorem nilpotent_similar_iff_weyrEq {N₁ : Module.End K V} {N₂ : Module.End K W}
    (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂) :
    (∃ e : V ≃ₗ[K] W, e.conj N₁ = N₂) ↔
      weyrCharacteristic N₁ = weyrCharacteristic N₂ := by
  rw [Module.End.exists_linearEquiv_conj_eq_iff h₁ h₂]
  constructor
  · intro h
    ext k
    simp only [weyrCharacteristic_def, h]
  · intro h k
    rw [← sum_weyrCharacteristic_Icc N₁ k, ← sum_weyrCharacteristic_Icc N₂ k, h]

/-- Two nilpotent endomorphisms over `K` are similar if and only if their Jordan block-size
partitions have the same parts. -/
theorem nilpotent_similar_iff_jordanBlockSizes_parts_eq
    {N₁ : Module.End K V} {N₂ : Module.End K W}
    (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂) :
    (∃ e : V ≃ₗ[K] W, e.conj N₁ = N₂) ↔
      (jordanBlockSizes N₁ h₁).parts = (jordanBlockSizes N₂ h₂).parts :=
  Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq N₁ N₂ h₁ h₂

end SimilarityClassification

/-! ### 5. Frobenius's commutant dimension formula -/

section CommutantDimension

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Explicit `K`-linear equivalence between the centralizer of `N` in `Module.End K V` and the
product `∀ i, ker(N ^ c.len i)` induced by evaluating commuting endomorphisms at the chain heads
`c.head i` of a Jordan-chain basis `c`. -/
noncomputable def jordanChainBasisCommutantEquiv {ι : Type*}
    {N : Module.End K V} (c : N.JordanChainBasis ι) :
    Subalgebra.centralizer K ({N} : Set (Module.End K V)) ≃ₗ[K]
      ∀ i : ι, LinearMap.ker (N ^ c.len i) := by
  -- Step 1: Commutation with `N` propagates to powers `N ^ k` and annihilates higher powers.
  have hcomm_pow : ∀ (T : Subalgebra.centralizer K ({N} : Set (Module.End K V)))
      (k : ℕ) (v : V),
      (N ^ k) ((T : Module.End K V) v) = (T : Module.End K V) ((N ^ k) v) := by
    intro T k v
    have hT := T.2
    rw [Subalgebra.mem_centralizer_iff] at hT
    exact LinearMap.congr_fun (Commute.pow_left (hT N (Set.mem_singleton N)) k) v
  have hpow_zero : ∀ {m k : ℕ} (_ : m ≤ k) {v : V},
      (N ^ m) v = 0 → (N ^ k) v = 0 := by
    intro m k hmk v hv
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    rw [add_comm, pow_add, mul_apply_eq_comp, hv, map_zero]
  -- Step 2: Define the forward head-evaluation map and the inverse basis-extension map.
  let toFun : Subalgebra.centralizer K ({N} : Set (Module.End K V)) →
      ∀ i : ι, LinearMap.ker (N ^ c.len i) :=
    fun T i ↦ ⟨(T : Module.End K V) (c.head i), by
      rw [LinearMap.mem_ker, hcomm_pow T, c.pow_len_apply_head i, map_zero]⟩
  let invEnd : (∀ i : ι, LinearMap.ker (N ^ c.len i)) → Module.End K V :=
    fun w ↦ c.basis.constr K fun p : (Σ i, Fin (c.len i)) ↦ (N ^ (p.2 : ℕ)) (w p.1 : V)
  have hinvEnd_pow : ∀ (w : ∀ i : ι, LinearMap.ker (N ^ c.len i)) (i : ι) (k : ℕ),
      invEnd w ((N ^ k) (c.head i)) = (N ^ k) (w i : V) := by
    intro w i k
    by_cases hk : k < c.len i
    · have hbas : (N ^ k) (c.head i) = c.basis ⟨i, ⟨k, hk⟩⟩ :=
        (c.basis_apply ⟨i, ⟨k, hk⟩⟩).symm
      rw [hbas]
      exact c.basis.constr_basis K _ ⟨i, ⟨k, hk⟩⟩
    · have hle : c.len i ≤ k := Nat.le_of_not_lt hk
      rw [hpow_zero hle (c.pow_len_apply_head i), map_zero,
        hpow_zero hle (LinearMap.mem_ker.mp (w i).2)]
  -- Step 3: Verify centralizer membership and mutual inverses on the Jordan-chain basis.
  refine
    { toFun := toFun
      invFun := fun w ↦ ⟨invEnd w, by
        rw [Subalgebra.mem_centralizer_iff]
        intro M hM
        rcases Set.mem_singleton_iff.mp hM with hMN
        rw [hMN]
        refine c.basis.ext fun p ↦ ?_
        rcases p with ⟨i, j⟩
        simp only [mul_apply_eq_comp, c.basis_apply]
        rw [hinvEnd_pow w i j]
        change (N * N ^ (j : ℕ)) (w i : V) =
          invEnd w ((N * N ^ (j : ℕ)) (c.head i))
        rw [← pow_succ', hinvEnd_pow w i (j + 1)]⟩
      left_inv := fun T ↦ by
        ext x
        refine LinearMap.congr_fun (c.basis.ext fun p ↦ ?_) x
        rcases p with ⟨i, j⟩
        rw [c.basis_apply]
        dsimp only
        have h1 := hinvEnd_pow (toFun T) i j
        dsimp only [toFun] at h1
        exact h1.trans (hcomm_pow T j (c.head i))
      right_inv := fun w ↦ by
        ext i
        dsimp only [toFun]
        have hhead : c.head i = (N ^ 0) (c.head i) := by simp
        rw [hhead, hinvEnd_pow w i 0, pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `jordanChainBasisCommutantEquiv c T` at chain `i` is `T (c.head i)`. -/
@[simp]
theorem jordanChainBasisCommutantEquiv_apply {ι : Type*}
    {N : Module.End K V} (c : N.JordanChainBasis ι)
    (T : Subalgebra.centralizer K ({N} : Set (Module.End K V))) (i : ι) :
    (jordanChainBasisCommutantEquiv c T i : V) = (T : Module.End K V) (c.head i) := by
  simp [jordanChainBasisCommutantEquiv]

/-- Action of the inverse equivalence `(jordanChainBasisCommutantEquiv c).symm w` on chain
powers `(N ^ k) (c.head i)`. -/
@[simp]
theorem jordanChainBasisCommutantEquiv_symm_apply_pow {ι : Type*}
    {N : Module.End K V} (c : N.JordanChainBasis ι)
    (w : ∀ i : ι, LinearMap.ker (N ^ c.len i)) (i : ι) (k : ℕ) :
    ((jordanChainBasisCommutantEquiv c).symm w : Module.End K V) ((N ^ k) (c.head i)) =
      (N ^ k) (w i : V) := by
  by_cases hk : k < c.len i
  · have hbas : (N ^ k) (c.head i) = c.basis ⟨i, ⟨k, hk⟩⟩ :=
      (c.basis_apply ⟨i, ⟨k, hk⟩⟩).symm
    rw [hbas]
    exact c.basis.constr_basis K _ ⟨i, ⟨k, hk⟩⟩
  · have hle : c.len i ≤ k := Nat.le_of_not_lt hk
    obtain ⟨d, rfl⟩ : ∃ d, k = c.len i + d := ⟨k - c.len i, by omega⟩
    rw [add_comm, pow_add, mul_apply_eq_comp, c.pow_len_apply_head i, map_zero, map_zero,
      mul_apply_eq_comp, LinearMap.mem_ker.mp (w i).2, map_zero]

section

variable [FiniteDimensional K V]

/-- Frobenius's chain-length formula for the dimension of the centralizer of `N`:
`dim Z(N) = ∑ i j, min (c.len i) (c.len j)`. -/
theorem nilpotent_commutant_finrank_eq_sum_min {ι : Type*} [Fintype ι]
    {N : Module.End K V} (c : N.JordanChainBasis ι) :
    Module.finrank K (Subalgebra.centralizer K ({N} : Set (Module.End K V))) =
      ∑ i : ι, ∑ j : ι, min (c.len i) (c.len j) := by
  rw [(jordanChainBasisCommutantEquiv c).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ c.finrank_ker_pow (c.len i)

private lemma min_eq_sum_Icc_ite {a b n : ℕ} (ha : a ≤ n) :
    min a b =
      ∑ k ∈ Finset.Icc 1 n, (if k ≤ a then 1 else 0) * (if k ≤ b then 1 else 0) := by
  have hfilter : (Finset.Icc 1 n).filter (fun k ↦ k ≤ a ∧ k ≤ b) = Finset.Icc 1 (min a b) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  calc
    min a b = (Finset.Icc 1 (min a b)).card := by simp
    _ = ((Finset.Icc 1 n).filter (fun k ↦ k ≤ a ∧ k ≤ b)).card := by rw [hfilter]
    _ = ∑ k ∈ Finset.Icc 1 n, if k ≤ a ∧ k ≤ b then 1 else 0 := Finset.card_filter _ _
    _ = ∑ k ∈ Finset.Icc 1 n, (if k ≤ a then 1 else 0) * (if k ≤ b then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp_all

/-- Frobenius's commutant dimension formula: for any nilpotent endomorphism `N`,
`dim Z(N) = ∑ k ∈ Icc 1 (dim V), w_k(N)^2`. -/
theorem nilpotent_commutant_finrank_eq_sumSqWeyr (N : Module.End K V) (hN : IsNilpotent N) :
    Module.finrank K (Subalgebra.centralizer K ({N} : Set (Module.End K V))) =
      ∑ k ∈ Finset.Icc 1 (Module.finrank K V), (weyrCharacteristic N k) ^ 2 := by
  obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hN
  rw [nilpotent_commutant_finrank_eq_sum_min c]
  have hle : ∀ i : ι, c.len i ≤ Module.finrank K V := fun i ↦ by
    rw [c.finrank_eq_sum_len]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c.len j)) (Finset.mem_univ i)
  have hrewrite :
      (∑ i : ι, ∑ j : ι, min (c.len i) (c.len j)) =
        ∑ i : ι, ∑ j : ι, ∑ k ∈ Finset.Icc 1 (Module.finrank K V),
          (if k ≤ c.len i then 1 else 0) * (if k ≤ c.len j then 1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ min_eq_sum_Icc_ite (hle i)
  rw [hrewrite]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 1 (Module.finrank K V))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩
  rw [← Finset.sum_mul_sum, sq]
  have hcard : (∑ i : ι, if m + 1 ≤ c.len i then 1 else 0) = weyrCharacteristic N (m + 1) := by
    rw [weyrCharacteristic_succ, c.finrank_ker_pow_succ m, Nat.add_sub_cancel_left,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  rw [hcard]

/-- The centralizer of a nilpotent endomorphism has dimension at least `finrank K V`. -/
theorem finrank_le_nilpotent_commutant_finrank (N : Module.End K V) (hN : IsNilpotent N) :
    Module.finrank K V ≤
      Module.finrank K (Subalgebra.centralizer K ({N} : Set (Module.End K V))) := by
  rw [← sum_weyrCharacteristic_eq_finrank N hN, nilpotent_commutant_finrank_eq_sumSqWeyr N hN]
  exact Finset.sum_le_sum fun k _ ↦ Nat.le_self_pow (by decide) (weyrCharacteristic N k)

/-- Equality `dim Z(N) = dim V` holds for nilpotent `N` if and only if `dim ker N ≤ 1`. -/
theorem nilpotent_commutant_finrank_eq_finrank_iff_finrank_ker_le_one
    (N : Module.End K V) (hN : IsNilpotent N) :
    Module.finrank K (Subalgebra.centralizer K ({N} : Set (Module.End K V))) =
        Module.finrank K V ↔
      Module.finrank K (LinearMap.ker N) ≤ 1 := by
  rw [nilpotent_commutant_finrank_eq_sumSqWeyr N hN]
  nth_rw 2 [← sum_weyrCharacteristic_eq_finrank N hN]
  set n := Module.finrank K V
  constructor
  · intro heq
    by_cases hn : n = 0
    · have hker : Module.finrank K (LinearMap.ker N) ≤ n := Submodule.finrank_le _
      omega
    · have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      by_contra! hgt
      have hw1 : 2 ≤ weyrCharacteristic N 1 := by
        rw [weyrCharacteristic_one]
        omega
      have hstrict : weyrCharacteristic N 1 < (weyrCharacteristic N 1) ^ 2 := by nlinarith
      have hrest : ∑ k ∈ (Finset.Icc 1 n).erase 1, weyrCharacteristic N k ≤
          ∑ k ∈ (Finset.Icc 1 n).erase 1, (weyrCharacteristic N k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Nat.le_self_pow (by decide) (weyrCharacteristic N k)
      have hsum1 := Finset.add_sum_erase (Finset.Icc 1 n) (weyrCharacteristic N) h1mem
      have hsum2 := Finset.add_sum_erase (Finset.Icc 1 n)
        (fun k ↦ (weyrCharacteristic N k) ^ 2) h1mem
      omega
  · intro hker
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle1 : weyrCharacteristic N k ≤ 1 := by
      have hant := weyrCharacteristic_antitoneOn N (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hk1) hk1
      rw [weyrCharacteristic_one] at hant
      exact hant.trans hker
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- On a nontrivial finite-dimensional space, `dim Z(N) = dim V` for nilpotent `N` if and only if
`N` consists of a single Jordan block of size `finrank K V` (i.e., `N` is cyclic/regular). -/
theorem nilpotent_commutant_finrank_eq_finrank_iff_single_block [Nontrivial V]
    (N : Module.End K V) (hN : IsNilpotent N) :
    Module.finrank K (Subalgebra.centralizer K ({N} : Set (Module.End K V))) =
        Module.finrank K V ↔
      (jordanBlockSizes N hN).parts = {Module.finrank K V} := by
  rw [nilpotent_commutant_finrank_eq_finrank_iff_finrank_ker_le_one N hN]
  have hfilter : (jordanBlockSizes N hN).parts.filter (0 < ·) = (jordanBlockSizes N hN).parts :=
    Multiset.filter_eq_self.mpr fun m hm ↦ (jordanBlockSizes N hN).parts_pos hm
  have hcard : Module.finrank K (LinearMap.ker N) = (jordanBlockSizes N hN).parts.card := by
    rw [← weyrCharacteristic_one, weyrCharacteristic_succ_eq_card_filter N hN 0, hfilter]
  rw [hcard]
  constructor
  · intro hle
    have hne : (jordanBlockSizes N hN).parts ≠ 0 := by
      intro h0
      have hsum := (jordanBlockSizes N hN).parts_sum
      rw [h0, Multiset.sum_zero] at hsum
      exact (Module.finrank_pos (R := K) (M := V)).ne' hsum.symm
    have hpos : 0 < (jordanBlockSizes N hN).parts.card := Multiset.card_pos.mpr hne
    have hcard1 : (jordanBlockSizes N hN).parts.card = 1 := by omega
    obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hcard1
    have hsum := (jordanBlockSizes N hN).parts_sum
    rw [hm, Multiset.sum_singleton] at hsum
    rw [hm, hsum]
  · intro hsing
    rw [hsing, Multiset.card_singleton]

end

end CommutantDimension

/-! ### 6. Fitting and primary commutant decompositions for split endomorphisms -/

section FittingAndSplit

open scoped DirectSum

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- On the Fitting nilpotent component `ker(f ^ dim V)`, the restriction of `f` is nilpotent. -/
theorem fitting_isNilpotent_restrict_ker (f : Module.End K V) :
    IsNilpotent (f.restrict fun x (hx : x ∈ LinearMap.ker (f ^ Module.finrank K V)) ↦
      LinearMap.mem_ker.mpr
        (calc (f ^ Module.finrank K V) (f x) = (f ^ Module.finrank K V * f) x := rfl
          _ = (f * f ^ Module.finrank K V) x := by rw [← pow_succ, pow_succ']
          _ = f ((f ^ Module.finrank K V) x) := rfl
          _ = f 0 := congrArg f (LinearMap.mem_ker.mp hx)
          _ = 0 := map_zero f)) :=
  ⟨Module.finrank K V, LinearMap.pow_restrict_ker_pow_eq_zero f (Module.finrank K V)⟩

/-- The shifted operator `f - μ • 1` preserves `f.maxGenEigenspace μ`. -/
theorem mapsTo_maxGenEigenspace_sub_smul_one (f : Module.End K V) (μ : K) :
    ∀ x ∈ f.maxGenEigenspace μ,
      (f - μ • (1 : Module.End K V)) x ∈ f.maxGenEigenspace μ := by
  intro x hx
  have hcomm : Commute f (f - μ • (1 : Module.End K V)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.mul_sub_algebraMap_commutes f μ
  exact f.mapsTo_maxGenEigenspace_of_comm hcomm μ hx

/-- Every endomorphism commuting with `f` preserves each maximal generalized eigenspace
`f.maxGenEigenspace μ`. -/
theorem mem_maxGenEigenspace_of_mem_centralizer {f T : Module.End K V}
    (hT : T ∈ Subalgebra.centralizer K ({f} : Set (Module.End K V)))
    (μ : K) {x : V} (hx : x ∈ f.maxGenEigenspace μ) :
    T x ∈ f.maxGenEigenspace μ := by
  rw [Subalgebra.mem_centralizer_iff] at hT
  have hcomm : Commute f T := hT f (Set.mem_singleton f)
  exact f.mapsTo_maxGenEigenspace_of_comm hcomm μ hx

section

variable [FiniteDimensional K V]

private lemma ker_pow_finrank_eq_succ (f : Module.End K V) :
    LinearMap.ker (f ^ (Module.finrank K V + 1)) =
      LinearMap.ker (f ^ Module.finrank K V) :=
  Module.End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_succ _)

private lemma range_pow_finrank_eq_succ (f : Module.End K V) :
    LinearMap.range (f ^ (Module.finrank K V + 1)) =
      LinearMap.range (f ^ Module.finrank K V) := by
  have hle : LinearMap.range (f ^ (Module.finrank K V + 1)) ≤
      LinearMap.range (f ^ Module.finrank K V) := by
    rintro _ ⟨x, rfl⟩
    rw [pow_succ, mul_apply_eq_comp]
    exact LinearMap.mem_range_self (f ^ Module.finrank K V) (f x)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := (f ^ (Module.finrank K V + 1)).finrank_range_add_finrank_ker
  have h2 := (f ^ Module.finrank K V).finrank_range_add_finrank_ker
  rw [ker_pow_finrank_eq_succ] at h1
  omega

/-- Fitting decomposition: for any endomorphism `f` of a finite-dimensional vector space `V`,
`V` decomposes as the complementary direct sum `ker(f ^ dim V) ⊕ range(f ^ dim V)`. -/
theorem fitting_isCompl_ker_range (f : Module.End K V) :
    IsCompl (LinearMap.ker (f ^ Module.finrank K V))
      (LinearMap.range (f ^ Module.finrank K V)) := by
  refine ⟨?_, LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
    (range_pow_finrank_eq_succ f)⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxker, y, rfl⟩
  have hy2 : (f ^ (2 * Module.finrank K V)) y = 0 := by
    rw [two_mul, pow_add, mul_apply_eq_comp]
    exact LinearMap.mem_ker.mp hxker
  have hy1 : (f ^ Module.finrank K V) y = 0 := by
    rw [← LinearMap.mem_ker,
      ← Module.End.ker_pow_eq_ker_pow_finrank_of_le
        (by omega : Module.finrank K V ≤ 2 * Module.finrank K V)]
    exact LinearMap.mem_ker.mpr hy2
  exact hy1

/-- On the Fitting invertible component `range(f ^ dim V)`, the restriction of `f` is
bijective. -/
theorem fitting_bijective_restrict_range (f : Module.End K V) :
    Function.Bijective (f.restrict fun y (hy : y ∈ LinearMap.range (f ^ Module.finrank K V)) ↦
      let ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      LinearMap.mem_range.mpr ⟨f x,
        calc (f ^ Module.finrank K V) (f x) = (f ^ Module.finrank K V * f) x := rfl
          _ = (f * f ^ Module.finrank K V) x := by rw [← pow_succ, pow_succ']
          _ = f ((f ^ Module.finrank K V) x) := rfl
          _ = f y := congrArg f hx⟩) :=
  LinearMap.bijective_restrict_range_pow_of_stable f (Module.finrank K V)
    (ker_pow_finrank_eq_succ f) (range_pow_finrank_eq_succ f)

private lemma maxGenEigenspace_eq_bot_of_not_hasEigenvalue (f : Module.End K V) {μ : K}
    (hμ : ¬ f.HasEigenvalue μ) : f.maxGenEigenspace μ = ⊥ := by
  by_contra hne
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
  exact hμ (Module.End.hasEigenvalue_of_hasGenEigenvalue hne)

private lemma isInternal_maxGenEigenspace_finset [DecidableEq K] (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    DirectSum.IsInternal
      (fun μ : (Module.End.finite_hasEigenvalue f).toFinset ↦ f.maxGenEigenspace μ.1) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (f.independent_maxGenEigenspace.comp Subtype.val_injective) ?_
  rw [eq_top_iff, ← hf]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : f.HasEigenvalue μ
  · exact le_iSup
      (fun ν : (Module.End.finite_hasEigenvalue f).toFinset ↦ f.maxGenEigenspace ν.1)
      ⟨μ, (Module.End.finite_hasEigenvalue f).mem_toFinset.mpr hμ⟩
  · rw [maxGenEigenspace_eq_bot_of_not_hasEigenvalue f hμ]
    exact bot_le

/-- Primary decomposition of the centralizer of a split endomorphism `f`: `Z(f)` is
`K`-linearly equivalent to the product of the centralizers of `(f - μ • 1)|_{V_μ}` over the
eigenvalues `μ` of `f`. -/
noncomputable def splitCommutantEquivPi (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    Subalgebra.centralizer K ({f} : Set (Module.End K V)) ≃ₗ[K]
      ∀ μ : (Module.End.finite_hasEigenvalue f).toFinset,
        Subalgebra.centralizer K
          (Singleton.singleton ((f - μ.1 • (1 : Module.End K V)).restrict
            (mapsTo_maxGenEigenspace_sub_smul_one f μ.1)) :
            Set (Module.End K (f.maxGenEigenspace μ.1))) := by
  classical
  -- Step 1: Decompose `V` as the internal direct sum of generalized eigenspaces over eigenvalues.
  let S := (Module.End.finite_hasEigenvalue f).toFinset
  let M : S → Submodule K V := fun μ ↦ f.maxGenEigenspace μ.1
  let N_op : ∀ μ : S, Module.End K (M μ) := fun μ ↦
    (f - μ.1 • (1 : Module.End K V)).restrict (mapsTo_maxGenEigenspace_sub_smul_one f μ.1)
  have hInt : DirectSum.IsInternal M := isInternal_maxGenEigenspace_finset f hf
  let eDS : (⨁ μ : S, M μ) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hInt
  have heDS_lof :
      ∀ (μ : S) (x : M μ), eDS (DirectSum.lof K S (fun ν : S ↦ M ν) μ x) = (x : V) :=
    fun μ x ↦ DirectSum.coeLinearMap_lof M μ x
  -- Step 2: Reassemble endomorphisms from blockwise centralizer components via `eDS.conj`.
  let mkEnd : (∀ μ : S, Subalgebra.centralizer K ({N_op μ} : Set (Module.End K (M μ)))) →
      Module.End K V :=
    fun g ↦ eDS.conj (DirectSum.lmap fun μ : S ↦ (g μ : Module.End K (M μ)))
  have hmkEnd_apply :
      ∀ (g : ∀ μ : S, Subalgebra.centralizer K ({N_op μ} : Set (Module.End K (M μ))))
        (μ : S) (x : M μ), mkEnd g (x : V) = ((g μ : Module.End K (M μ)) x : V) := by
    intro g μ x
    rw [← heDS_lof μ x]
    simp only [mkEnd, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [DirectSum.lmap_lof, heDS_lof]
  have hspan_ext : ∀ {A B : Module.End K V},
      (∀ (μ : S) (x : M μ), A (x : V) = B (x : V)) → A = B := by
    intro A B hAB
    ext v
    obtain ⟨z, rfl⟩ := eDS.surjective v
    induction z using DirectSum.induction_on with
    | zero => simp
    | of μ x =>
      change A (eDS (DirectSum.lof K S (fun ν : S ↦ M ν) μ x)) =
        B (eDS (DirectSum.lof K S (fun ν : S ↦ M ν) μ x))
      rw [heDS_lof, hAB μ x]
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  -- Step 3: Package forward restriction and inverse direct-sum assembly as a linear equivalence.
  refine
    { toFun := fun T μ ↦
        ⟨(T : Module.End K V).restrict
          (fun x hx ↦ mem_maxGenEigenspace_of_mem_centralizer T.2 μ.1 hx), by
          rw [Subalgebra.mem_centralizer_iff]
          intro Q hQ
          rcases Set.mem_singleton_iff.mp hQ with hQN
          rw [hQN]
          ext x
          have hcomm : f ((T : Module.End K V) x.1) = (T : Module.End K V) (f x.1) := by
            have hT := T.2
            rw [Subalgebra.mem_centralizer_iff] at hT
            exact LinearMap.congr_fun (hT f (Set.mem_singleton f)) x.1
          simp only [mul_apply_eq_comp, LinearMap.coe_restrict_apply,
            LinearMap.sub_apply, LinearMap.smul_apply]
          rw [hcomm, map_sub, map_smul]
          rfl⟩
      invFun := fun g ↦ ⟨mkEnd g, by
        rw [Subalgebra.mem_centralizer_iff]
        intro Q hQ
        rcases Set.mem_singleton_iff.mp hQ with hQf
        rw [hQf]
        refine hspan_ext fun μ x ↦ ?_
        simp only [mul_apply_eq_comp]
        rw [hmkEnd_apply g μ x]
        have hcomm : N_op μ ((g μ : Module.End K (M μ)) x) =
            (g μ : Module.End K (M μ)) (N_op μ x) := by
          have hg := (g μ).2
          rw [Subalgebra.mem_centralizer_iff] at hg
          exact LinearMap.congr_fun (hg (N_op μ) (Set.mem_singleton _)) x
        have hfx : f (x : V) = ((N_op μ x + μ.1 • x : M μ) : V) := by
          simp [N_op]
        have hfgx : f (((g μ : Module.End K (M μ)) x : M μ) : V) =
            ((N_op μ ((g μ : Module.End K (M μ)) x) +
              μ.1 • (g μ : Module.End K (M μ)) x : M μ) : V) := by
          simp [N_op]
        rw [hfgx, hcomm, ← map_smul, ← map_add, hfx, hmkEnd_apply g μ]⟩
      left_inv := fun T ↦ Subtype.ext (hspan_ext fun μ x ↦ hmkEnd_apply _ μ x)
      right_inv := fun g ↦ funext fun μ ↦ Subtype.ext (LinearMap.ext fun x ↦
        Subtype.ext (hmkEnd_apply g μ x))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `splitCommutantEquivPi f hf T μ` on `x ∈ f.maxGenEigenspace μ.1`. -/
@[simp]
theorem splitCommutantEquivPi_apply (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤)
    (T : Subalgebra.centralizer K ({f} : Set (Module.End K V)))
    (μ : (Module.End.finite_hasEigenvalue f).toFinset) (x : f.maxGenEigenspace μ.1) :
    (((splitCommutantEquivPi f hf T μ : Module.End K (f.maxGenEigenspace μ.1)) x :
      f.maxGenEigenspace μ.1) : V) = (T : Module.End K V) (x : V) := by
  rfl

/-- Action of the inverse equivalence `(splitCommutantEquivPi f hf).symm g` on vectors in
`f.maxGenEigenspace μ.1`. -/
@[simp]
theorem splitCommutantEquivPi_symm_apply_mem (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤)
    (g : ∀ μ : (Module.End.finite_hasEigenvalue f).toFinset,
      Subalgebra.centralizer K
        (Singleton.singleton ((f - μ.1 • (1 : Module.End K V)).restrict
          (mapsTo_maxGenEigenspace_sub_smul_one f μ.1)) :
          Set (Module.End K (f.maxGenEigenspace μ.1))))
    (μ : (Module.End.finite_hasEigenvalue f).toFinset) (x : f.maxGenEigenspace μ.1) :
    ((splitCommutantEquivPi f hf).symm g : Module.End K V) (x : V) =
      ((g μ : Module.End K (f.maxGenEigenspace μ.1)) x : V) := by
  have happ := congrArg (Subtype.val : f.maxGenEigenspace μ.1 → V)
    (LinearMap.congr_fun (congrArg Subtype.val
      (congrFun ((splitCommutantEquivPi f hf).apply_symm_apply g) μ)) x)
  rw [← splitCommutantEquivPi_apply f hf ((splitCommutantEquivPi f hf).symm g) μ x]
  exact happ

/-- Headline commutant dimension formula for split endomorphisms: `dim Z(f)` is the sum over
all eigenvalues `μ` of `f` of the sum of squares of the Weyr characteristics of `(f -
  μ • 1)|_{V_μ}`. -/
theorem split_commutant_finrank_eq_sum_sumSqWeyr (f : Module.End K V)
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    Module.finrank K (Subalgebra.centralizer K ({f} : Set (Module.End K V))) =
      ∑ μ ∈ (Module.End.finite_hasEigenvalue f).toFinset,
        ∑ k ∈ Finset.Icc 1 (Module.finrank K (f.maxGenEigenspace μ)),
          (weyrCharacteristic ((f - μ • (1 : Module.End K V)).restrict
            (mapsTo_maxGenEigenspace_sub_smul_one f μ)) k) ^ 2 := by
  let Z := fun μ : (Module.End.finite_hasEigenvalue f).toFinset ↦
    Subalgebra.centralizer K
      (Singleton.singleton ((f - μ.1 • (1 : Module.End K V)).restrict
        (mapsTo_maxGenEigenspace_sub_smul_one f μ.1)) :
        Set (Module.End K (f.maxGenEigenspace μ.1)))
  have hfree : ∀ μ, Module.Free K (↥(Z μ)) :=
    fun μ ↦ Module.Free.of_divisionRing K (↥(Z μ))
  rw [(splitCommutantEquivPi f hf).finrank_eq, @Module.finrank_pi_fintype K _ _ _ _ _ _ _ hfree,
    ← Finset.sum_coe_sort (Module.End.finite_hasEigenvalue f).toFinset]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hnil : IsNilpotent ((f - μ • (1 : Module.End K V)).restrict
      (mapsTo_maxGenEigenspace_sub_smul_one f μ)) := by
    have h0 := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    convert h0 using 2
  change Module.finrank K (Z ⟨μ, _⟩) = _
  exact nilpotent_commutant_finrank_eq_sumSqWeyr _ hnil

end

end FittingAndSplit

/-! ### 7. Concrete four-dimensional rational witnesses -/

section ConcreteWitnesses

/-- Nilpotent endomorphism on `Fin 4 → ℚ` with Jordan blocks `(2, 2)`. -/
@[expose] def nilpotentTwoTwoRat : Module.End ℚ (Fin 4 → ℚ) where
  toFun v
    | 0 => 0
    | 1 => v 0
    | 2 => 0
    | 3 => v 2
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- Nilpotent endomorphism on `Fin 4 → ℚ` with Jordan blocks `(3, 1)`. -/
@[expose] def nilpotentThreeOneRat : Module.End ℚ (Fin 4 → ℚ) where
  toFun v
    | 0 => 0
    | 1 => v 0
    | 2 => v 1
    | 3 => 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

@[simp]
private lemma nilpotentTwoTwoRat_apply (v : Fin 4 → ℚ) :
    (nilpotentTwoTwoRat v : Fin 4 → ℚ) = fun
      | 0 => 0
      | 1 => v 0
      | 2 => 0
      | 3 => v 2 := rfl

@[simp]
private lemma nilpotentThreeOneRat_apply (v : Fin 4 → ℚ) :
    (nilpotentThreeOneRat v : Fin 4 → ℚ) = fun
      | 0 => 0
      | 1 => v 0
      | 2 => v 1
      | 3 => 0 := rfl

/-- `nilpotentTwoTwoRat` is nilpotent (`nilpotentTwoTwoRat ^ 2 = 0`). -/
theorem isNilpotent_nilpotentTwoTwoRat : IsNilpotent nilpotentTwoTwoRat := by
  refine ⟨2, LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> simp [pow_succ, mul_apply_eq_comp]

/-- `nilpotentThreeOneRat` is nilpotent (`nilpotentThreeOneRat ^ 3 = 0`). -/
theorem isNilpotent_nilpotentThreeOneRat : IsNilpotent nilpotentThreeOneRat := by
  refine ⟨3, LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> simp [pow_succ, mul_apply_eq_comp]

private def lenTwoTwo : Fin 2 → ℕ
  | 0 => 2
  | 1 => 2

private def lenThreeOne : Fin 2 → ℕ
  | 0 => 3
  | 1 => 1

private def equivTwoTwo : (Σ i : Fin 2, Fin (lenTwoTwo i)) ≃ Fin 4 where
  toFun
    | ⟨0, ⟨0, _⟩⟩ => 0
    | ⟨0, ⟨1, _⟩⟩ => 1
    | ⟨1, ⟨0, _⟩⟩ => 2
    | ⟨1, ⟨1, _⟩⟩ => 3
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨0, ⟨1, by decide⟩⟩
    | 2 => ⟨1, ⟨0, by decide⟩⟩
    | 3 => ⟨1, ⟨1, by decide⟩⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def headTwoTwo : Fin 2 → (Fin 4 → ℚ)
  | 0 => Pi.single 0 1
  | 1 => Pi.single 2 1

private noncomputable def jordanChainBasisOfPiEquiv
    (N : Module.End ℚ (Fin 4 → ℚ)) (len : Fin 2 → ℕ) (head : Fin 2 → (Fin 4 → ℚ))
    (e : (Σ i : Fin 2, Fin (len i)) ≃ Fin 4)
    (hlen : ∀ i, 0 < len i)
    (hpow : ∀ i, (N ^ len i) (head i) = 0)
    (heq : (fun p : (Σ i : Fin 2, Fin (len i)) ↦ (N ^ (p.2 : ℕ)) (head p.1)) =
      (Pi.basisFun ℚ (Fin 4)).reindex e.symm) :
    N.JordanChainBasis (Fin 2) where
  len := len
  head := head
  len_pos := hlen
  pow_len_apply_head := hpow
  linearIndependent := by
    rw [heq]
    exact ((Pi.basisFun ℚ (Fin 4)).reindex e.symm).linearIndependent
  span_eq_top := by
    rw [heq]
    exact ((Pi.basisFun ℚ (Fin 4)).reindex e.symm).span_eq

private noncomputable def chainTwoTwo : nilpotentTwoTwoRat.JordanChainBasis (Fin 2) :=
  jordanChainBasisOfPiEquiv nilpotentTwoTwoRat lenTwoTwo headTwoTwo equivTwoTwo
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by
      fin_cases i <;> dsimp [lenTwoTwo, headTwoTwo] <;> ext j <;> fin_cases j <;>
        simp [pow_succ, mul_apply_eq_comp])
    (by
      ext ⟨i, j⟩ k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Module.Basis.reindex_apply, equivTwoTwo, headTwoTwo, pow_succ])

private def equivThreeOne : (Σ i : Fin 2, Fin (lenThreeOne i)) ≃ Fin 4 where
  toFun
    | ⟨0, ⟨0, _⟩⟩ => 0
    | ⟨0, ⟨1, _⟩⟩ => 1
    | ⟨0, ⟨2, _⟩⟩ => 2
    | ⟨1, ⟨0, _⟩⟩ => 3
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨0, ⟨1, by decide⟩⟩
    | 2 => ⟨0, ⟨2, by decide⟩⟩
    | 3 => ⟨1, ⟨0, by decide⟩⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def headThreeOne : Fin 2 → (Fin 4 → ℚ)
  | 0 => Pi.single 0 1
  | 1 => Pi.single 3 1

private noncomputable def chainThreeOne : nilpotentThreeOneRat.JordanChainBasis (Fin 2) :=
  jordanChainBasisOfPiEquiv nilpotentThreeOneRat lenThreeOne headThreeOne equivThreeOne
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by
      fin_cases i <;> dsimp [lenThreeOne, headThreeOne] <;> ext j <;> fin_cases j <;>
        simp [pow_succ, mul_apply_eq_comp])
    (by
      ext ⟨i, j⟩ k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Module.Basis.reindex_apply, equivThreeOne, headThreeOne,
          pow_succ, mul_apply_eq_comp])

/-- The `(2, 2)` nilpotent operator on `ℚ⁴` has Jordan block-size multiset `{2, 2}`. -/
theorem jordanBlockSizes_nilpotentTwoTwoRat :
    (jordanBlockSizes nilpotentTwoTwoRat isNilpotent_nilpotentTwoTwoRat).parts = {2, 2} := by
  rw [jordanBlockSizes_def, chainTwoTwo.jordanPartition_eq isNilpotent_nilpotentTwoTwoRat,
    chainTwoTwo.partition_parts]
  decide

/-- The `(3, 1)` nilpotent operator on `ℚ⁴` has Jordan block-size multiset `{3, 1}`. -/
theorem jordanBlockSizes_nilpotentThreeOneRat :
    (jordanBlockSizes nilpotentThreeOneRat isNilpotent_nilpotentThreeOneRat).parts = {3, 1} := by
  rw [jordanBlockSizes_def, chainThreeOne.jordanPartition_eq isNilpotent_nilpotentThreeOneRat,
    chainThreeOne.partition_parts]
  decide

private lemma finrank_ker_pow_nilpotentTwoTwoRat (k : ℕ) :
    Module.finrank ℚ (LinearMap.ker (nilpotentTwoTwoRat ^ k)) = min k 2 + min k 2 := by
  rw [chainTwoTwo.finrank_ker_pow k, Fin.sum_univ_two]
  rfl

private lemma finrank_ker_pow_nilpotentThreeOneRat (k : ℕ) :
    Module.finrank ℚ (LinearMap.ker (nilpotentThreeOneRat ^ k)) = min k 3 + min k 1 := by
  rw [chainThreeOne.finrank_ker_pow k, Fin.sum_univ_two]
  rfl

/-- The `(2, 2)` nilpotent operator on `ℚ⁴` has Weyr characteristics `(2, 2, 0, 0)`. -/
theorem weyrCharacteristic_nilpotentTwoTwoRat :
    weyrCharacteristic nilpotentTwoTwoRat 1 = 2 ∧
      weyrCharacteristic nilpotentTwoTwoRat 2 = 2 ∧
      weyrCharacteristic nilpotentTwoTwoRat 3 = 0 ∧
      weyrCharacteristic nilpotentTwoTwoRat 4 = 0 := by
  simp only [weyrCharacteristic_def, finrank_ker_pow_nilpotentTwoTwoRat]
  decide

/-- The `(3, 1)` nilpotent operator on `ℚ⁴` has Weyr characteristics `(2, 1, 1, 0)`. -/
theorem weyrCharacteristic_nilpotentThreeOneRat :
    weyrCharacteristic nilpotentThreeOneRat 1 = 2 ∧
      weyrCharacteristic nilpotentThreeOneRat 2 = 1 ∧
      weyrCharacteristic nilpotentThreeOneRat 3 = 1 ∧
      weyrCharacteristic nilpotentThreeOneRat 4 = 0 := by
  simp only [weyrCharacteristic_def, finrank_ker_pow_nilpotentThreeOneRat]
  decide

private lemma sum_Icc_one_four_sq_weyr (N : Module.End ℚ (Fin 4 → ℚ)) :
    ∑ k ∈ Finset.Icc 1 (Module.finrank ℚ (Fin 4 → ℚ)), (weyrCharacteristic N k) ^ 2 =
      (weyrCharacteristic N 1) ^ 2 + (weyrCharacteristic N 2) ^ 2 +
        (weyrCharacteristic N 3) ^ 2 + (weyrCharacteristic N 4) ^ 2 := by
  have hfin : Module.finrank ℚ (Fin 4 → ℚ) = 4 := by simp
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hfin, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

/-- By Frobenius's formula, the `(2, 2)` nilpotent operator on `ℚ⁴` has centralizer dimension
`2^2 + 2^2 + 0^2 + 0^2 = 8`. -/
theorem finrank_centralizer_nilpotentTwoTwoRat :
    Module.finrank ℚ
      (Subalgebra.centralizer ℚ ({nilpotentTwoTwoRat} : Set (Module.End ℚ (Fin 4 → ℚ)))) = 8 := by
  rw [nilpotent_commutant_finrank_eq_sumSqWeyr _ isNilpotent_nilpotentTwoTwoRat,
    sum_Icc_one_four_sq_weyr]
  have hw := weyrCharacteristic_nilpotentTwoTwoRat
  rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  norm_num

/-- By Frobenius's formula, the `(3, 1)` nilpotent operator on `ℚ⁴` has centralizer dimension
`2^2 + 1^2 + 1^2 + 0^2 = 6`. -/
theorem finrank_centralizer_nilpotentThreeOneRat :
    Module.finrank ℚ
      (Subalgebra.centralizer ℚ ({nilpotentThreeOneRat} : Set (Module.End ℚ (Fin 4 → ℚ)))) = 6 := by
  rw [nilpotent_commutant_finrank_eq_sumSqWeyr _ isNilpotent_nilpotentThreeOneRat,
    sum_Icc_one_four_sq_weyr]
  have hw := weyrCharacteristic_nilpotentThreeOneRat
  rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  norm_num

/-- The `(2, 2)` and `(3, 1)` nilpotent operators on `ℚ⁴` are not similar, certified via
`nilpotent_similar_iff_weyrEq`. -/
theorem not_similar_nilpotentTwoTwoRat_nilpotentThreeOneRat :
    ¬ ∃ e : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ),
      e.conj nilpotentTwoTwoRat = nilpotentThreeOneRat := by
  rw [nilpotent_similar_iff_weyrEq isNilpotent_nilpotentTwoTwoRat isNilpotent_nilpotentThreeOneRat]
  intro h
  have h2 := congrFun h 2
  have h2a := weyrCharacteristic_nilpotentTwoTwoRat.2.1
  have h2b := weyrCharacteristic_nilpotentThreeOneRat.2.1
  omega

end ConcreteWitnesses

end PaperLib.LinearAlgebra.Jordan.WeyrPartition.JordanWeyrCommutant
