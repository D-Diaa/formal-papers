module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.LinearAlgebra.FixedSubmodule.FiniteOrder
public import TauCeti.LinearAlgebra.WeightedCycle.Basic

import PaperLib.LinearAlgebra.Submodule.WeightedCycle.Spectrum
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Quotient.Pi
import TauCeti.LinearAlgebra.WeightedCycle.Family.Basic

/-!
# Suffix Coinvariant Evaluation and Coinvariant Classification of Weighted Cycles

This module develops the suffix-product coinvariant evaluation map and classifies the coinvariant
module `(Fin (n + 1) → M) ⧸ LinearMap.range (linearMap a - LinearMap.id)` of a weighted cyclic
shift `TauCeti.WeightedCycle.linearMap` over commutative semirings and commutative rings:
1. **Suffix coinvariant weights and evaluation (`\label{def:wc-coinvariant-eval}`)**: suffix product
   weights `coinvariantWeight a i` (`1` at `i = 0` and `∏ j ∈ Finset.Ici i, a j` for `i ≠ 0`),
   and the surjective `A`-linear map `coinvariantEval a` sending `v` to
   `∑ i, coinvariantWeight a i • v i`.
2. **Suffix recurrence, rotated partial products, and cyclic norm
   (`\label{prop:wc-coinvariant-norm}`)**: step recurrences
   `coinvariantWeight_finRotate_mul_of_ne_zero` and `coinvariantWeight_finRotate_zero_mul`, the
   rotated prefix-product identity `coinvariantWeight_eq_partialProd_rotate`, invariance of
   `coinvariantEval a` under `linearMap a` when `∏ i, a i = 1`, and compatibility of
   `coinvariantEval a` with `LinearMap.fixedNorm` and `fixedEquivOfProdEqOne`.
3. **Coinvariant classification over commutative rings (`\label{thm:wc-coinvariant-equiv}`)**: exact
   range characterization `mem_range_linearMap_sub_id_iff`, the constructive linear equivalence
   `coinvariantEquivQuotSMulTop` onto `QuotSMulTop ((∏ i, a i) - 1) M`, specializations
   `coinvariantEquivOfProdEqOne`, `coinvariantEquivOfProdEqNegOne`, `linearMapSubIdEquivOfIsUnit`,
   `surjective_linearMap_sub_id_iff`, and `bijective_linearMap_sub_id_iff`, and the basis-family
   coinvariant decomposition `PaperLib.Module.Basis.coinvariantFamilyEquivPiQuotSMulTop`.
4. **Signed `2`-cycle over `ℤ` (`\label{ex:wc-coinvariant-witness}`)**: on `Fin 2 → ℤ` with signed
   weights `i ↦ if i = 0 then -1 else 1` (monodromy `-1`), the fixed submodule vanishes while the
   coinvariant quotient exhibits `2`-torsion of cardinality `2`, illustrating fixed-vs-coinvariant
   asymmetry over non-divisible rings.

## Main declarations

- `PaperLib.WeightedCycle.coinvariantWeight`, `PaperLib.WeightedCycle.coinvariantEval`: suffix
  product weights and coinvariant evaluation map `(Fin (n + 1) → M) →ₗ[A] M`.
- `PaperLib.WeightedCycle.coinvariantWeight_finRotate_mul_of_ne_zero`,
  `PaperLib.WeightedCycle.coinvariantWeight_finRotate_zero_mul`,
  `PaperLib.WeightedCycle.coinvariantWeight_eq_partialProd_rotate`: suffix recurrences and rotated
  `Fin.partialProd` representation.
- `PaperLib.WeightedCycle.cyclicNorm`, `PaperLib.WeightedCycle.cyclicNorm_apply_zero`,
  `PaperLib.WeightedCycle.linearMap_pow_eq_one_of_prod_eq_one`,
  `PaperLib.WeightedCycle.linearMap_comp_cyclicNorm_of_prod_eq_one`,
  `PaperLib.WeightedCycle.fixedNorm_apply_zero_eq_coinvariantEval`,
  `PaperLib.WeightedCycle.fixedEquivOfProdEqOne_fixedNorm`: finite-order power law and
  compatibility between `LinearMap.fixedNorm` and `coinvariantEval`.
- `PaperLib.WeightedCycle.mem_range_linearMap_sub_id_iff`,
  `PaperLib.WeightedCycle.coinvariantEquivQuotSMulTop`,
  `PaperLib.WeightedCycle.coinvariantEquivOfProdEqOne`,
  `PaperLib.WeightedCycle.coinvariantEquivOfProdEqNegOne`,
  `PaperLib.WeightedCycle.linearMapSubIdEquivOfIsUnit`,
  `PaperLib.WeightedCycle.surjective_linearMap_sub_id_iff`,
  `PaperLib.WeightedCycle.bijective_linearMap_sub_id_iff`: single-cycle coinvariant
  classification.
- `PaperLib.Module.Basis.coinvariantFamilyEquivPiQuotSMulTop`: basis-family coinvariant
  decomposition.
- `PaperLib.WeightedCycle.fixedSubmodule_single_neg_one_fin_two_eq_bot`,
  `PaperLib.WeightedCycle.nontrivial_coinvariant_single_neg_one_fin_two`,
  `PaperLib.WeightedCycle.natCard_coinvariant_single_neg_one_fin_two`: signed `2`-cycle example
  over `ℤ` illustrating fixed-vs-coinvariant asymmetry and `2`-torsion.

## References

* J. Oxley, *Matroid Theory*, Oxford University Press, 2011,
  DOI: `10.1093/acprof:oso/9780198566946.001.0001`.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN: `3-540-64243-9`.
* S. Lang, *Algebra*, 3rd ed., Springer, 2002, DOI: `10.1007/978-1-4613-0041-0`.
* T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, J. Combin. Theory Ser. B (1989),
  DOI: `10.1016/0095-8956(89)90063-4`.
-/

public section

open scoped Pointwise

namespace PaperLib.WeightedCycle

open TauCeti.WeightedCycle

/-! ### Suffix coinvariant weights and evaluation map -/

section CoinvariantWeight

variable {A : Type*} {n : ℕ} [CommSemiring A]

/-- The suffix product weight at vertex `i : Fin (n + 1)` of a weighted cycle
`a : Fin (n + 1) → A`: equal to `1` at `0` and to `∏ j ∈ Finset.Ici i, a j` at nonzero
vertices `i`. -/
def coinvariantWeight (a : Fin (n + 1) → A) (i : Fin (n + 1)) : A :=
  if i = 0 then 1 else ∏ j ∈ Finset.Ici i, a j

/-- Explicit conditional formula for `coinvariantWeight`. -/
theorem coinvariantWeight_def (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    coinvariantWeight a i = if i = 0 then 1 else ∏ j ∈ Finset.Ici i, a j := by
  rfl

/-- At vertex `0`, the suffix coinvariant weight `coinvariantWeight a 0` is `1`. -/
@[simp, grind =]
theorem coinvariantWeight_zero (a : Fin (n + 1) → A) : coinvariantWeight a 0 = 1 := by
  simp [coinvariantWeight_def]

/-- At any nonzero vertex `i ≠ 0`, `coinvariantWeight a i` is `∏ j ∈ Finset.Ici i, a j`. -/
theorem coinvariantWeight_of_ne_zero (a : Fin (n + 1) → A) {i : Fin (n + 1)} (hi : i ≠ 0) :
    coinvariantWeight a i = ∏ j ∈ Finset.Ici i, a j := by
  simp [coinvariantWeight_def, hi]

/-- At a successor vertex `i.succ`, `coinvariantWeight a i.succ` equals the suffix product
`∏ j ∈ Finset.Ici i.succ, a j`. -/
@[simp]
theorem coinvariantWeight_succ (a : Fin (n + 1) → A) (i : Fin n) :
    coinvariantWeight a i.succ = ∏ j ∈ Finset.Ici i.succ, a j :=
  coinvariantWeight_of_ne_zero a (Fin.succ_ne_zero i)

/-- When `0 < n`, the closing vertex `Fin.last n` has coinvariant weight `a (Fin.last n)`. -/
theorem coinvariantWeight_last_of_pos (a : Fin (n + 1) → A) (hn : 0 < n) :
    coinvariantWeight a (Fin.last n) = a (Fin.last n) := by
  rw [coinvariantWeight_of_ne_zero a (Fin.last_ne_zero hn.ne'), ← Fin.top_eq_last,
    Finset.Ici_top, Finset.prod_singleton]

/-- For the unit weight tuple `1`, every suffix coinvariant weight equals `1`. -/
@[simp]
theorem coinvariantWeight_one : coinvariantWeight (1 : Fin (n + 1) → A) = 1 := by
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [coinvariantWeight_zero, Pi.one_apply]
  · rw [coinvariantWeight_of_ne_zero _ hi, Pi.one_apply]
    exact Finset.prod_const_one

/-! ### Suffix recurrence and rotated partial-product representation -/

/-- Away from vertex `0`, multiplying `coinvariantWeight a (finRotate (n + 1) i)` by `a i` recovers
`coinvariantWeight a i`. -/
theorem coinvariantWeight_finRotate_mul_of_ne_zero (a : Fin (n + 1) → A) {i : Fin (n + 1)}
    (hi : i ≠ 0) :
    coinvariantWeight a (finRotate (n + 1) i) * a i = coinvariantWeight a i := by
  induction i using Fin.lastCases with
  | last =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hi (by subst h0; rfl)
    rw [finRotate_last, coinvariantWeight_zero, one_mul, coinvariantWeight_last_of_pos a hn]
  | cast j =>
    rw [Fin.finRotate_castSucc, coinvariantWeight_succ, coinvariantWeight_of_ne_zero a hi]
    have hIoi : Finset.Ioi j.castSucc = Finset.Ici j.succ := by
      ext k
      simp [Fin.castSucc_lt_iff_succ_le]
    rw [← Finset.insert_Ioi j.castSucc, Finset.prod_insert Finset.notMem_Ioi_self, hIoi, mul_comm]

/-- At vertex `0`, multiplying `coinvariantWeight a (finRotate (n + 1) 0)` by `a 0` yields the full
cycle monodromy `∏ j, a j`. -/
theorem coinvariantWeight_finRotate_zero_mul (a : Fin (n + 1) → A) :
    coinvariantWeight a (finRotate (n + 1) 0) * a 0 = ∏ j, a j := by
  cases n with
  | zero =>
    rw [Fin.prod_univ_one]
    have h0 : finRotate 1 0 = 0 := Subsingleton.elim _ _
    rw [h0, coinvariantWeight_zero, one_mul]
  | succ m =>
    rw [← Fin.castSucc_zero, Fin.finRotate_castSucc, coinvariantWeight_succ, Fin.castSucc_zero,
      ← Fin.map_succEmb_Ici, Finset.prod_map, ← bot_eq_zero, Finset.Ici_bot, mul_comm,
      Fin.prod_univ_succ (f := a)]
    rfl

private theorem partialProd_init_eq_prod_Iio (b : Fin (n + 1) → A) (m : Fin (n + 1)) :
    Fin.partialProd (Fin.init b) m = ∏ r ∈ Finset.Iio m, b r := by
  induction m using Fin.induction with
  | zero => rw [Fin.partialProd_zero, ← bot_eq_zero, Finset.Iio_bot, Finset.prod_empty]
  | succ j ih =>
    have hIio : Finset.Iio j.succ = Finset.Iic j.castSucc := by
      ext r
      simp [Fin.le_castSucc_iff]
    rw [Fin.partialProd_succ, ih, Fin.init_def, hIio, ← Finset.insert_Iio,
      Finset.prod_insert Finset.notMem_Iio_self, mul_comm]

/-- Each suffix coinvariant weight `coinvariantWeight a i` equals the prefix partial product at `-i`
of the cyclically shifted weight tuple `r ↦ a (r + i)`. -/
theorem coinvariantWeight_eq_partialProd_rotate (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    coinvariantWeight a i = Fin.partialProd (Fin.init (fun r ↦ a (r + i))) (-i) := by
  by_cases hi : i = 0
  · subst hi
    rw [coinvariantWeight_zero, neg_zero, Fin.partialProd_zero]
  · rw [coinvariantWeight_of_ne_zero a hi, partialProd_init_eq_prod_Iio]
    have hneg : (-i).val = n + 1 - i.val := by simp [Fin.val_neg, hi]
    symm
    refine Finset.prod_nbij (· + i) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro r hr
      rw [Finset.mem_Iio, Fin.lt_def, hneg] at hr
      rw [Finset.mem_Ici, Fin.le_def, Fin.val_add_eq_ite]
      split_ifs with hwrap <;> omega
    · intro r₁ _ r₂ _ h
      exact add_right_cancel h
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Ici] at hj
      refine ⟨j - i, ?_, sub_add_cancel j i⟩
      rw [Finset.mem_coe, Finset.mem_Iio, Fin.lt_def, hneg, Fin.coe_sub_iff_le.mpr hj]
      have := j.isLt
      omega

end CoinvariantWeight

section CoinvariantEval

variable {A M : Type*} {n : ℕ} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- The suffix-weighted coinvariant evaluation map sending `v : Fin (n + 1) → M` to
`∑ i, coinvariantWeight a i • v i`. -/
def coinvariantEval (a : Fin (n + 1) → A) : (Fin (n + 1) → M) →ₗ[A] M where
  toFun v := ∑ i, coinvariantWeight a i • v i
  map_add' v w := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_comm _ r, ← Finset.smul_sum, RingHom.id_apply]

/-- Pointwise evaluation of `coinvariantEval` on an arbitrary tuple. -/
@[grind =]
theorem coinvariantEval_apply (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    coinvariantEval a v = ∑ i, coinvariantWeight a i • v i := by
  rfl

/-- Evaluating `coinvariantEval a` on a single-coordinate tuple `Pi.single i m` yields
`coinvariantWeight a i • m`. -/
@[simp]
theorem coinvariantEval_single (a : Fin (n + 1) → A) (i : Fin (n + 1)) (m : M) :
    coinvariantEval a (Pi.single i m) = coinvariantWeight a i • m := by
  rw [coinvariantEval_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `coinvariantEval a` on `Pi.single 0 m` recovers `m`. -/
theorem coinvariantEval_single_zero (a : Fin (n + 1) → A) (m : M) :
    coinvariantEval a (Pi.single (0 : Fin (n + 1)) m) = m := by
  simp

/-- `coinvariantEval a` is surjective for every weight tuple `a`. -/
theorem surjective_coinvariantEval (a : Fin (n + 1) → A) :
    Function.Surjective (coinvariantEval a : (Fin (n + 1) → M) → M) :=
  fun m ↦ ⟨Pi.single 0 m, coinvariantEval_single_zero a m⟩

/-! ### Invariance at monodromy one and cyclic norm compatibility -/

private theorem coinvariantEval_linearMap_eq_prod_smul_add_erase (a : Fin (n + 1) → A)
    (v : Fin (n + 1) → M) :
    coinvariantEval a (linearMap a v) =
      (∏ j, a j) • v 0 + ∑ i ∈ Finset.univ.erase 0, coinvariantWeight a i • v i := by
  rw [coinvariantEval_apply,
    ← Equiv.sum_comp (finRotate (n + 1)) (fun j ↦ coinvariantWeight a j • linearMap a v j)]
  simp only [linearMap_apply_rotate, smul_smul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
    coinvariantWeight_finRotate_zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coinvariantWeight_finRotate_mul_of_ne_zero a (Finset.ne_of_mem_erase hi)]

/-- When `∏ i, a i = 1`, `coinvariantEval a` is invariant under `linearMap a`. -/
theorem coinvariantEval_linearMap_of_prod_eq_one {a : Fin (n + 1) → A} (h : ∏ i, a i = 1)
    (v : Fin (n + 1) → M) :
    coinvariantEval a (linearMap a v) = coinvariantEval a v := by
  rw [coinvariantEval_linearMap_eq_prod_smul_add_erase, h, ← coinvariantWeight_zero a,
    Finset.add_sum_erase Finset.univ (fun i ↦ coinvariantWeight a i • v i)
      (Finset.mem_univ (0 : Fin (n + 1))),
    ← coinvariantEval_apply]

/-- Linear-map composition form of `coinvariantEval_linearMap_of_prod_eq_one`. -/
theorem coinvariantEval_comp_linearMap_of_prod_eq_one {a : Fin (n + 1) → A} (h : ∏ i, a i = 1) :
    (coinvariantEval a : (Fin (n + 1) → M) →ₗ[A] M) ∘ₗ linearMap a =
      coinvariantEval a := by
  apply LinearMap.ext
  intro v
  exact coinvariantEval_linearMap_of_prod_eq_one h v

/-- The ambient cyclic norm endomorphism `∑ r ∈ Finset.range (n + 1), (linearMap a) ^ r` on
`Fin (n + 1) → M`, defined for arbitrary (not necessarily unit-monodromy) weights `a`. -/
def cyclicNorm (a : Fin (n + 1) → A) : Module.End A (Fin (n + 1) → M) :=
  ∑ r ∈ Finset.range (n + 1), (linearMap a (M := M)) ^ r

/-- Explicit sum-of-powers formula for `cyclicNorm a`. -/
theorem cyclicNorm_def (a : Fin (n + 1) → A) :
    cyclicNorm (M := M) a = ∑ r ∈ Finset.range (n + 1), (linearMap a (M := M)) ^ r := by
  rfl

/-- Applying `cyclicNorm a` sums the iterates `(linearMap a ^ r) v` for `r < n + 1`. -/
@[grind =]
theorem cyclicNorm_apply (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    cyclicNorm a v = ∑ r ∈ Finset.range (n + 1), ((linearMap a) ^ r) v := by
  simp [cyclicNorm_def, LinearMap.sum_apply]

/-- For arbitrary weights `a : Fin (n + 1) → A` and any tuple `v : Fin (n + 1) → M`, evaluating
`cyclicNorm a v` at vertex `0` agrees with `coinvariantEval a v`. -/
@[simp, grind =]
theorem cyclicNorm_apply_zero (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    cyclicNorm a v 0 = coinvariantEval a v := by
  rw [cyclicNorm_apply, Finset.sum_apply,
    ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ((linearMap a ^ r) v) 0) (n + 1)]
  have hterm (s : Fin (n + 1)) :
      ((linearMap a ^ s.val) v) 0 = coinvariantWeight a (-s) • v (-s) := by
    have h0 := linearMap_pow_apply_rotate_pow a v (-s) s.val
    rw [finRotate_pow_apply, neg_add_cancel] at h0
    rw [h0, coinvariantWeight_eq_partialProd_rotate, neg_neg, partialProd_init_eq_prod_Iio,
      Equiv.Perm.cycleCoeff_def, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio,
      Finset.prod_map]
    simp only [Fin.valEmbedding_apply, finRotate_pow_apply, add_comm (-s)]
  simp_rw [hterm]
  exact (Equiv.sum_comp (Equiv.neg (Fin (n + 1))) (fun i ↦ coinvariantWeight a i • v i)).trans
    (coinvariantEval_apply a v).symm

/-- When `∏ i, a i = 1`, `linearMap a` satisfies `(linearMap a) ^ (n + 1) = 1`. -/
theorem linearMap_pow_eq_one_of_prod_eq_one {a : Fin (n + 1) → A} (h : ∏ i, a i = 1) :
    (linearMap a (M := M)) ^ (n + 1) = 1 := by
  rw [linearMap_pow_card, h, one_smul]

/-- When `∏ i, a i = 1`, composing `linearMap a` on the left with `cyclicNorm a` leaves
`cyclicNorm a` invariant. -/
theorem linearMap_comp_cyclicNorm_of_prod_eq_one {a : Fin (n + 1) → A} (h : ∏ i, a i = 1) :
    linearMap a (M := M) ∘ₗ cyclicNorm a = cyclicNorm a := by
  refine LinearMap.ext fun v ↦ ?_
  have hv := LinearMap.mem_fixedSubmodule_iff.mp
    ((linearMap a).fixedNorm (linearMap_pow_eq_one_of_prod_eq_one h) v).property
  simpa only [LinearMap.comp_apply, LinearMap.coe_fixedNorm, ← cyclicNorm_apply] using hv

/-- Evaluating `(linearMap a).fixedNorm hpow v` at vertex `0` produces `coinvariantEval a v`. -/
theorem fixedNorm_apply_zero_eq_coinvariantEval {a : Fin (n + 1) → A}
    (hpow : (linearMap a (M := M)) ^ (n + 1) = 1) (v : Fin (n + 1) → M) :
    ((linearMap a).fixedNorm hpow v).val 0 = coinvariantEval a v := by
  rw [LinearMap.coe_fixedNorm, ← cyclicNorm_apply, cyclicNorm_apply_zero]

/-- Composing `fixedEquivOfProdEqOne a h` with `(linearMap a).fixedNorm hpow` recovers
`coinvariantEval a`. -/
theorem fixedEquivOfProdEqOne_fixedNorm {a : Fin (n + 1) → A} (h : ∏ i, a i = 1)
    (hpow : (linearMap a (M := M)) ^ (n + 1) = 1) (v : Fin (n + 1) → M) :
    fixedEquivOfProdEqOne a h ((linearMap a).fixedNorm hpow v) = coinvariantEval a v := by
  rw [fixedEquivOfProdEqOne_apply, fixedNorm_apply_zero_eq_coinvariantEval]

end CoinvariantEval

/-! ### Coinvariant module classification over commutative rings -/

section CoinvariantRing

variable {A M : Type*} {n : ℕ} [CommRing A] [AddCommGroup M] [Module A M]

/-- Evaluating `coinvariantEval a` on `linearMap a u - u` yields `((∏ i, a i) - 1) • u 0`. -/
theorem coinvariantEval_linearMap_sub_id (a : Fin (n + 1) → A) (u : Fin (n + 1) → M) :
    coinvariantEval a (linearMap a u - u) = ((∏ i, a i) - 1) • u 0 := by
  rw [map_sub, coinvariantEval_linearMap_eq_prod_smul_add_erase, coinvariantEval_apply,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ coinvariantWeight a i • u i)
      (Finset.mem_univ (0 : Fin (n + 1))),
    coinvariantWeight_zero, one_smul, add_sub_add_right_eq_sub, sub_smul, one_smul]

private theorem single_sub_single_rotate_mem_range (a : Fin (n + 1) → A) (j : Fin (n + 1))
    (m : M) :
    (Pi.single j m - Pi.single (finRotate (n + 1) j) (a j • m) : Fin (n + 1) → M) ∈
      LinearMap.range (linearMap a (M := M) - LinearMap.id) := by
  refine ⟨-Pi.single j m, ?_⟩
  simp [sub_eq_add_neg, add_comm]

private theorem single_sub_single_zero_mem_range_aux (a : Fin (n + 1) → A) :
    ∀ (d : ℕ) (i : Fin (n + 1)) (m : M), (-i).val = d →
      (Pi.single i m - Pi.single (0 : Fin (n + 1)) (coinvariantWeight a i • m)) ∈
        LinearMap.range (linearMap a (M := M) - LinearMap.id)
  | 0, i, m, hd => by
    have hi : i = 0 := neg_eq_zero.mp (Fin.ext hd)
    subst hi
    simp
  | d + 1, i, m, hd => by
    have hi : i ≠ 0 := fun h0 ↦ by subst h0; simp at hd
    have hstep : (-finRotate (n + 1) i).val = d := by
      have hne : (-i : Fin (n + 1)) ≠ 0 := fun h0 ↦ by simp [h0] at hd
      rw [finRotate_apply, neg_add, ← sub_eq_add_neg, Fin.val_sub_one_of_ne_zero hne, hd]
      rfl
    have h1 := single_sub_single_rotate_mem_range a i m
    have h2 := single_sub_single_zero_mem_range_aux a d (finRotate (n + 1) i) (a i • m) hstep
    rw [smul_smul, coinvariantWeight_finRotate_mul_of_ne_zero a hi] at h2
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h1 h2

/-- Every vector concentrated at coordinate `i` is congruent modulo
`LinearMap.range (linearMap a - LinearMap.id)` to `coinvariantWeight a i • m` at coordinate
`0`. -/
theorem single_sub_single_zero_coinvariantWeight_mem_range (a : Fin (n + 1) → A)
    (i : Fin (n + 1)) (m : M) :
    (Pi.single i m - Pi.single (0 : Fin (n + 1)) (coinvariantWeight a i • m)) ∈
      LinearMap.range (linearMap a (M := M) - LinearMap.id) :=
  single_sub_single_zero_mem_range_aux a (-i).val i m rfl

/-- Every tuple `v : Fin (n + 1) → M` is congruent modulo
`LinearMap.range (linearMap a - LinearMap.id)` to `Pi.single 0 (coinvariantEval a v)`. -/
theorem sub_single_zero_coinvariantEval_mem_range (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    v - Pi.single (0 : Fin (n + 1)) (coinvariantEval a v) ∈
      LinearMap.range (linearMap a (M := M) - LinearMap.id) := by
  let s0 := LinearMap.single A (fun _ : Fin (n + 1) ↦ M) 0
  have hv : v - Pi.single (0 : Fin (n + 1)) (coinvariantEval a v) =
      ∑ i : Fin (n + 1),
        (Pi.single i (v i) - Pi.single (0 : Fin (n + 1)) (coinvariantWeight a i • v i)) := by
    change v - s0 (coinvariantEval a v) =
      ∑ i, (Pi.single i (v i) - s0 (coinvariantWeight a i • v i))
    rw [Finset.sum_sub_distrib, Finset.univ_sum_single v, coinvariantEval_apply, map_sum]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦
    single_sub_single_zero_coinvariantWeight_mem_range a i (v i)

/-- Applying `linearMap a - LinearMap.id` to `i ↦ Fin.partialProd (Fin.init a) i • t`
concentrates `((∏ i, a i) - 1) • t` at vertex `0`. -/
theorem linearMap_sub_id_partialProd_smul (a : Fin (n + 1) → A) (t : M) :
    ((linearMap a (M := M) - LinearMap.id) : (Fin (n + 1) → M) →ₗ[A] (Fin (n + 1) → M))
        (fun i ↦ Fin.partialProd (Fin.init a) i • t) =
      Pi.single (0 : Fin (n + 1)) (((∏ i, a i) - 1) • t) := by
  ext j
  obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective j
  simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, linearMap_apply_rotate]
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last, Pi.single_eq_same, Fin.partialProd_zero, one_smul, ← mul_smul,
      Fin.last_mul_partialProd, sub_smul, one_smul]
  | cast k =>
    rw [Fin.finRotate_castSucc, Pi.single_eq_of_ne (Fin.succ_ne_zero k), Fin.partialProd_succ,
      Fin.init_def, mul_comm, mul_smul, sub_self]

/-- Any multiple `((∏ i, a i) - 1) • t` concentrated at coordinate `0` belongs to
`LinearMap.range (linearMap a - LinearMap.id)`. -/
theorem single_zero_smul_monodromy_sub_one_mem_range (a : Fin (n + 1) → A) (t : M) :
    Pi.single (0 : Fin (n + 1)) (((∏ i, a i) - 1) • t) ∈
      LinearMap.range (linearMap a (M := M) - LinearMap.id) :=
  ⟨fun i ↦ Fin.partialProd (Fin.init a) i • t, linearMap_sub_id_partialProd_smul a t⟩

/-- **Exact range characterization for `linearMap a - LinearMap.id`.** A tuple `v` belongs to
`LinearMap.range (linearMap a - LinearMap.id)` if and only if `coinvariantEval a v` is a multiple
of `(∏ i, a i) - 1` in `M`. -/
theorem mem_range_linearMap_sub_id_iff (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    v ∈ LinearMap.range (linearMap a (M := M) - LinearMap.id) ↔
      ∃ t : M, coinvariantEval a v = ((∏ i, a i) - 1) • t := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u 0, coinvariantEval_linearMap_sub_id a u⟩
  · rintro ⟨t, ht⟩
    have h1 := sub_single_zero_coinvariantEval_mem_range a v
    have h2 := single_zero_smul_monodromy_sub_one_mem_range a t
    rw [← ht] at h2
    simpa only [sub_add_cancel] using Submodule.add_mem _ h1 h2

/-- **Coinvariant classification of a weighted cycle.** The suffix evaluation map descends to a
constructive `A`-linear equivalence from
`(Fin (n + 1) → M) ⧸ LinearMap.range (linearMap a - .id)` onto
`QuotSMulTop ((∏ i, a i) - 1) M`, with inverse induced by `Pi.single 0`. -/
def coinvariantEquivQuotSMulTop (a : Fin (n + 1) → A) :
    ((Fin (n + 1) → M) ⧸ LinearMap.range (linearMap a (M := M) - LinearMap.id)) ≃ₗ[A]
      QuotSMulTop ((∏ i, a i) - 1) M :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (LinearMap.range (linearMap a (M := M) - LinearMap.id))
      ((((∏ i, a i) - 1) • (⊤ : Submodule A M)).mkQ ∘ₗ coinvariantEval a) (by
        intro v hv
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨t, ht⟩ := (mem_range_linearMap_sub_id_iff a v).mp hv
        rw [ht]
        exact Submodule.smul_mem_pointwise_smul t _ ⊤ trivial))
    (Submodule.liftQ (((∏ i, a i) - 1) • (⊤ : Submodule A M))
      ((LinearMap.range (linearMap a (M := M) - LinearMap.id)).mkQ ∘ₗ
        LinearMap.single A (fun _ : Fin (n + 1) ↦ M) 0) (by
        intro m hm
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.single_apply]
        rw [Submodule.mem_smul_pointwise_iff_exists] at hm
        obtain ⟨t, _, rfl⟩ := hm
        exact single_zero_smul_monodromy_sub_one_mem_range a t))
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun m ↦ ?_)
      simp)
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
      change Submodule.Quotient.mk (Pi.single (0 : Fin (n + 1)) (coinvariantEval a v)) =
        Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, ← Submodule.neg_mem_iff, neg_sub]
      exact sub_single_zero_coinvariantEval_mem_range a v)

/-- On a coset `Submodule.Quotient.mk v`, `coinvariantEquivQuotSMulTop a` evaluates to the coset
of `coinvariantEval a v` in `QuotSMulTop ((∏ i, a i) - 1) M`. -/
@[simp]
theorem coinvariantEquivQuotSMulTop_mk (a : Fin (n + 1) → A) (v : Fin (n + 1) → M) :
    coinvariantEquivQuotSMulTop (M := M) a (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (coinvariantEval a v) : QuotSMulTop ((∏ i, a i) - 1) M) := by
  rfl

/-- The inverse of `coinvariantEquivQuotSMulTop a` sends a coset `Submodule.Quotient.mk m` to the
coinvariant coset of `Pi.single 0 m`. -/
@[simp]
theorem coinvariantEquivQuotSMulTop_symm_mk (a : Fin (n + 1) → A) (m : M) :
    (coinvariantEquivQuotSMulTop (M := M) a).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (Pi.single (0 : Fin (n + 1)) m) := by
  rfl

/-- For monodromy `1`, the coinvariant module is canonically equivalent to `M`. -/
def coinvariantEquivOfProdEqOne (a : Fin (n + 1) → A) (h : ∏ i, a i = 1) :
    ((Fin (n + 1) → M) ⧸ LinearMap.range (linearMap a (M := M) - LinearMap.id)) ≃ₗ[A] M :=
  (coinvariantEquivQuotSMulTop a).trans
    (Submodule.quotEquivOfEqBot _ (by rw [h, sub_self, zero_smul, Submodule.zero_eq_bot]))

/-- On a coset `Submodule.Quotient.mk v`, `coinvariantEquivOfProdEqOne a h` evaluates to
`coinvariantEval a v`. -/
@[simp]
theorem coinvariantEquivOfProdEqOne_mk (a : Fin (n + 1) → A) (h : ∏ i, a i = 1)
    (v : Fin (n + 1) → M) :
    coinvariantEquivOfProdEqOne (M := M) a h (Submodule.Quotient.mk v) = coinvariantEval a v := by
  rfl

/-- The inverse of `coinvariantEquivOfProdEqOne a h` sends `m : M` to the coinvariant coset of
`Pi.single 0 m`. -/
@[simp]
theorem coinvariantEquivOfProdEqOne_symm_apply (a : Fin (n + 1) → A) (h : ∏ i, a i = 1)
    (m : M) :
    (coinvariantEquivOfProdEqOne (M := M) a h).symm m =
      Submodule.Quotient.mk (Pi.single (0 : Fin (n + 1)) m) := by
  rfl

/-- For monodromy `-1`, the coinvariant module is canonically equivalent to
`QuotSMulTop (2 : A) M`. -/
def coinvariantEquivOfProdEqNegOne (a : Fin (n + 1) → A) (h : ∏ i, a i = -1) :
    ((Fin (n + 1) → M) ⧸ LinearMap.range (linearMap a (M := M) - LinearMap.id)) ≃ₗ[A]
      QuotSMulTop (2 : A) M :=
  (coinvariantEquivQuotSMulTop a).trans <|
    Submodule.quotEquivOfEq _ _ <| by
      rw [h, show (-1 : A) - 1 = -(2 : A) by rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two],
        ← Submodule.ideal_span_singleton_smul, Ideal.span_singleton_neg,
        Submodule.ideal_span_singleton_smul]

/-- On a coset `Submodule.Quotient.mk v`, `coinvariantEquivOfProdEqNegOne a h` evaluates to the
coset of `coinvariantEval a v` in `QuotSMulTop (2 : A) M`. -/
@[simp]
theorem coinvariantEquivOfProdEqNegOne_mk (a : Fin (n + 1) → A) (h : ∏ i, a i = -1)
    (v : Fin (n + 1) → M) :
    coinvariantEquivOfProdEqNegOne (M := M) a h (Submodule.Quotient.mk v) =
      (Submodule.Quotient.mk (coinvariantEval a v) : QuotSMulTop (2 : A) M) := by
  rfl

/-- The inverse of `coinvariantEquivOfProdEqNegOne a h` sends a coset `Submodule.Quotient.mk m`
in `QuotSMulTop (2 : A) M` to the coinvariant coset of `Pi.single 0 m`. -/
@[simp]
theorem coinvariantEquivOfProdEqNegOne_symm_mk (a : Fin (n + 1) → A) (h : ∏ i, a i = -1)
    (m : M) :
    (coinvariantEquivOfProdEqNegOne (M := M) a h).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (Pi.single (0 : Fin (n + 1)) m) := by
  rfl

private theorem linearMap_sub_id_mul_cyclicNorm (a : Fin (n + 1) → A) :
    (linearMap a (M := M) - 1) * cyclicNorm a = ((∏ i, a i) - 1) • (1 : Module.End A _) := by
  rw [cyclicNorm_def, mul_geom_sum (linearMap a (M := M)) (n + 1), linearMap_pow_card]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
    Pi.smul_apply, sub_smul, one_smul]

private theorem cyclicNorm_mul_linearMap_sub_id (a : Fin (n + 1) → A) :
    cyclicNorm a * (linearMap a (M := M) - 1) = ((∏ i, a i) - 1) • (1 : Module.End A _) := by
  rw [cyclicNorm_def, geom_sum_mul (linearMap a (M := M)) (n + 1), linearMap_pow_card]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
    Pi.smul_apply, sub_smul, one_smul]

/-- When `(∏ i, a i) - 1` is a unit in `A`, `linearMap a - LinearMap.id` upgrades to an `A`-linear
automorphism of `Fin (n + 1) → M` with explicit inverse
`(hu.unit⁻¹ : Aˣ) • cyclicNorm a`. -/
noncomputable def linearMapSubIdEquivOfIsUnit (a : Fin (n + 1) → A)
    (hu : IsUnit ((∏ i, a i) - 1)) :
    (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M) :=
  LinearEquiv.ofLinearMap (linearMap a (M := M) - LinearMap.id)
    ((hu.unit⁻¹ : Aˣ) • cyclicNorm (M := M) a)
    (by
      change (linearMap a (M := M) - 1) * ((hu.unit⁻¹ : Aˣ) • cyclicNorm a) = 1
      rw [mul_smul_comm, linearMap_sub_id_mul_cyclicNorm, Units.smul_def, smul_smul,
        Units.inv_mul_of_eq hu.unit_spec, one_smul])
    (by
      change ((hu.unit⁻¹ : Aˣ) • cyclicNorm a) * (linearMap a (M := M) - 1) = 1
      rw [smul_mul_assoc, cyclicNorm_mul_linearMap_sub_id, Units.smul_def, smul_smul,
        Units.inv_mul_of_eq hu.unit_spec, one_smul])

/-- The underlying linear map of `linearMapSubIdEquivOfIsUnit a hu` is `linearMap a - .id`. -/
theorem linearMapSubIdEquivOfIsUnit_def (a : Fin (n + 1) → A) (hu : IsUnit ((∏ i, a i) - 1)) :
    (linearMapSubIdEquivOfIsUnit (M := M) a hu).toLinearMap =
      linearMap a (M := M) - LinearMap.id := by
  rfl

/-- Applying `linearMapSubIdEquivOfIsUnit a hu` to `v` yields `linearMap a v - v`. -/
@[simp, grind =]
theorem linearMapSubIdEquivOfIsUnit_apply (a : Fin (n + 1) → A) (hu : IsUnit ((∏ i, a i) - 1))
    (v : Fin (n + 1) → M) :
    linearMapSubIdEquivOfIsUnit a hu v = linearMap a (M := M) v - v := by
  rfl

/-- Applying the inverse of `linearMapSubIdEquivOfIsUnit a hu` to `v` scales `cyclicNorm a v` by
`(hu.unit⁻¹ : Aˣ)`. -/
@[simp, grind =]
theorem linearMapSubIdEquivOfIsUnit_symm_apply (a : Fin (n + 1) → A)
    (hu : IsUnit ((∏ i, a i) - 1)) (v : Fin (n + 1) → M) :
    (linearMapSubIdEquivOfIsUnit a hu).symm v = (hu.unit⁻¹ : Aˣ) • cyclicNorm a v := by
  rfl

/-- On scalar tuples `Fin (n + 1) → A`, `linearMap a - LinearMap.id` is surjective if and only if
`(∏ i, a i) - 1` is a unit in `A`. -/
theorem surjective_linearMap_sub_id_iff (a : Fin (n + 1) → A) :
    Function.Surjective
        ((linearMap a - LinearMap.id : (Fin (n + 1) → A) →ₗ[A] (Fin (n + 1) → A))) ↔
      IsUnit ((∏ i, a i) - 1) := by
  refine ⟨fun hsurj ↦ ?_, fun hu ↦ (linearMapSubIdEquivOfIsUnit (M := A) a hu).surjective⟩
  have hmem : Pi.single (0 : Fin (n + 1)) (1 : A) ∈
      LinearMap.range (linearMap a (M := A) - LinearMap.id) :=
    hsurj (Pi.single (0 : Fin (n + 1)) 1)
  obtain ⟨t, ht⟩ :=
    (mem_range_linearMap_sub_id_iff a (Pi.single (0 : Fin (n + 1)) (1 : A))).mp hmem
  rw [coinvariantEval_single_zero, smul_eq_mul] at ht
  exact IsUnit.of_mul_eq_one t ht.symm

/-- On scalar tuples `Fin (n + 1) → A`, `linearMap a - LinearMap.id` is bijective if and only if
`(∏ i, a i) - 1` is a unit in `A`. -/
theorem bijective_linearMap_sub_id_iff (a : Fin (n + 1) → A) :
    Function.Bijective
        ((linearMap a - LinearMap.id : (Fin (n + 1) → A) →ₗ[A] (Fin (n + 1) → A))) ↔
      IsUnit ((∏ i, a i) - 1) :=
  ⟨fun hbij ↦ (surjective_linearMap_sub_id_iff a).mp hbij.surjective,
    fun hu ↦ (linearMapSubIdEquivOfIsUnit (M := A) a hu).bijective⟩

/-! ### Signed `2`-cycle example on `Fin 2 → ℤ` -/

/-- On `Fin 2 → ℤ` with signed weights `i ↦ if i = 0 then -1 else 1` (monodromy `-1`), the
fixed submodule vanishes because `ℤ` is torsion-free. -/
theorem fixedSubmodule_single_neg_one_fin_two_eq_bot :
    (linearMap (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) (M := ℤ)).fixedSubmodule =
      ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨hcoords, htor⟩ := (mem_fixedSubmodule_iff_partialProd _ v).mp hv
  rw [Fin.prod_univ_two] at htor
  have hv0 : v 0 = 0 := by
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, Int.reduceNeg, smul_eq_mul] at htor
    omega
  rw [Submodule.mem_bot]
  ext i
  rw [hcoords i, hv0, smul_zero, Pi.zero_apply]

/-- On `Fin 2 → ℤ` with signed weights `i ↦ if i = 0 then -1 else 1`, the coinvariant quotient
is nontrivial (`[Pi.single 0 1] ≠ 0`). -/
theorem nontrivial_coinvariant_single_neg_one_fin_two :
    Nontrivial ((Fin 2 → ℤ) ⧸
      LinearMap.range (linearMap (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) (M := ℤ) -
        LinearMap.id)) := by
  refine ⟨⟨Submodule.Quotient.mk (Pi.single (0 : Fin 2) 1), 0, ?_⟩⟩
  intro h0
  rw [Submodule.Quotient.mk_eq_zero, mem_range_linearMap_sub_id_iff, coinvariantEval_single_zero,
    Fin.prod_univ_two] at h0
  obtain ⟨t, ht⟩ := h0
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, Int.reduceNeg, smul_eq_mul] at ht
  omega

/-- On `Fin 2 → ℤ` with signed weights `i ↦ if i = 0 then -1 else 1`, the coinvariant quotient
has exact cardinality `2`. -/
theorem natCard_coinvariant_single_neg_one_fin_two :
    Nat.card ((Fin 2 → ℤ) ⧸
      LinearMap.range (linearMap (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) (M := ℤ) -
        LinearMap.id)) = 2 := by
  let a : Fin 2 → ℤ := fun i ↦ if i = 0 then -1 else 1
  have hprod : ∏ i, a i = -1 := by
    rw [Fin.prod_univ_two]
    norm_num [a]
  have hspan : (2 : ℤ) • (⊤ : Submodule ℤ ℤ) = Ideal.span {((2 : ℕ) : ℤ)} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, Nat.cast_ofNat]
  rw [Nat.card_congr (coinvariantEquivOfProdEqNegOne (M := ℤ) a hprod).toEquiv,
    Nat.card_congr (Submodule.quotEquivOfEq _ _ hspan).toEquiv,
    Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv, Nat.card_zmod]

end CoinvariantRing

end PaperLib.WeightedCycle

/-! ### Basis-family coinvariant decomposition -/

namespace PaperLib.Module.Basis

open TauCeti.WeightedCycle PaperLib.WeightedCycle

variable {A V ι J : Type*} {n : J → ℕ} [CommRing A] [AddCommGroup V] [Module A V]

/-- Given a basis `b` of `V` partitioned into weighted cycles indexed by a finite type `J`, the
coinvariant module `V ⧸ LinearMap.range (f - LinearMap.id)` decomposes as the product
`∀ j, QuotSMulTop ((∏ i, a j i) - 1) A` via suffix coinvariant evaluation along each cycle. -/
noncomputable def coinvariantFamilyEquivPiQuotSMulTop [Finite J]
    (b : _root_.Module.Basis ι A V) (e : (Σ j : J, Fin (n j + 1)) ≃ ι)
    (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩)) :
    (V ⧸ LinearMap.range (f - LinearMap.id)) ≃ₗ[A]
      ∀ j, QuotSMulTop ((∏ i, a j i) - 1) A := by
  classical
  let _ := Fintype.ofFinite J
  let Φ : V ≃ₗ[A] ∀ j, Fin (n j + 1) → A :=
    (b.reindex e.symm).equivFun.trans (LinearEquiv.piCurry A fun j (_ : Fin (n j + 1)) ↦ A)
  have hcomp : Φ.toLinearMap ∘ₗ (f - LinearMap.id) =
      (LinearMap.piMap fun j ↦ TauCeti.WeightedCycle.linearMap (a j) - LinearMap.id) ∘ₗ
        Φ.toLinearMap := by
    rw [LinearMap.comp_sub, LinearMap.comp_id, b.equivFun_comp_eq_piMap_comp e a f h]
    ext v j i
    rfl
  have hmap : (LinearMap.range (f - LinearMap.id)).map Φ.toLinearMap =
      Submodule.pi Set.univ fun j ↦
        LinearMap.range (TauCeti.WeightedCycle.linearMap (a j) (M := A) - LinearMap.id) := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ Φ.range]
    exact SetLike.coe_injective <| by
      rw [LinearMap.coe_range, LinearMap.coe_piMap, Set.range_piMap, Submodule.coe_pi]
      rfl
  exact (Submodule.Quotient.equiv _ _ Φ hmap).trans
    ((Submodule.quotientPi _).trans
      (LinearEquiv.piCongrRight fun j ↦ coinvariantEquivQuotSMulTop (a j)))

/-- On a coset `Submodule.Quotient.mk v`, the `j`-th component of
`coinvariantFamilyEquivPiQuotSMulTop` is the quotient class of `coinvariantEval (a j)` evaluated on
the `j`-th cycle coordinates of `v`. -/
@[simp]
theorem coinvariantFamilyEquivPiQuotSMulTop_mk [Finite J] (b : _root_.Module.Basis ι A V)
    (e : (Σ j : J, Fin (n j + 1)) ≃ ι) (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩))
    (v : V) (j : J) :
    coinvariantFamilyEquivPiQuotSMulTop b e a f h (Submodule.Quotient.mk v) j =
      Submodule.Quotient.mk (coinvariantEval (a j) fun i ↦ b.repr v (e ⟨j, i⟩)) := by
  classical
  have hcur : Sigma.curry (α := J) (β := fun k ↦ Fin (n k + 1)) (γ := fun _ _ ↦ A)
      (⇑(Finsupp.equivMapDomain e.symm (b.repr v))) j =
      fun i ↦ b.repr v (e ⟨j, i⟩) := funext fun i ↦ by simp [Sigma.curry]
  simp [coinvariantFamilyEquivPiQuotSMulTop, hcur]

/-- On an enumerated basis vector `b (e ⟨j, i⟩)`, the `j`-th coordinate of
`coinvariantFamilyEquivPiQuotSMulTop` is `[coinvariantWeight (a j) i]` and all other cycle
coordinates vanish. -/
theorem coinvariantFamilyEquivPiQuotSMulTop_mk_basis [Finite J] [DecidableEq J]
    (b : _root_.Module.Basis ι A V) (e : (Σ j : J, Fin (n j + 1)) ≃ ι)
    (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩))
    (j k : J) (i : Fin (n j + 1)) :
    coinvariantFamilyEquivPiQuotSMulTop b e a f h (Submodule.Quotient.mk (b (e ⟨j, i⟩))) k =
      if hjk : j = k then
        hjk ▸ Submodule.Quotient.mk (coinvariantWeight (a j) i)
      else 0 := by
  classical
  rw [coinvariantFamilyEquivPiQuotSMulTop_mk]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceDIte]
    have hrepr :
        (fun l : Fin (n j + 1) ↦ b.repr (b (e ⟨j, i⟩)) (e ⟨j, l⟩)) = Pi.single i 1 := by
      ext l
      rw [b.repr_self_apply, Pi.single_apply]
      simp [e.injective.eq_iff, eq_comm]
    rw [hrepr, coinvariantEval_single, smul_eq_mul, mul_one]
  · simp only [hjk, ↓reduceDIte]
    have hrepr : (fun l : Fin (n k + 1) ↦ b.repr (b (e ⟨j, i⟩)) (e ⟨k, l⟩)) = 0 := by
      ext l
      rw [b.repr_self_apply, Pi.zero_apply, ite_eq_right_iff]
      intro heq
      exact absurd (congrArg Sigma.fst (e.injective heq)) hjk
    rw [hrepr, map_zero, Submodule.Quotient.mk_zero]

/-- On a tuple of scalar representatives `t : J → A`, the inverse of
`coinvariantFamilyEquivPiQuotSMulTop` places `t j` on the initial basis vector `b (e ⟨j, 0⟩)` of
each cycle. -/
theorem coinvariantFamilyEquivPiQuotSMulTop_symm_mk [Fintype J] (b : _root_.Module.Basis ι A V)
    (e : (Σ j : J, Fin (n j + 1)) ≃ ι) (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩))
    (t : J → A) :
    (coinvariantFamilyEquivPiQuotSMulTop b e a f h).symm (fun j ↦ Submodule.Quotient.mk (t j)) =
      Submodule.Quotient.mk (∑ j, t j • b (e ⟨j, 0⟩)) := by
  classical
  apply (coinvariantFamilyEquivPiQuotSMulTop b e a f h).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  rw [coinvariantFamilyEquivPiQuotSMulTop_mk]
  have hrepr : (fun i : Fin (n k + 1) ↦ b.repr (∑ j, t j • b (e ⟨j, 0⟩)) (e ⟨k, i⟩)) =
      Pi.single (0 : Fin (n k + 1)) (t k) := by
    ext i
    rw [← b.coord_apply, map_sum]
    simp_rw [map_smul, b.coord_apply, b.repr_self_apply, smul_eq_mul, e.injective.eq_iff]
    rw [Finset.sum_eq_single k]
    · simp [Pi.single_apply, eq_comm]
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hrepr, coinvariantEval_single_zero]

/-- Ideal-quotient form of `coinvariantFamilyEquivPiQuotSMulTop_symm_mk` for `Ideal.Quotient.mk`
representatives. -/
@[simp]
theorem coinvariantFamilyEquivPiQuotSMulTop_symm_idealMk [Fintype J]
    (b : _root_.Module.Basis ι A V) (e : (Σ j : J, Fin (n j + 1)) ≃ ι)
    (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩))
    (t : J → A) :
    (coinvariantFamilyEquivPiQuotSMulTop b e a f h).symm
        (fun j ↦ Ideal.Quotient.mk (((∏ i, a j i) - 1) • ⊤) (t j)) =
      Submodule.Quotient.mk (∑ j, t j • b (e ⟨j, 0⟩)) :=
  coinvariantFamilyEquivPiQuotSMulTop_symm_mk b e a f h t

end PaperLib.Module.Basis
